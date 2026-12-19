import Mathlib

open Matrix

private theorem toMatrix_eq_diagonal_of_apply_eq_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (T : Module.End ℂ (EuclideanSpace ℂ ι)) (x : ι → ℂ)
    (h : ∀ i, T (b i) = x i • b i) :
    T.toMatrix b.toBasis b.toBasis = diagonal x := by
  ext i j
  rw [LinearMap.toMatrix_apply, show T (b.toBasis j) = x j • b.toBasis j from h j,
    map_smul, Module.Basis.repr_self]
  by_cases hij : i = j
  · subst i
    simp
  · simp [Matrix.diagonal, hij]

/-- A commuting pair of Hermitian matrices has a shared unitary diagonalization. -/
theorem exists_joint_unitary_diagonalization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    ∃ (U : unitaryGroup ι ℂ) (a b : ι → ℝ),
      A = Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (a i : ℂ))) ∧
      B = Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (b i : ℂ))) := by
  classical
  let L := toEuclideanLin A
  let R := toEuclideanLin B
  have hL : L.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hR : R.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hLR : Commute L R := hAB.map (toLpLinAlgEquiv (R := ℂ) (n := ι) 2)
  let F := EuclideanSpace.basisFun ι ℂ
  let Q := Module.End.Eigenvalues R × Module.End.Eigenvalues L
  let index (z : Q) : ℂ × ℂ := (z.1, z.2)
  let W (z : Q) : Submodule ℂ (EuclideanSpace ℂ ι) :=
    Module.End.eigenspace L (index z).2 ⊓ Module.End.eigenspace R (index z).1
  have hindex : Function.Injective index := by
    intro x y hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))
  have hO : OrthogonalFamily ℂ (fun z : Q => W z) (fun z => (W z).subtypeₗᵢ) :=
    (LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hL hR).comp hindex
  have hI : DirectSum.IsInternal W := by
    apply hO.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff]
    apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hL hR hLR]
    apply iSup_le
    intro l
    apply iSup_le
    intro r
    by_cases hl : Module.End.HasEigenvalue L l
    · by_cases hr : Module.End.HasEigenvalue R r
      · exact le_iSup W (⟨r, hr⟩, ⟨l, hl⟩)
      · rw [show Module.End.eigenspace R r = ⊥ from not_ne_iff.mp hr, inf_bot_eq]
        exact bot_le
    · rw [show Module.End.eigenspace L l = ⊥ from not_ne_iff.mp hl, bot_inf_eq]
      exact bot_le
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  let e := Fintype.equivFin ι
  let basisFin := hI.subordinateOrthonormalBasis hn hO
  let b := basisFin.reindex e.symm
  let chi (i : ι) := index (hI.subordinateOrthonormalBasisIndex hn (e i) hO)
  have hmem (i : ι) :
      b i ∈ Module.End.eigenspace L (chi i).2 ⊓ Module.End.eigenspace R (chi i).1 := by
    simpa [b, basisFin, chi, W] using hI.subordinateOrthonormalBasis_subordinate hn (e i) hO
  have hreal (T : Module.End ℂ (EuclideanSpace ℂ ι)) (hT : T.IsSymmetric)
      (i : ι) {z : ℂ} (hz : b i ∈ Module.End.eigenspace T z) : (z.re : ℂ) = z :=
    RCLike.conj_eq_iff_re.mp (hT.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hz, b.orthonormal.ne_zero i⟩))
  let U : unitaryGroup ι ℂ :=
    ⟨F.toBasis.toMatrix b.toBasis, F.toMatrix_orthonormalBasis_mem_unitary b⟩
  have hstar : star (U : Matrix ι ι ℂ) = b.toBasis.toMatrix F.toBasis := by
    have h₁ : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
      Unitary.star_mul_self_of_mem U.property
    have h₂ : (U : Matrix ι ι ℂ) * b.toBasis.toMatrix F.toBasis = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip _ _
    calc
      star (U : Matrix ι ι ℂ) = star (U : Matrix ι ι ℂ) * 1 := (mul_one _).symm
      _ = b.toBasis.toMatrix F.toBasis := by rw [← h₂, ← Matrix.mul_assoc, h₁, one_mul]
  have hconj (T : Module.End ℂ (EuclideanSpace ℂ ι)) (x : ι → ℂ)
      (h : ∀ i, T (b i) = x i • b i) :
      T.toMatrix F.toBasis F.toBasis = Unitary.conjStarAlgAut ℂ _ U (diagonal x) := by
    rw [Unitary.conjStarAlgAut_apply, ← toMatrix_eq_diagonal_of_apply_eq_smul b T x h]
    change T.toMatrix F.toBasis F.toBasis =
      F.toBasis.toMatrix b.toBasis * T.toMatrix b.toBasis b.toBasis * star (U : Matrix ι ι ℂ)
    rw [hstar, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  have hstd (C : Matrix ι ι ℂ) :
      (toEuclideanLin C).toMatrix F.toBasis F.toBasis = C := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin _ _ _
  refine ⟨U, fun i => (chi i).2.re, fun i => (chi i).1.re, ?_, ?_⟩
  · rw [← hstd A]
    apply hconj
    intro i
    have hi := (Submodule.mem_inf.mp (hmem i)).1
    rw [hreal L hL i hi]
    exact Module.End.mem_eigenspace_iff.mp hi
  · rw [← hstd B]
    apply hconj
    intro i
    have hi := (Submodule.mem_inf.mp (hmem i)).2
    rw [hreal R hR i hi]
    exact Module.End.mem_eigenspace_iff.mp hi
