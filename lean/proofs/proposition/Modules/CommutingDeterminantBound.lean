import JointDiagonalization
import SpectralRearrangement

open Matrix Equiv
open scoped ComplexOrder

private theorem sorted_spectrum_of_unitary_diagonalization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℝ)
    (U : unitaryGroup ι ℂ)
    (h : A = Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (x i : ℂ)))) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i, x (e i) = hA.eigenvalues₀ i := by
  classical
  have hpoly : A.charpoly = (diagonal (fun i => (x i : ℂ))).charpoly := by
    rw [h, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  have hroots : A.charpoly.roots = (Finset.univ : Finset ι).val.map (fun i => (x i : ℂ)) := by
    rw [hpoly, charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hrootRe : A.charpoly.roots.map Complex.re = (Finset.univ : Finset ι).val.map x := by
    rw [hroots, Multiset.map_map]
    simp
  let e := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℝ := x ∘ e
  let σ := Tuple.sort (fun i => OrderDual.toDual (f i))
  have hf : Antitone (f ∘ σ) := Tuple.monotone_sort (fun i => OrderDual.toDual (f i))
  have hlist (v : Fin (Fintype.card ι) → ℝ) :
      (Finset.univ : Finset (Fin (Fintype.card ι))).val.map v =
        (List.ofFn v : Multiset ℝ) := by
    simp [Fin.univ_val_map]
  have hmultiset : (List.ofFn f : Multiset ℝ) = A.charpoly.roots.map Complex.re := by
    rw [hrootRe, ← hlist]
    change (Finset.univ : Finset (Fin (Fintype.card ι))).val.map (x ∘ e) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  have hperm : List.Perm (List.ofFn f) (List.ofFn hA.eigenvalues₀) := by
    apply Multiset.coe_eq_coe.mp
    rw [hmultiset, hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, ← hlist]
    simp [Function.comp_def]
  have heq : f ∘ σ = hA.eigenvalues₀ := by
    apply List.ofFn_injective
    exact ((σ.ofFn_comp_perm f).trans hperm).eq_of_pairwise'
      hf.sortedGE_ofFn.pairwise hA.eigenvalues₀_antitone.sortedGE_ofFn.pairwise
  exact ⟨σ.trans e, fun i => congrFun heq i⟩

/-- The descending same-order eigenvalue product is a lower bound for the determinant of the sum
of a commuting positive semidefinite pair. -/
theorem determinant_add_ge_sorted_spectra_of_commute
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : Commute A B) :
    (∏ i, (hA.1.eigenvalues₀ i + hB.1.eigenvalues₀ i)) ≤ (A + B).det.re := by
  obtain ⟨U, x, y, hAx, hBy⟩ := exists_joint_unitary_diagonalization hA.1 hB.1 hAB
  obtain ⟨eA, heA⟩ := sorted_spectrum_of_unitary_diagonalization hA.1 x U hAx
  obtain ⟨eB, heB⟩ := sorted_spectrum_of_unitary_diagonalization hB.1 y U hBy
  have hsum : (A + B).det.re = ∏ i, (x i + y i) := by
    rw [hAx, hBy, ← map_add, diagonal_add, Unitary.conjStarAlgAut_apply, det_mul, det_mul]
    have hunit : (U : Matrix ι ι ℂ).det * (star (U : Matrix ι ι ℂ)).det = 1 := by
      rw [← det_mul]
      exact (congrArg det (Unitary.mul_star_self_of_mem U.property)).trans det_one
    rw [mul_comm (U : Matrix ι ι ℂ).det, mul_assoc, hunit, mul_one, det_diagonal]
    change (∏ i, ((x i : ℂ) + (y i : ℂ))).re = _
    simp_rw [← Complex.ofReal_add]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hsum, ← eA.prod_comp]
  let σ := eA.trans eB.symm
  have heB' (i : Fin (Fintype.card ι)) : y (eA i) = hB.1.eigenvalues₀ (σ i) := by
    rw [← heB (σ i)]
    simp [σ]
  simp only [heA, heB']
  have hnonneg (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (i : Fin (Fintype.card ι)) :
      0 ≤ hM.1.eigenvalues₀ i := by
    simpa [Matrix.IsHermitian.eigenvalues] using
      hM.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i)
  exact prod_add_rearrangement _ _ hA.1.eigenvalues₀_antitone hB.1.eigenvalues₀_antitone
    (hnonneg A hA) (hnonneg B hB) σ

/-- An orbit point attaining no greater determinant and commuting with the first matrix
suffices for the same-order determinant bound on the original pair. -/
theorem determinant_add_ge_sorted_spectra_of_conj_min
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hmin : ∃ U : unitaryGroup ι ℂ,
      Commute A (Unitary.conjStarAlgAut ℂ _ U B) ∧
      (A + Unitary.conjStarAlgAut ℂ _ U B).det.re ≤ (A + B).det.re) :
    (∏ i, (hA.1.eigenvalues₀ i + hB.1.eigenvalues₀ i)) ≤ (A + B).det.re := by
  obtain ⟨U, hcomm, hle⟩ := hmin
  let B' := Unitary.conjStarAlgAut ℂ _ U B
  have hB' : B'.PosSemidef := by
    unfold B'
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact hB.mul_mul_conjTranspose_same _
  have hpoly : B'.charpoly = B.charpoly := by
    unfold B'
    rw [Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  have hspec : hB'.1.eigenvalues₀ = hB.1.eigenvalues₀ := by
    apply List.ofFn_injective
    rw [← hB'.1.sort_roots_charpoly_eq_eigenvalues₀, ← hB.1.sort_roots_charpoly_eq_eigenvalues₀,
      hpoly]
  exact (hspec ▸ determinant_add_ge_sorted_spectra_of_commute hA hB' hcomm).trans hle
