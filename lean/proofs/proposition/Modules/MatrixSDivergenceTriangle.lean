import ScalarSDivergence
import MatrixLogDet

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square-root midpoint gap of the log determinant. -/
noncomputable def matrixSDivergence (A B : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (Real.log (((1 / 2 : ℂ) • (A + B)).det.re) -
    (Real.log A.det.re + Real.log B.det.re) / 2)

private theorem det_re_pos {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  rw [hA.1.det_eq_prod_eigenvalues]
  change 0 < (∏ i, (hA.1.eigenvalues i : ℂ)).re
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_pos (fun i _ => hA.eigenvalues_pos i)

omit [Fintype ι] [DecidableEq ι] in
private theorem midpoint_posDef {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    ((1 / 2 : ℂ) • (A + B)).PosDef := by
  let M := (1 / 2 : ℝ) • (A + B)
  have hM : M.PosDef := (hA.add hB).smul (by norm_num : 0 < (1 / 2 : ℝ))
  have hM_eq : M = (1 / 2 : ℂ) • (A + B) := by
    simp [M, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact hM_eq ▸ hM

private theorem det_re_star_mul_mul (P A : Matrix ι ι ℂ) :
    (star P * A * P).det.re = Complex.normSq P.det * A.det.re := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  rw [show star P.det * A.det * P.det = (Complex.normSq P.det : ℂ) * A.det by
    calc
      star P.det * A.det * P.det = ((starRingEnd ℂ) P.det * P.det) * A.det := by
        change star P.det * A.det * P.det = (star P.det * P.det) * A.det
        ring
      _ = _ := by rw [← Complex.normSq_eq_conj_mul_self]]
  simp

/-- Sra's congruence invariance on positive definite inputs. -/
theorem matrixSDivergence_star_mul_mul {A B P : Matrix ι ι ℂ} (hA : A.PosDef)
    (hB : B.PosDef) (hP : P.det ≠ 0) :
    matrixSDivergence (star P * A * P) (star P * B * P) = matrixSDivergence A B := by
  have hm : (1 / 2 : ℂ) • (star P * A * P + star P * B * P) =
      star P * ((1 / 2 : ℂ) • (A + B)) * P := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
  have hp : Complex.normSq P.det ≠ 0 := Complex.normSq_pos.mpr hP |>.ne'
  unfold matrixSDivergence
  rw [hm, det_re_star_mul_mul, det_re_star_mul_mul, det_re_star_mul_mul]
  rw [Real.log_mul hp (det_re_pos (midpoint_posDef hA hB)).ne',
    Real.log_mul hp (det_re_pos hA).ne', Real.log_mul hp (det_re_pos hB).ne']
  congr 1
  ring

private noncomputable def spectralDiagonal (x : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i => (x i : ℂ))

theorem matrixSDivergence_diagonal (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    matrixSDivergence (spectralDiagonal x) (spectralDiagonal y) = diagonalSDivergence x y :=
  (diagonalSDivergence_eq_complexLogdet x y hx hy).symm

/-- A matrix can be diagonalized inside the divergence from the identity. -/
theorem matrixSDivergence_one_eigenvalues {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    matrixSDivergence 1 A = diagonalSDivergence (fun _ => 1) hA.1.eigenvalues := by
  let U : Matrix ι ι ℂ := hA.1.eigenvectorUnitary
  have hunit : star U * U = 1 :=
    Unitary.star_mul_self_of_mem hA.1.eigenvectorUnitary.property
  have hUd : U.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hunit
  have hdiag : star U * A * U = spectralDiagonal hA.1.eigenvalues := by
    exact (Unitary.conjStarAlgAut_star_apply (S := ℂ) hA.1.eigenvectorUnitary A).symm.trans
      hA.1.conjStarAlgAut_star_eigenvectorUnitary
  calc
    matrixSDivergence 1 A = matrixSDivergence (star U * 1 * U) (star U * A * U) :=
      (matrixSDivergence_star_mul_mul Matrix.PosDef.one hA hUd).symm
    _ = diagonalSDivergence (fun _ => 1) hA.1.eigenvalues := by
      rw [mul_one, hunit, hdiag, ← Matrix.diagonal_one]
      exact matrixSDivergence_diagonal _ _ (fun _ => zero_lt_one) hA.eigenvalues_pos

/-- Fiedler's same-order bound on the determinant of a sum implies the corresponding distance comparison. -/
theorem diagonalSDivergence_le_matrixSDivergence {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hF : (∏ i, (hA.1.eigenvalues i + hB.1.eigenvalues i)) ≤ (A + B).det.re) :
    diagonalSDivergence hA.1.eigenvalues hB.1.eigenvalues ≤ matrixSDivergence A B := by
  let X := spectralDiagonal hA.1.eigenvalues
  let Y := spectralDiagonal hB.1.eigenvalues
  have hX : X.PosDef := Matrix.posDef_diagonal_iff.mpr (fun i =>
    Complex.pos_iff.mpr ⟨hA.eigenvalues_pos i, rfl⟩)
  have hY : Y.PosDef := Matrix.posDef_diagonal_iff.mpr (fun i =>
    Complex.pos_iff.mpr ⟨hB.eigenvalues_pos i, rfl⟩)
  have hXd : X.det = A.det := by
    rw [hA.1.det_eq_prod_eigenvalues]
    exact Matrix.det_diagonal
  have hYd : Y.det = B.det := by
    rw [hB.1.det_eq_prod_eigenvalues]
    exact Matrix.det_diagonal
  have hsum : (X + Y).det.re = ∏ i, (hA.1.eigenvalues i + hB.1.eigenvalues i) := by
    simp only [X, Y, spectralDiagonal, Matrix.diagonal_add, Matrix.det_diagonal,
      ← Complex.ofReal_add, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hscaled (M : Matrix ι ι ℂ) :
      (((1 / 2 : ℂ) • M).det.re) = (1 / 2 : ℝ) ^ Fintype.card ι * M.det.re := by
    rw [Matrix.det_smul]
    rw [← show (((1 / 2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) =
      (1 / 2 : ℂ) ^ Fintype.card ι by simp]
    exact Complex.re_ofReal_mul _ _
  have hle : (((1 / 2 : ℂ) • (X + Y)).det.re) ≤ (((1 / 2 : ℂ) • (A + B)).det.re) := by
    rw [hscaled, hscaled, hsum]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  rw [← matrixSDivergence_diagonal _ _ hA.eigenvalues_pos hB.eigenvalues_pos]
  change matrixSDivergence X Y ≤ matrixSDivergence A B
  unfold matrixSDivergence
  rw [hXd, hYd]
  exact Real.sqrt_le_sqrt (sub_le_sub_right
    (Real.log_le_log (det_re_pos (midpoint_posDef hX hY)) hle) _)

/-- Congruence by an invertible matrix sends a positive definite matrix to the identity. -/
theorem exists_matrixSDivergence_whitening {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    ∃ P : Matrix ι ι ℂ, P.det ≠ 0 ∧ star P * A * P = 1 := by
  let S := CFC.sqrt A
  have hS₂ : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hS : star S = S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hdet : IsUnit S.det := Matrix.isUnit_det_of_right_inverse (B := S * A⁻¹) (by
    calc
      S * (S * A⁻¹) = A * A⁻¹ := by rw [← Matrix.mul_assoc, hS₂]
      _ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit))
  have hsi : star S⁻¹ = S⁻¹ := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv] using
      congrArg Inv.inv hS
  refine ⟨S⁻¹, (Matrix.isUnit_nonsing_inv_det _ hdet).ne_zero, ?_⟩
  rw [hsi, ← hS₂, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul,
    Matrix.mul_nonsing_inv _ hdet]

variable (fiedler : ∀ (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef),
  (∏ i, (hA.1.eigenvalues i + hB.1.eigenvalues i)) ≤ (A + B).det.re)
include fiedler

/-- Sra's triangle inequality with the same-order determinantal estimate as an explicit premise. -/
theorem matrixSDivergence_triangle_of_fiedler
    {A B C : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    matrixSDivergence A C ≤ matrixSDivergence A B + matrixSDivergence B C := by
  obtain ⟨P, hP, hAP⟩ := exists_matrixSDivergence_whitening hA
  let B' := star P * B * P
  let C' := star P * C * P
  have hPU : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
  have hB' : B'.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hPU).mpr hB
  have hC' : C'.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hPU).mpr hC
  have h₁ : matrixSDivergence 1 C' = matrixSDivergence A C := by
    rw [← hAP]
    exact matrixSDivergence_star_mul_mul hA hC hP
  have h₂ : matrixSDivergence 1 B' = matrixSDivergence A B := by
    rw [← hAP]
    exact matrixSDivergence_star_mul_mul hA hB hP
  have h₃ : matrixSDivergence B' C' = matrixSDivergence B C :=
    matrixSDivergence_star_mul_mul hB hC hP
  rw [← h₁, ← h₂, ← h₃, matrixSDivergence_one_eigenvalues hC',
    matrixSDivergence_one_eigenvalues hB']
  exact (diagonalSDivergence_triangle _ _ _ (fun _ => zero_lt_one)
    hB'.eigenvalues_pos hC'.eigenvalues_pos).trans
      (add_le_add_right (diagonalSDivergence_le_matrixSDivergence hB' hC'
        (fiedler B' C' hB' hC')) _)

/-- A common positive shift supplies Sra's triangle inequality for the integrand used in
Virosztek's Jensen–Shannon distance proof. -/
theorem matrixShiftedLogDetGap_sqrt_triangle_of_fiedler
    {A B C : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt (matrixShiftedLogDetGap A C t) ≤
      Real.sqrt (matrixShiftedLogDetGap A B t) + Real.sqrt (matrixShiftedLogDetGap B C t) := by
  have hshift : ((t : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    have h := (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef).smul ht
    have hscalar : t • (1 : Matrix ι ι ℂ) = (t : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [Algebra.smul_def]
    exact hscalar ▸ h
  have link (X Y : Matrix ι ι ℂ) : Real.sqrt (matrixShiftedLogDetGap X Y t) =
      matrixSDivergence (X + (t : ℂ) • 1) (Y + (t : ℂ) • 1) := by
    have hmid : (1 / 2 : ℂ) • (X + (t : ℂ) • 1 + (Y + (t : ℂ) • 1)) =
        (1 / 2 : ℂ) • (X + Y) + (t : ℂ) • 1 := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    simp only [matrixShiftedLogDetGap, matrixSDivergence, hmid]
  rw [link, link, link]
  exact matrixSDivergence_triangle_of_fiedler fiedler
    (Matrix.PosDef.posSemidef_add hA hshift) (Matrix.PosDef.posSemidef_add hB hshift)
    (Matrix.PosDef.posSemidef_add hC hshift)

end
