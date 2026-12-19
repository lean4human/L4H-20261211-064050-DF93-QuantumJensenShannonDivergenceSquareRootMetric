import MatrixSDivergenceTriangle

open Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem scalarSDivergence_one_sq_pos {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) :
    0 < scalarSDivergence 1 a ^ 2 := by
  rw [scalarSDivergence_sq _ _ zero_lt_one ha]
  have h : (1 / 2 : ℝ) • log 1 + (1 / 2 : ℝ) • log a <
      log ((1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • a) :=
    strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr ha) hne.symm
      (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • a = (1 + a) / 2 by
    simp only [smul_eq_mul]; ring] at h
  simp only [smul_eq_mul] at h
  linarith

private theorem matrixSDivergence_one_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (hne : A ≠ 1) :
    0 < matrixSDivergence 1 A := by
  have hne_eigen : ∃ i, hA.1.eigenvalues i ≠ 1 := by
    by_contra! heigen
    apply hne
    rw [hA.1.spectral_theorem]
    simp [Function.comp_def, heigen]
  obtain ⟨i, hi⟩ := hne_eigen
  rw [matrixSDivergence_one_eigenvalues hA]
  apply Real.sqrt_pos.2
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
    scalarSDivergence_one_sq_pos (hA.eigenvalues_pos i) hi⟩

/-- Different positive definite complex matrices have a strictly positive midpoint log-det gap. -/
theorem matrixLogDetMidpointGap_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hne : A ≠ B) :
    0 < Real.log (((1 / 2 : ℂ) • (A + B)).det.re) -
      (Real.log A.det.re + Real.log B.det.re) / 2 := by
  obtain ⟨P, hP, hAP⟩ := exists_matrixSDivergence_whitening hA
  let B' := star P * B * P
  have hPU : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
  have hB' : B'.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hPU).mpr hB
  have hB'ne : B' ≠ 1 := by
    intro heq
    apply hne
    have hcong : star P * A * P = star P * B * P := hAP.trans heq.symm
    exact (hPU.star.mul_right_inj.mp (hPU.mul_left_inj.mp hcong))
  have hD : 0 < matrixSDivergence A B := by
    rw [← matrixSDivergence_star_mul_mul hA hB hP, hAP]
    exact matrixSDivergence_one_pos hB' hB'ne
  exact Real.sqrt_pos.mp hD

/-- Distinct semidefinite matrices have a positive shifted log-det gap at every positive shift. -/
theorem matrixShiftedLogDetGap_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hne : A ≠ B)
    {t : ℝ} (ht : 0 < t) : 0 < matrixShiftedLogDetGap A B t := by
  have hshift : ((t : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    have h := (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef).smul ht
    have hscalar : t • (1 : Matrix ι ι ℂ) = (t : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [Algebra.smul_def]
    exact hscalar ▸ h
  have h := matrixLogDetMidpointGap_pos (Matrix.PosDef.posSemidef_add hA hshift)
    (Matrix.PosDef.posSemidef_add hB hshift) (fun heq => hne (add_right_cancel heq))
  unfold matrixShiftedLogDetGap
  have hM : (1 / 2 : ℂ) • ((A + (t : ℂ) • 1) + (B + (t : ℂ) • 1)) =
      (1 / 2 : ℂ) • (A + B) + (t : ℂ) • 1 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rwa [hM] at h
