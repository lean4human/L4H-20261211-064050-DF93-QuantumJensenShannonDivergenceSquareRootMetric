import JensenShannonIntegral

open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem trace_re_log_eq_log_det_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (CFC.log A).trace.re = Real.log A.det.re := by
  rw [CFC.log, hA.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle]
  have hunit : (star (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)) *
      (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.1.eigenvectorUnitary.property
  rw [hunit, one_mul, Matrix.trace_diagonal, hA.1.det_eq_prod_eigenvalues]
  change (∑ i, (Real.log (hA.1.eigenvalues i) : ℂ)).re =
    Real.log (∏ i, (hA.1.eigenvalues i : ℂ)).re
  rw [← Complex.ofReal_prod, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_re]
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]

private theorem trace_re_le_of_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have htrace := (Matrix.le_iff.mp h).trace_nonneg
  have hre := (Complex.nonneg_iff.mp htrace).1
  rw [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hre
  exact hre

/-- The logarithm of the determinant is midpoint concave on positive definite complex matrices. -/
theorem matrixLogDetMidpointGap_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ Real.log (((1 / 2 : ℂ) • (A + B)).det.re) -
      (Real.log A.det.re + Real.log B.det.re) / 2 := by
  let M := (1 / 2 : ℝ) • (A + B)
  have hM : M.PosDef := (hA.add hB).smul (by norm_num : 0 < (1 / 2 : ℝ))
  have hM_eq : M = (1 / 2 : ℂ) • (A + B) := by
    simp [M, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hconc : ConcaveOn ℝ {A : Matrix ι ι ℂ | IsStrictlyPositive A} CFC.log :=
    CFC.concaveOn_log
  have h : (1 / 2 : ℝ) • CFC.log A + (1 / 2 : ℝ) • CFC.log B ≤
      CFC.log ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) :=
    hconc.2 hA.isStrictlyPositive hB.isStrictlyPositive (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = M :=
    (smul_add _ _ _).symm
  rw [hmid] at h
  have htrace := trace_re_le_of_le h
  rw [trace_re_log_eq_log_det_re hM, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Complex.add_re] at htrace
  simp only [Complex.smul_re, smul_eq_mul,
    trace_re_log_eq_log_det_re hA, trace_re_log_eq_log_det_re hB] at htrace
  rw [← hM_eq]
  linarith

/-- A common positive shift allows the log-determinant midpoint inequality on semidefinite inputs. -/
theorem matrixShiftedLogDetGap_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    0 ≤ matrixShiftedLogDetGap A B t := by
  have hshift : ((t : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    have h := (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef).smul ht
    have hscalar : t • (1 : Matrix ι ι ℂ) = (t : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [Algebra.smul_def]
    exact hscalar ▸ h
  have h := matrixLogDetMidpointGap_nonneg (Matrix.PosDef.posSemidef_add hA hshift)
    (Matrix.PosDef.posSemidef_add hB hshift)
  unfold matrixShiftedLogDetGap
  have hM : (1 / 2 : ℂ) • ((A + (t : ℂ) • 1) + (B + (t : ℂ) • 1)) =
      (1 / 2 : ℂ) • (A + B) + (t : ℂ) • 1 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rwa [hM] at h

/-- Virosztek's integral formula on all positive semidefinite complex matrices. -/
theorem matrixJensenShannonGap_eq_integral_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IntegrableOn (matrixShiftedLogDetGap A B) (Ioi 0) ∧
      (∫ t in Ioi 0, matrixShiftedLogDetGap A B t) =
        matrixEntropyFromRoots ((1 / 2 : ℂ) • (A + B)) -
          (matrixEntropyFromRoots A + matrixEntropyFromRoots B) / 2 :=
  matrixJensenShannonGap_eq_integral hA hB (fun _ ht => matrixShiftedLogDetGap_nonneg hA hB ht)
