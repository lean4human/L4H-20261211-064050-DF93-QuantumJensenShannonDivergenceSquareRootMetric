import MatrixLogDet
import IntegralTriangle

open MeasureTheory Set
open scoped ComplexOrder

noncomputable def matrixJensenShannonDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (matrixEntropyFromRoots ((1 / 2 : ℂ) • (A + B)) -
    (matrixEntropyFromRoots A + matrixEntropyFromRoots B) / 2)

theorem matrixJensenShannon_triangle_of_shifted_triangle
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (htri : ∀ t ∈ Ioi 0, Real.sqrt (matrixShiftedLogDetGap A C t) ≤
      Real.sqrt (matrixShiftedLogDetGap A B t) + Real.sqrt (matrixShiftedLogDetGap B C t)) :
    matrixJensenShannonDistance A C ≤
      matrixJensenShannonDistance A B + matrixJensenShannonDistance B C := by
  have mui : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have ab := matrixJensenShannonGap_eq_integral_of_posSemidef hA hB
  have bc := matrixJensenShannonGap_eq_integral_of_posSemidef hB hC
  have ac := matrixJensenShannonGap_eq_integral_of_posSemidef hA hC
  unfold matrixJensenShannonDistance
  rw [← ac.2, ← ab.2, ← bc.2]
  exact sqrt_integral_triangle_of_sqrt_pointwise _
    (matrixShiftedLogDetGap A B) (matrixShiftedLogDetGap B C) (matrixShiftedLogDetGap A C)
    ab.1 bc.1 ac.1
    (mui.mono fun _ ht => matrixShiftedLogDetGap_nonneg hA hB ht)
    (mui.mono fun _ ht => matrixShiftedLogDetGap_nonneg hB hC ht)
    (mui.mono fun _ ht => matrixShiftedLogDetGap_nonneg hA hC ht) (mui.mono htri)
