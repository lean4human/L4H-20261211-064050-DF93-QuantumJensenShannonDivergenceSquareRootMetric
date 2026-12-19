import JensenShannonTriangle

open Matrix MeasureTheory Set
open scoped ComplexOrder

theorem matrixJensenShannonDistance_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    0 ≤ matrixJensenShannonDistance A B := Real.sqrt_nonneg _

theorem matrixJensenShannonDistance_symm
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    matrixJensenShannonDistance A B = matrixJensenShannonDistance B A := by
  unfold matrixJensenShannonDistance
  rw [add_comm A B, add_comm (matrixEntropyFromRoots A) (matrixEntropyFromRoots B)]

theorem matrixJensenShannonDistance_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    matrixJensenShannonDistance A A = 0 := by
  have h : (1 / 2 : ℂ) • (A + A) = A := by
    rw [← two_smul ℂ A, smul_smul]
    norm_num
  unfold matrixJensenShannonDistance
  rw [h]
  rw [show (matrixEntropyFromRoots A + matrixEntropyFromRoots A) / 2 =
    matrixEntropyFromRoots A by ring, sub_self, Real.sqrt_zero]

theorem matrixJensenShannonDistance_pos_of_shifted_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hstrict : ∀ t ∈ Ioi 0, 0 < matrixShiftedLogDetGap A B t) :
    0 < matrixJensenShannonDistance A B := by
  obtain ⟨hint, hg⟩ := matrixJensenShannonGap_eq_integral_of_posSemidef hA hB
  unfold matrixJensenShannonDistance
  rw [← hg]
  apply Real.sqrt_pos.mpr
  have hm : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  apply (setIntegral_pos_iff_support_of_nonneg_ae (hm.mono fun t ht => (hstrict t ht).le) hint).2
  have heq : Function.support (matrixShiftedLogDetGap A B) ∩ Ioi 0 = Ioi 0 := by
    apply inter_eq_right.mpr
    intro t ht
    exact (hstrict t ht).ne'
  rw [heq, Real.volume_Ioi]
  exact lt_of_le_of_ne bot_le bot_ne_top
