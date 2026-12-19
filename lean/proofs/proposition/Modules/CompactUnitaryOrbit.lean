import Mathlib

open Matrix Set
open scoped Matrix.Norms.L2Operator

/-- The real part of the determinant attains its minimum on a finite-dimensional unitary orbit. -/
theorem exists_unitary_det_add_minimum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    ∃ U : unitaryGroup ι ℂ, ∀ V : unitaryGroup ι ℂ,
      (A + Unitary.conjStarAlgAut ℂ _ U B).det.re ≤
        (A + Unitary.conjStarAlgAut ℂ _ V B).det.re := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · let := hEmpty
    exact ⟨1, fun V => Subsingleton.elim (1 : unitaryGroup ι ℂ) V ▸ le_rfl⟩
  · let := hNonempty
    let K : Set (Matrix ι ι ℂ) := unitaryGroup ι ℂ
    have hbounded : K ⊆ Metric.closedBall 0 1 := by
      intro U hU
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (CStarRing.norm_coe_unitary (⟨U, hU⟩ : unitaryGroup ι ℂ)).le
    have hcompact : IsCompact K :=
      (isCompact_closedBall 0 1).of_isClosed_subset isClosed_unitary hbounded
    have hnonempty : K.Nonempty := ⟨1, (1 : unitaryGroup ι ℂ).property⟩
    let f := fun U : Matrix ι ι ℂ => (A + U * B * star U).det.re
    have hf : Continuous f := by
      unfold f
      fun_prop
    obtain ⟨U, hU, hmin⟩ := hcompact.exists_isMinOn hnonempty hf.continuousOn
    refine ⟨⟨U, hU⟩, fun V => ?_⟩
    change f U ≤ f (V : Matrix ι ι ℂ)
    exact hmin V.property
