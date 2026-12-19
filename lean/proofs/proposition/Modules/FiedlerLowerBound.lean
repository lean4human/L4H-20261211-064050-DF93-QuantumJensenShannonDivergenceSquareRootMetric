import CompactUnitaryOrbit
import OrbitMinimum
import CommutingDeterminantBound

open Matrix
open scoped ComplexOrder

/-- Fiedler's lower bound for the determinant of the sum of positive definite matrices. -/
theorem fiedler_det_add_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    (∏ i, (hA.1.eigenvalues₀ i + hB.1.eigenvalues₀ i)) ≤ (A + B).det.re := by
  obtain ⟨U, hU⟩ := exists_unitary_det_add_minimum A B
  let B' := Unitary.conjStarAlgAut ℂ _ U B
  have hB' : B'.PosDef := by
    unfold B'
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact hB.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit Unitary.isUnit_coe)
  have hm (V : Matrix ι ι ℂ) (hV : Vᴴ * V = 1) :
      (A + B').det.re ≤ (A + V * B' * Vᴴ).det.re := by
    let v : unitaryGroup ι ℂ := ⟨V, Matrix.mem_unitaryGroup_iff'.mpr hV⟩
    have e := hU (v * U)
    have k : Unitary.conjStarAlgAut ℂ _ (v * U) B = V * B' * Vᴴ := by
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      change (V * (U : Matrix ι ι ℂ)) * B * (V * (U : Matrix ι ι ℂ))ᴴ = _
      rw [conjTranspose_mul]
      dsimp only [B']
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      noncomm_ring
    rwa [k] at e
  have hcomm := commute_of_det_orbit_minimum A B' hA hB' hm
  exact determinant_add_ge_sorted_spectra_of_conj_min hA.posSemidef hB.posSemidef
    ⟨U, hcomm, by simpa using hU 1⟩

theorem fiedler_det_add_lower_bound_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    (∏ i, (hA.1.eigenvalues i + hB.1.eigenvalues i)) ≤ (A + B).det.re := by
  rw [show (∏ i, (hA.1.eigenvalues i + hB.1.eigenvalues i)) =
      ∏ j, (hA.1.eigenvalues₀ j + hB.1.eigenvalues₀ j) from
    Fintype.prod_equiv ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm) _ _ fun _ => rfl]
  exact fiedler_det_add_lower_bound A B hA hB
