import Target
import JensenShannonDefinite
import StrictMatrixLogDet
import FiedlerLowerBound

open scoped ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  intro ρ σ
  change 0 ≤ matrixJensenShannonDistance ρ.val σ.val ∧
    (matrixJensenShannonDistance ρ.val σ.val = 0 ↔ ρ = σ) ∧
    matrixJensenShannonDistance ρ.val σ.val = matrixJensenShannonDistance σ.val ρ.val ∧
    (∀ τ : {A : Matrix (Fin n) (Fin n) ℂ // A.PosSemidef ∧ A.trace = 1},
      matrixJensenShannonDistance ρ.val τ.val ≤
        matrixJensenShannonDistance ρ.val σ.val + matrixJensenShannonDistance σ.val τ.val)
  refine ⟨matrixJensenShannonDistance_nonneg _ _, ?_,
    matrixJensenShannonDistance_symm _ _, ?_⟩
  · constructor
    · intro h
      by_contra hne
      have hv : ρ.val ≠ σ.val := fun e => hne (Subtype.ext e)
      have hpos := matrixJensenShannonDistance_pos_of_shifted_pos ρ.property.1 σ.property.1
        (fun _ ht => matrixShiftedLogDetGap_pos ρ.property.1 σ.property.1 hv ht)
      exact hpos.ne' h
    · rintro rfl
      exact matrixJensenShannonDistance_self _
  · intro τ
    apply matrixJensenShannon_triangle_of_shifted_triangle ρ.property.1 σ.property.1 τ.property.1
    intro t ht
    exact matrixShiftedLogDetGap_sqrt_triangle_of_fiedler
      fiedler_det_add_lower_bound_eigenvalues ρ.property.1 σ.property.1 τ.property.1 ht
