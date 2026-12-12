import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    let DensityMatrix := {A : Matrix (Fin n) (Fin n) ℂ // A.PosSemidef ∧ A.trace = 1}
    let entropy : Matrix (Fin n) (Fin n) ℂ → ℝ := fun A =>
      (A.charpoly.roots.map (fun z : ℂ => -(z.re * Real.log z.re))).sum
    let distance : DensityMatrix → DensityMatrix → ℝ := fun ρ σ =>
      Real.sqrt (entropy ((1 / 2 : ℂ) • (ρ.val + σ.val)) -
        (entropy ρ.val + entropy σ.val) / 2)
    ∀ ρ σ : DensityMatrix,
      0 ≤ distance ρ σ ∧
      (distance ρ σ = 0 ↔ ρ = σ) ∧
      distance ρ σ = distance σ ρ ∧
      (∀ τ : DensityMatrix, distance ρ τ ≤ distance ρ σ + distance σ τ)
