import Mathlib

open Matrix

theorem cayley_of_commuting_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : IsUnit P.det) (hc : Commute P Pᴴ) :
    let U := Pᴴ * P⁻¹
    Uᴴ * U = 1 ∧ P * U = Pᴴ := by
  intro U
  have hQ : IsUnit (Pᴴ).det := by
    rw [det_conjTranspose]
    exact hP.star
  refine ⟨?_, ?_⟩
  · calc
      Uᴴ * U = (Pᴴ)⁻¹ * (P * Pᴴ) * P⁻¹ := by
        simp only [U, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
        noncomm_ring
      _ = (Pᴴ)⁻¹ * (Pᴴ * P) * P⁻¹ := by rw [hc.eq]
      _ = 1 := by rw [← mul_assoc (Pᴴ)⁻¹ Pᴴ P,
        nonsing_inv_mul _ hQ, one_mul, mul_nonsing_inv _ hP]
  · rw [show U = Pᴴ * P⁻¹ from rfl, ← mul_assoc, hc.eq, mul_assoc,
      mul_nonsing_inv _ hP, mul_one]

theorem cayley_det_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B P : Matrix ι ι ℂ) (hP : IsUnit P.det) (hc : Commute P Pᴴ) :
    let U := Pᴴ * P⁻¹
    (P * A * Pᴴ + Pᴴ * B * P).det =
      P.det * (A + U * B * Uᴴ).det * (Pᴴ).det := by
  intro U
  have h := (cayley_of_commuting_adjoint P hP hc).2
  change P * U = Pᴴ at h
  have h' := congrArg conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h'
  rw [← det_mul, ← det_mul]
  congr 1
  calc
    _ = P * A * Pᴴ + (P * U) * B * (Uᴴ * Pᴴ) := by rw [h, h']
    _ = _ := by noncomm_ring
