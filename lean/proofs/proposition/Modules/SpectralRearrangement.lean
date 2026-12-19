import Mathlib

open Equiv Finset

private theorem prod_add_rearrangement_on {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (x y : ι → ℝ) (hx : Antitone x) (hy : Antitone y)
    (hx₀ : ∀ i, 0 ≤ x i) (hy₀ : ∀ i, 0 ≤ y i)
    (σ : Perm ι) (hσ : ∀ i ∉ s, σ i = i) :
    (∏ i ∈ s, (x i + y i)) ≤ ∏ i ∈ s, (x i + y (σ i)) := by
  induction s using Finset.induction_on_max generalizing σ with
  | empty => simp
  | insert a s ha ih =>
    have ha₀ : a ∉ s := fun hm => (ha a hm).false
    rw [prod_insert ha₀, prod_insert ha₀]
    by_cases hfix : σ a = a
    · rw [hfix]
      apply mul_le_mul_of_nonneg_left (ih σ ?_) (add_nonneg (hx₀ _) (hy₀ _))
      intro i hi
      by_cases h : i = a
      · simpa [h] using hfix
      · exact hσ i (by simp [h, hi])
    · let b := σ.symm a
      have hσb : σ b = a := σ.apply_symm_apply a
      have hba : b ≠ a := fun h => hfix (h ▸ hσb)
      have hb : b ∈ s := by
        by_contra hm
        exact hba ((hσ b (by simp [hba, hm])).symm.trans hσb)
      have hσa : σ a ∈ s := by
        by_contra hm
        have hf := hσ (σ a) (by simp [hfix, hm])
        exact hfix (σ.injective hf)
      let τ : Perm ι := (swap a b).trans σ
      have hτa : τ a = a := by
        simp [τ, hσb]
      have hτb : τ b = σ a := by
        simp [τ]
      have hτ_other (i : ι) (hia : i ≠ a) (hib : i ≠ b) : τ i = σ i := by
        simp [τ, swap_apply_of_ne_of_ne hia hib]
      have hτ : ∀ i ∉ s, τ i = i := by
        intro i hi
        by_cases hia : i = a
        · simpa [hia] using hτa
        · rw [hτ_other i hia (ne_of_mem_of_not_mem hb hi).symm]
          exact hσ i (by simp [hia, hi])
      have hprod :
          (∏ i ∈ s.erase b, (x i + y (τ i))) = ∏ i ∈ s.erase b, (x i + y (σ i)) := by
        apply prod_congr rfl
        intro i hi
        rw [hτ_other _ (ne_of_mem_of_not_mem (mem_of_mem_erase hi) ha₀) (ne_of_mem_erase hi)]
      calc
        (x a + y a) * ∏ i ∈ s, (x i + y i) ≤
            (x a + y a) * ∏ i ∈ s, (x i + y (τ i)) :=
          mul_le_mul_of_nonneg_left (ih τ hτ) (add_nonneg (hx₀ _) (hy₀ _))
        _ = ((x a + y a) * (x b + y (σ a))) *
            ∏ i ∈ s.erase b, (x i + y (σ i)) := by
          rw [← mul_prod_erase s (fun i => x i + y (τ i)) hb, hτb, hprod, mul_assoc]
        _ ≤ ((x a + y (σ a)) * (x b + y a)) *
            ∏ i ∈ s.erase b, (x i + y (σ i)) := by
          apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _ => add_nonneg (hx₀ i) (hy₀ _)))
          nlinarith [mul_nonneg (sub_nonneg.mpr (hx (ha b hb).le))
            (sub_nonneg.mpr (hy (ha (σ a) hσa).le))]
        _ = (x a + y (σ a)) * ∏ i ∈ s, (x i + y (σ i)) := by
          rw [← mul_prod_erase s (fun i => x i + y (σ i)) hb, hσb, mul_assoc]

/-- For descending nonnegative spectra, same-order pairing minimizes the product of sums over
all permutations of the second spectrum. -/
theorem prod_add_rearrangement {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x y : ι → ℝ) (hx : Antitone x) (hy : Antitone y)
    (hx₀ : ∀ i, 0 ≤ x i) (hy₀ : ∀ i, 0 ≤ y i) (σ : Perm ι) :
    (∏ i, (x i + y i)) ≤ ∏ i, (x i + y (σ i)) :=
  prod_add_rearrangement_on univ x y hx hy hx₀ hy₀ σ (fun i hi => (hi (mem_univ i)).elim)
