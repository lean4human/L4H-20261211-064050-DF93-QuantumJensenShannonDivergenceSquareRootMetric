import Mathlib

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

theorem sqrt_memLp_two_of_integrable_nonneg (f : α → ℝ)
    (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  have hme : AEStronglyMeasurable (fun x => Real.sqrt (f x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hme]
  refine hf.congr ?_
  filter_upwards [hn] with x hx
  exact (Real.sq_sqrt hx).symm

theorem lpNorm_sqrt_eq_sqrt_integral (f : α → ℝ)
    (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    lpNorm (fun x => Real.sqrt (f x)) 2 μ = Real.sqrt (∫ x, f x ∂μ) := by
  have hme := (sqrt_memLp_two_of_integrable_nonneg μ f hf hn).aestronglyMeasurable
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hme]
  norm_num
  rw [Real.sqrt_eq_rpow]
  congr 1
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  exact Real.sq_sqrt hx

theorem sqrt_integral_triangle_of_sqrt_pointwise
    (a b c : α → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (han : ∀ᵐ x ∂μ, 0 ≤ a x) (hbn : ∀ᵐ x ∂μ, 0 ≤ b x) (hcn : ∀ᵐ x ∂μ, 0 ≤ c x)
    (ht : ∀ᵐ x ∂μ, Real.sqrt (c x) ≤ Real.sqrt (a x) + Real.sqrt (b x)) :
    Real.sqrt (∫ x, c x ∂μ) ≤ Real.sqrt (∫ x, a x ∂μ) + Real.sqrt (∫ x, b x ∂μ) := by
  let A x := Real.sqrt (a x)
  let B x := Real.sqrt (b x)
  let C x := Real.sqrt (c x)
  have hA : MemLp A 2 μ := sqrt_memLp_two_of_integrable_nonneg μ a ha han
  have hB : MemLp B 2 μ := sqrt_memLp_two_of_integrable_nonneg μ b hb hbn
  have hC : MemLp C 2 μ := sqrt_memLp_two_of_integrable_nonneg μ c hc hcn
  have hnorm : ∀ᵐ x ∂μ, ‖C x‖ ≤ ‖(A + B) x‖ := by
    filter_upwards [ht] with x hx
    simpa [A, B, C, Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using hx
  have mono : lpNorm C 2 μ ≤ lpNorm (A + B) 2 μ := by
    simp only [← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hA.add hB).eLpNorm_ne_top
      (eLpNorm_mono_ae hC.aestronglyMeasurable hnorm)
  have tri : lpNorm C 2 μ ≤ lpNorm A 2 μ + lpNorm B 2 μ :=
    mono.trans (lpNorm_add_le hA (by norm_num))
  simpa only [A, B, C, lpNorm_sqrt_eq_sqrt_integral μ a ha han,
    lpNorm_sqrt_eq_sqrt_integral μ b hb hbn, lpNorm_sqrt_eq_sqrt_integral μ c hc hcn] using tri
