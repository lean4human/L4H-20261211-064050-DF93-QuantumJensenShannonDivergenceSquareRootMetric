import Mathlib

open Matrix
open scoped ComplexOrder

theorem commute_of_trace_stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C B : Matrix ι ι ℂ) (hC : C.IsHermitian) (hB : B.IsHermitian)
    (stationary : ∀ K : Matrix ι ι ℂ, Kᴴ = -K →
      (C * (K * B - B * K)).trace.re = 0) :
    B * C = C * B := by
  let K := B * C - C * B
  have hk : Kᴴ = -K := by
    simp only [K, conjTranspose_sub, conjTranspose_mul, hB.eq, hC.eq]
    abel
  have ht :
      (C * (K * B - B * K)).trace = (K * K).trace := by
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc,
      trace_mul_comm (C * K) B, ← mul_assoc, ← trace_sub, ← sub_mul]
  have h0 := stationary K hk
  rw [ht] at h0
  have hstar : Kᴴ * K = -(K * K) := by rw [hk, neg_mul]
  have hre : (Kᴴ * K).trace.re = 0 := by
    rw [hstar, trace_neg, Complex.neg_re, h0, neg_zero]
  have him : (Kᴴ * K).trace.im = 0 := by
    rw [(isHermitian_conjTranspose_mul_self K).trace_eq_sum_eigenvalues]
    simp
  have hz : (Kᴴ * K).trace = 0 := by
    apply Complex.ext
    · simpa using hre
    · simpa using him
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp hz : K = 0)
