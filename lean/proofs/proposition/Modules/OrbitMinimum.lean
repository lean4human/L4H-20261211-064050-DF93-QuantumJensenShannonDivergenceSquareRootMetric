import AffineDeterminantDerivative
import CayleyDeterminant
import DeterminantStationarity

open Matrix Filter
open scoped ComplexOrder Matrix.Norms.Elementwise Topology

private theorem cayley_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B K : Matrix ι ι ℂ) (z : ℂ) :
    (1 - z • K) * A * (1 + z • K) + (1 + z • K) * B * (1 - z • K) =
      A + B + z • (A * K - K * A + (K * B - B * K)) +
        z^2 • (-(K * A * K) - K * B * K) := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_add, smul_sub, smul_neg, smul_smul, pow_two]
  abel

private theorem cayley_denom_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (z : ℂ) :
    (1 - z • K) * (1 + z • K) = 1 + z^2 • (-(K * K)) := by
  rw [mul_add, sub_mul, sub_mul]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_neg, smul_smul, pow_two]
  abel

private theorem cayley_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) (t : ℝ) :
    (1 - (t : ℂ) • K)ᴴ = 1 + (t : ℂ) • K := by
  simp [hK, sub_eq_add_neg]

private theorem cayley_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (z : ℂ) :
    Commute (1 - z • K) (1 + z • K) := by
  show (1 - z • K) * (1 + z • K) = (1 + z • K) * (1 - z • K)
  rw [cayley_denom_expansion]
  rw [add_mul, mul_sub, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_neg, smul_smul, pow_two]
  abel

theorem commute_of_det_orbit_minimum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hmin : ∀ U : Matrix ι ι ℂ, Uᴴ * U = 1 →
      (A + B).det.re ≤ (A + U * B * Uᴴ).det.re) :
    Commute A B := by
  let S := A + B
  let C := S⁻¹
  have hS : S.PosDef := hA.add hB
  have hD : 0 < S.det.re := (RCLike.pos_iff.mp hS.det_pos).1
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr (by
    intro h
    simp [h] at hD)
  have hC : C.IsHermitian := by
    unfold C
    rw [Matrix.IsHermitian, conjTranspose_nonsing_inv, hS.isHermitian.eq]
  have hstationary (K : Matrix ι ι ℂ) (hK : Kᴴ = -K) :
      (C * (K * B - B * K)).trace.re = 0 := by
    let T := A * K - K * A + (K * B - B * K)
    let W := -(K * A * K) - K * B * K
    let P (t : ℝ) : Matrix ι ι ℂ := 1 - (t : ℂ) • K
    let Q (t : ℝ) : Matrix ι ι ℂ := 1 + (t : ℂ) • K
    let n (t : ℝ) : ℝ := (S + (t : ℂ) • T + (t : ℂ)^2 • W).det.re
    let d (t : ℝ) : ℝ := (1 + (t : ℂ)^2 • (-(K * K))).det.re
    let F (t : ℝ) : ℝ := n t - S.det.re * d t
    have hcont : Continuous (fun t => (P t).det) := by unfold P; fun_prop
    have hkey : ∀ᶠ t in 𝓝 (0 : ℝ), (P t).det ≠ 0 := by
      apply hcont.continuousAt.eventually_ne
      simp [P]
    have hlocal : IsLocalMin F 0 := by
      filter_upwards [hkey] with t ht
      have hPu : IsUnit (P t).det := isUnit_iff_ne_zero.mpr ht
      have hstar : (P t)ᴴ = Q t := cayley_adjoint hK t
      have hc : Commute (P t) (P t)ᴴ := by rw [hstar]; exact cayley_commute K t
      let U := (P t)ᴴ * (P t)⁻¹
      have hU : Uᴴ * U = 1 := (cayley_of_commuting_adjoint (P t) hPu hc).1
      have hd : d t = (P t).det.re ^ 2 + (P t).det.im ^ 2 := by
        have e := congrArg (fun M : Matrix ι ι ℂ => M.det.re)
          (cayley_denom_expansion K (t : ℂ))
        change _ = d t at e
        rw [← e, ← show (P t) * Q t = _ from rfl, ← hstar, det_mul,
          det_conjTranspose, Complex.mul_re]
        simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hn : n t = d t * (A + U * B * Uᴴ).det.re := by
        have e := congrArg (fun M : Matrix ι ι ℂ => M.det.re)
          (cayley_expansion A B K (t : ℂ))
        change (P t * A * Q t + Q t * B * P t).det.re = n t at e
        rw [← e, ← hstar]
        have h := cayley_det_congruence A B (P t) hPu hc
        change (P t * A * (P t)ᴴ + (P t)ᴴ * B * P t).det =
          (P t).det * (A + U * B * Uᴴ).det * ((P t)ᴴ).det at h
        rw [h, mul_right_comm, det_conjTranspose, Complex.mul_re, hd]
        simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
        ring
      have hF0 : F 0 = 0 := by simp [F, n, d]
      have he := mul_le_mul_of_nonneg_left (hmin U hU)
        (show 0 ≤ d t by rw [hd]; positivity)
      rw [hF0]
      change 0 ≤ n t - S.det.re * d t
      rw [hn, mul_comm S.det.re]
      linarith
    have hn : HasDerivAt n (S.det * (C * T).trace).re 0 := by
      simpa only [Complex.ofReal_zero] using
        (det_quadratic_hasDerivAt_zero S T W hSunit).real_of_complex (z := 0)
    have hd : HasDerivAt d 0 0 := by
      have H := (det_quadratic_hasDerivAt_zero (1 : Matrix ι ι ℂ) 0 (-(K * K))
        (by simp)).real_of_complex (z := 0)
      simpa [d] using H
    have hf : HasDerivAt F (S.det * (C * T).trace).re 0 := by
      simpa [F] using hn.fun_sub (hd.const_mul S.det.re)
    have hzero : (S.det * (C * T).trace).re = 0 := hlocal.hasDerivAt_eq_zero hf
    have hreal : S.det.im = 0 := (RCLike.pos_iff.mp hS.det_pos).2
    rw [Complex.mul_re, hreal, zero_mul, sub_zero, mul_eq_zero] at hzero
    have hz := hzero.resolve_left hD.ne'
    have hCS : C * S = 1 := Matrix.nonsing_inv_mul S hSunit
    have hSC : S * C = 1 := Matrix.mul_nonsing_inv S hSunit
    have htrace : (C * T).trace =
        (C * (K * B - B * K)).trace + (C * (K * B - B * K)).trace := by
      have hT : T = S * K - K * S +
          (K * B - B * K) + (K * B - B * K) := by
        dsimp [T, S]
        noncomm_ring
      have hcancel : (C * (S * K - K * S)).trace = 0 := by
        rw [mul_sub, trace_sub, ← mul_assoc C S K, hCS, one_mul,
          ← mul_assoc, trace_mul_comm (C * K) S, ← mul_assoc, hSC, one_mul, sub_self]
      rw [hT, mul_add, mul_add, trace_add, trace_add, hcancel, zero_add]
    rw [htrace, Complex.add_re] at hz
    linarith
  have hb := commute_of_trace_stationary C B hC hB.isHermitian hstationary
  have hCS : C * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hSC : S * C = 1 := Matrix.mul_nonsing_inv S hSunit
  have e := congrArg (fun M : Matrix ι ι ℂ => S * M * S) hb
  change S * (B * C) * S = S * (C * B) * S at e
  have lhs : S * (B * C) * S = S * B := by
    rw [← mul_assoc S B C, mul_assoc (S * B) C S, hCS, mul_one]
  have rhs : S * (C * B) * S = B * S := by
    rw [← mul_assoc S C B, hSC, one_mul]
  rw [lhs, rhs] at e
  change A * B = B * A
  change (A + B) * B = B * (A + B) at e
  rw [add_mul, mul_add] at e
  exact add_right_cancel e
