import Mathlib

open Real

private theorem tanh_sq_le_two_log_cosh (x : ℝ) :
    tanh x ^ 2 ≤ 2 * log (cosh x) := by
  have hc := cosh_pos x
  have hidentity : tanh x ^ 2 = 1 - (cosh x)⁻¹ ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp [hc.ne']
    nlinarith [cosh_sq_sub_sinh_sq x]
  have hlog := log_le_sub_one_of_pos (show 0 < (cosh x)⁻¹ ^ 2 by positivity)
  rw [log_pow, log_inv] at hlog
  rw [hidentity]
  linarith

private theorem tanh_nonneg_of_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos x).le

/-- Subadditivity of the even logarithmic kernel on the nonnegative real axis. -/
theorem sqrt_log_cosh_add_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √(log (cosh (u + v))) ≤ √(log (cosh u)) + √(log (cosh v)) := by
  have hlogu := log_nonneg (one_le_cosh u)
  have hlogv := log_nonneg (one_le_cosh v)
  have hsq_u := sq_sqrt hlogu
  have hsq_v := sq_sqrt hlogv
  have hsq_two := sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hb (x : ℝ) : tanh x ≤ √2 * √(log (cosh x)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsq_two, sq_sqrt (log_nonneg (one_le_cosh x))]
    exact tanh_sq_le_two_log_cosh x
  have hprod : tanh u * tanh v ≤ 2 * (√(log (cosh u)) * √(log (cosh v))) := by
    calc
      tanh u * tanh v ≤ (√2 * √(log (cosh u))) * (√2 * √(log (cosh v))) :=
        mul_le_mul (hb u) (hb v) (tanh_nonneg_of_nonneg v hv) (by positivity)
      _ = (√(2 : ℝ)) ^ 2 * (√(log (cosh u)) * √(log (cosh v))) := by ring
      _ = _ := by rw [hsq_two]
  have hfactor : cosh (u + v) = cosh u * cosh v * (1 + tanh u * tanh v) := by
    rw [cosh_add, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp [(cosh_pos u).ne', (cosh_pos v).ne']
  have hpos : 0 < 1 + tanh u * tanh v := by
    linarith [mul_nonneg (tanh_nonneg_of_nonneg u hu) (tanh_nonneg_of_nonneg v hv)]
  have hlog := log_le_sub_one_of_pos hpos
  apply sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hfactor, log_mul (mul_pos (cosh_pos u) (cosh_pos v)).ne' hpos.ne',
    log_mul (cosh_pos u).ne' (cosh_pos v).ne', add_sq, hsq_u, hsq_v]
  linarith

private theorem cosh_half_log_sub (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    cosh ((log x - log y) / 2) = ((x + y) / 2) / √(x * y) := by
  have hsx := sqrt_pos.2 hx
  have hsy := sqrt_pos.2 hy
  have hhalf : (log x - log y) / 2 = log (√x / √y) := by
    rw [log_div hsx.ne' hsy.ne', log_sqrt hx.le, log_sqrt hy.le]
    ring
  rw [hhalf, cosh_eq, exp_neg, exp_log (div_pos hsx hsy), sqrt_mul hx.le]
  field_simp [hsx.ne', hsy.ne']
  nlinarith [sq_sqrt hx.le, sq_sqrt hy.le]

/-- The scalar square-root S-divergence of two positive real numbers. -/
noncomputable def scalarSDivergence (x y : ℝ) : ℝ :=
  √(log (((x + y) / 2) / √(x * y)))

private theorem scalarSDivergence_eq_sqrt_log_cosh (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    scalarSDivergence x y = √(log (cosh |(log x - log y) / 2|)) := by
  rw [scalarSDivergence, cosh_abs, cosh_half_log_sub x y hx hy]

/-- The scalar triangle inequality of Sra, Positive definite matrices and the S-divergence,
Lemma 3.4. The proof uses elementary logarithmic inequalities for the hyperbolic cosine. -/
theorem scalarSDivergence_triangle (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    scalarSDivergence x z ≤ scalarSDivergence x y + scalarSDivergence y z := by
  rw [scalarSDivergence_eq_sqrt_log_cosh x z hx hz,
    scalarSDivergence_eq_sqrt_log_cosh x y hx hy,
    scalarSDivergence_eq_sqrt_log_cosh y z hy hz]
  let u := (log x - log y) / 2
  let v := (log y - log z) / 2
  have hadd : (log x - log z) / 2 = u + v := by dsimp [u, v]; ring
  rw [hadd]
  calc
    √(log (cosh |u + v|)) ≤ √(log (cosh (|u| + |v|))) := by
      apply sqrt_le_sqrt
      apply log_le_log (cosh_pos _)
      apply cosh_le_cosh.mpr
      rw [abs_abs, abs_of_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg v))]
      exact abs_add_le u v
    _ ≤ √(log (cosh |u|)) + √(log (cosh |v|)) :=
      sqrt_log_cosh_add_le _ _ (abs_nonneg u) (abs_nonneg v)

theorem scalarSDivergence_sq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    scalarSDivergence x y ^ 2 = log ((x + y) / 2) - (log x + log y) / 2 := by
  unfold scalarSDivergence
  rw [sq_sqrt (by
    rw [← cosh_half_log_sub x y hx hy]
    exact log_nonneg (one_le_cosh _))]
  rw [log_div (by positivity) (by positivity), log_sqrt (mul_nonneg hx.le hy.le),
    log_mul hx.ne' hy.ne']

/-- The square-root log-determinant divergence, written as a sum over a shared eigenbasis. -/
noncomputable def diagonalSDivergence {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  √(∑ i, scalarSDivergence (x i) (y i) ^ 2)

/-- The finite-dimensional diagonal triangle inequality used in Sra's Corollary 3.6. -/
theorem diagonalSDivergence_triangle {ι : Type*} [Fintype ι]
    (x y z : ι → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    diagonalSDivergence x z ≤ diagonalSDivergence x y + diagonalSDivergence y z := by
  let f := fun i => scalarSDivergence (x i) (y i)
  let g := fun i => scalarSDivergence (y i) (z i)
  have hf (i : ι) : 0 ≤ f i := sqrt_nonneg _
  have hg (i : ι) : 0 ≤ g i := sqrt_nonneg _
  have hMinkowski := Lp_add_le_of_nonneg Finset.univ (f := f) (g := g) (p := 2) (by norm_num)
    (fun i _ => hf i) (fun i _ => hg i)
  unfold diagonalSDivergence
  calc
    √(∑ i, scalarSDivergence (x i) (z i) ^ 2) ≤ √(∑ i, (f i + g i) ^ 2) := by
      apply sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (sqrt_nonneg _) (scalarSDivergence_triangle _ _ _ (hx i) (hy i) (hz i)) 2
    _ ≤ _ := by
      simpa only [sqrt_eq_rpow, rpow_two] using hMinkowski

/-- On positive diagonal matrices, the finite sum gives the square-root log-det divergence. -/
theorem diagonalSDivergence_eq_logdet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    diagonalSDivergence x y =
      √(log (((1 / 2 : ℝ) • (Matrix.diagonal x + Matrix.diagonal y)).det) -
        (log (Matrix.diagonal x).det + log (Matrix.diagonal y).det) / 2) := by
  have hmid : (1 / 2 : ℝ) • (Matrix.diagonal x + Matrix.diagonal y) =
      Matrix.diagonal (fun i => (x i + y i) / 2) := by
    rw [Matrix.diagonal_add, ← Matrix.diagonal_smul]
    congr
    funext i
    change (1 / 2 : ℝ) * (x i + y i) = (x i + y i) / 2
    ring
  unfold diagonalSDivergence
  rw [hmid]
  simp only [Matrix.det_diagonal]
  rw [log_prod (fun i _ => (div_pos (add_pos (hx i) (hy i)) (by norm_num)).ne'),
    log_prod (fun i _ => (hx i).ne'), log_prod (fun i _ => (hy i).ne')]
  congr 1
  simp_rw [scalarSDivergence_sq _ _ (hx _) (hy _), div_eq_mul_inv]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]

/-- The determinant formula for diagonal complex matrices with strictly positive real entries. -/
theorem diagonalSDivergence_eq_complexLogdet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    diagonalSDivergence x y =
      √(log (((1 / 2 : ℂ) • (Matrix.diagonal (fun i => (x i : ℂ)) +
        Matrix.diagonal (fun i => (y i : ℂ)))).det.re) -
        (log (Matrix.diagonal (fun i => (x i : ℂ))).det.re +
          log (Matrix.diagonal (fun i => (y i : ℂ))).det.re) / 2) := by
  have hdet (a : ι → ℝ) : (Matrix.diagonal (fun i => (a i : ℂ))).det.re =
      (Matrix.diagonal a).det := by
    simp only [Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hmid : (1 / 2 : ℂ) • (Matrix.diagonal (fun i => (x i : ℂ)) +
      Matrix.diagonal (fun i => (y i : ℂ))) =
      Matrix.diagonal (fun i => (((x i + y i) / 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_add, ← Matrix.diagonal_smul]
    congr
    funext i
    change (1 / 2 : ℂ) * ((x i : ℂ) + (y i : ℂ)) = (((x i + y i) / 2 : ℝ) : ℂ)
    push_cast
    ring
  rw [hmid, hdet, hdet, hdet, diagonalSDivergence_eq_logdet x y hx hy,
    Matrix.diagonal_add, ← Matrix.diagonal_smul]
  congr
  funext i
  change (1 / 2 : ℝ) * (x i + y i) = (x i + y i) / 2
  ring
