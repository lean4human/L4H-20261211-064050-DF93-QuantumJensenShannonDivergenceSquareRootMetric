import Mathlib

open Filter MeasureTheory Real Set
open scoped Topology

private noncomputable def shiftedEntropySum {ι : Type*} [Fintype ι] (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (t + x i) * log (t + x i)

private noncomputable def shiftedLogSum {ι : Type*} [Fintype ι] (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, log (t + x i)

/-- Signed entropy gap for the spectra of two positive matrices and their average. -/
noncomputable def spectralJensenShannonGap {ι : Type*} [Fintype ι]
    (x y m : ι → ℝ) (t : ℝ) : ℝ :=
  (shiftedEntropySum x t + shiftedEntropySum y t) / 2 - shiftedEntropySum m t

/-- The logarithmic determinant gap after shifting each spectrum by the same scalar. -/
noncomputable def spectralLogDetGap {ι : Type*} [Fintype ι]
    (x y m : ι → ℝ) (t : ℝ) : ℝ :=
  shiftedLogSum m t - (shiftedLogSum x t + shiftedLogSum y t) / 2

private theorem tendsto_entropy_shift_remainder (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t : ℝ => (t + a) * (log (t + a) - log t)) atTop (𝓝 a) := by
  have h := (tendsto_mul_log_one_add_div_atTop a).add
    ((tendsto_log_comp_add_sub_log a).const_mul a)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hlog : log (1 + a / t) = log (t + a) - log t := by
    rw [show 1 + a / t = (t + a) / t by field_simp, log_div (by positivity) ht.ne']
  rw [hlog]
  ring

private theorem entropy_sum_decomposition {ι : Type*} [Fintype ι] (x : ι → ℝ) (t : ℝ) :
    shiftedEntropySum x t =
      ((Fintype.card ι : ℝ) * t + ∑ i, x i) * log t +
        ∑ i, (t + x i) * (log (t + x i) - log t) := by
  unfold shiftedEntropySum
  calc
    (∑ i, (t + x i) * log (t + x i)) =
        ∑ i, ((t + x i) * log t + (t + x i) * (log (t + x i) - log t)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      simp [nsmul_eq_mul]

private theorem spectralJensenShannonGap_tendsto {ι : Type*} [Fintype ι]
    (x y m : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, 0 ≤ m i)
    (htrace : (∑ i, m i) = ((∑ i, x i) + ∑ i, y i) / 2) :
    Tendsto (spectralJensenShannonGap x y m) atTop (𝓝 0) := by
  have hsum (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
      Tendsto (fun t : ℝ => ∑ i, (t + w i) * (log (t + w i) - log t))
        atTop (𝓝 (∑ i, w i)) :=
    tendsto_finsetSum _ (fun i _ => tendsto_entropy_shift_remainder (w i) (hw i))
  have h := ((((hsum x hx).add (hsum y hy)).div_const 2).sub (hsum m hm))
  rw [← htrace, sub_self] at h
  apply h.congr'
  apply Eventually.of_forall
  intro t
  unfold spectralJensenShannonGap
  rw [entropy_sum_decomposition, entropy_sum_decomposition, entropy_sum_decomposition, htrace]
  ring

private theorem hasDerivAt_shiftedEntropySum {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (shiftedEntropySum w) (shiftedLogSum w t + Fintype.card ι) t := by
  unfold shiftedEntropySum shiftedLogSum
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hasDerivAt_mul_log (show t + w i ≠ 0 from (add_pos_of_pos_of_nonneg ht (hw i)).ne')).comp t
      ((hasDerivAt_id t).add_const (w i))))
  simpa [Function.comp_def, Finset.sum_add_distrib] using h

/-- Virosztek's integral calculation for three finite spectra. The midpoint spectrum may be
independently indexed. Its trace and nonnegative log-determinant gap give the needed premises. -/
theorem spectralJensenShannonGap_eq_integral {ι : Type*} [Fintype ι]
    (x y m : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, 0 ≤ m i)
    (htrace : (∑ i, m i) = ((∑ i, x i) + ∑ i, y i) / 2)
    (hgap : ∀ t ∈ Ioi 0, 0 ≤ spectralLogDetGap x y m t) :
    IntegrableOn (spectralLogDetGap x y m) (Ioi 0) ∧
      (∫ t in Ioi 0, spectralLogDetGap x y m t) = spectralJensenShannonGap x y m 0 := by
  let potential := fun t => -spectralJensenShannonGap x y m t
  have hcont : Continuous potential := by
    unfold potential spectralJensenShannonGap shiftedEntropySum
    fun_prop
  have hderiv (t : ℝ) (ht : t ∈ Ioi 0) :
      HasDerivAt potential (spectralLogDetGap x y m t) t := by
    have hd := ((((hasDerivAt_shiftedEntropySum x hx ht).add
      (hasDerivAt_shiftedEntropySum y hy ht)).div_const 2).sub
      (hasDerivAt_shiftedEntropySum m hm ht)).neg
    convert hd using 1
    · rfl
    · unfold spectralLogDetGap
      ring
  have hlim : Tendsto potential atTop (𝓝 0) := by
    simpa only [neg_zero] using (spectralJensenShannonGap_tendsto x y m hx hy hm htrace).neg
  have hright : ContinuousWithinAt potential (Ici 0) 0 :=
    hcont.continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hright hderiv hgap hlim
  refine ⟨hint, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hright hderiv hint hlim
  simpa [potential] using h

open Matrix
open scoped ComplexOrder

/-- The entropy expression used in the frozen Lean4Human target. -/
noncomputable def matrixEntropyFromRoots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map (fun z : ℂ => -(z.re * log z.re))).sum

theorem matrixEntropyFromRoots_eq_neg_spectralSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    matrixEntropyFromRoots A = -shiftedEntropySum hA.eigenvalues 0 := by
  unfold matrixEntropyFromRoots shiftedEntropySum
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp [Function.comp_def, Finset.sum_neg_distrib]

private theorem det_re_add_scalar_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A + (t : ℂ) • 1).det.re = ∏ i, (t + hA.eigenvalues i) := by
  let U := hA.eigenvectorUnitary
  have heq : A + (t : ℂ) • 1 =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => ((t + hA.eigenvalues i : ℝ) : ℂ))) := by
    have hdiag : diagonal (fun i => ((t + hA.eigenvalues i : ℝ) : ℂ)) =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) + (t : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      congr
      funext i
      change ((t + hA.eigenvalues i : ℝ) : ℂ) = (hA.eigenvalues i : ℂ) + (t : ℂ) * 1
      push_cast
      ring
    rw [hdiag, map_add, map_smul, map_one]
    rw [← hA.spectral_theorem]
  have hunit : (U : Matrix ι ι ℂ).det * ((star U : _) : Matrix ι ι ℂ).det = 1 := by
    rw [← det_mul]
    exact congrArg det (Unitary.mul_star_self_of_mem U.property) |>.trans det_one
  rw [heq, Unitary.conjStarAlgAut_apply, det_mul, det_mul]
  change ((U : Matrix ι ι ℂ).det *
      (diagonal fun i => ((t + hA.eigenvalues i : ℝ) : ℂ)).det *
      ((star U : _) : Matrix ι ι ℂ).det).re = _
  rw [show (U : Matrix ι ι ℂ).det *
      (diagonal fun i => ((t + hA.eigenvalues i : ℝ) : ℂ)).det *
      ((star U : _) : Matrix ι ι ℂ).det =
      (diagonal fun i => ((t + hA.eigenvalues i : ℝ) : ℂ)).det by
    rw [mul_comm (U : Matrix ι ι ℂ).det, mul_assoc, hunit, mul_one]]
  simp only [det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

theorem log_det_re_add_scalar_eq_shiftedLogSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    log (A + (t : ℂ) • 1).det.re = shiftedLogSum hA.1.eigenvalues t := by
  rw [det_re_add_scalar_eq_prod hA.1, shiftedLogSum]
  exact log_prod (fun i _ => (add_pos_of_pos_of_nonneg ht (hA.eigenvalues_nonneg i)).ne')

/-- Log-determinant gap for two complex matrices and their average after the same shift. -/
noncomputable def matrixShiftedLogDetGap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  log (((1 / 2 : ℂ) • (A + B)) + (t : ℂ) • 1).det.re -
    (log (A + (t : ℂ) • 1).det.re + log (B + (t : ℂ) • 1).det.re) / 2

/-- Matrix form of Virosztek's integral formula. The log-determinant gap's pointwise
nonnegativity is the independent matrix inequality needed for this calculus argument. -/
theorem matrixJensenShannonGap_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hgap : ∀ t ∈ Ioi 0, 0 ≤ matrixShiftedLogDetGap A B t) :
    IntegrableOn (matrixShiftedLogDetGap A B) (Ioi 0) ∧
      (∫ t in Ioi 0, matrixShiftedLogDetGap A B t) =
        matrixEntropyFromRoots ((1 / 2 : ℂ) • (A + B)) -
          (matrixEntropyFromRoots A + matrixEntropyFromRoots B) / 2 := by
  let M := (1 / 2 : ℂ) • (A + B)
  have hM : M.PosSemidef := by
    have h := (hA.add hB).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    convert h using 1
    ext i j
    simp [M, RCLike.real_smul_eq_coe_smul (K := ℂ), mul_add]
  let a := hA.1.eigenvalues
  let b := hB.1.eigenvalues
  let m := hM.1.eigenvalues
  have htrace : (∑ i, m i) = ((∑ i, a i) + ∑ i, b i) / 2 := by
    have htrace_re (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
        X.trace.re = ∑ i, hX.eigenvalues i := by
      rw [hX.trace_eq_sum_eigenvalues]
      simp
    change (∑ i, hM.1.eigenvalues i) =
      ((∑ i, hA.1.eigenvalues i) + ∑ i, hB.1.eigenvalues i) / 2
    rw [← htrace_re M hM.1, ← htrace_re A hA.1, ← htrace_re B hB.1]
    simp [M, trace_smul, trace_add, Complex.mul_re, div_eq_mul_inv]
    ring
  have hkernel (t : ℝ) (ht : t ∈ Ioi 0) :
      spectralLogDetGap a b m t = matrixShiftedLogDetGap A B t := by
    unfold spectralLogDetGap matrixShiftedLogDetGap
    rw [log_det_re_add_scalar_eq_shiftedLogSum hM ht,
      log_det_re_add_scalar_eq_shiftedLogSum hA ht,
      log_det_re_add_scalar_eq_shiftedLogSum hB ht]
  have h := spectralJensenShannonGap_eq_integral a b m hA.eigenvalues_nonneg
    hB.eigenvalues_nonneg hM.eigenvalues_nonneg htrace (fun t ht => by
      rw [hkernel t ht]
      exact hgap t ht)
  refine ⟨h.1.congr_fun hkernel measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hkernel t ht).symm),
    matrixEntropyFromRoots_eq_neg_spectralSum hM.1,
    matrixEntropyFromRoots_eq_neg_spectralSum hA.1,
    matrixEntropyFromRoots_eq_neg_spectralSum hB.1, h.2]
  unfold spectralJensenShannonGap
  dsimp [a, b, m]
  ring
