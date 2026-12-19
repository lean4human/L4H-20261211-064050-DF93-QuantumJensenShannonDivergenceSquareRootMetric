import Mathlib

open Matrix Polynomial


theorem det_one_add_smul_hasDerivAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ => (1 + t • A).det) A.trace 0 := by
  let M := (1 : Matrix ι ι ℂ[X]) + (X : ℂ[X]) • A.map C
  let p := M.det
  have heval (t : ℂ) : p.eval t = (1 + t • A).det := by
    change (evalRingHom t) (M.det) = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change eval t ((1 : Matrix ι ι ℂ[X]) i j + X * C (A i j)) =
      (1 : Matrix ι ι ℂ) i j + t * A i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> exact mul_comm _ _
  have hder : p.derivative.eval 0 = A.trace := by
    exact Matrix.derivative_det_one_add_X_smul A
  rw [← hder]
  simpa only [heval] using p.hasDerivAt (x := (0 : ℂ))

theorem det_add_smul_hasDerivAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : IsUnit A.det) :
    HasDerivAt (fun t : ℂ => (A + t • B).det) (A.det * (A⁻¹ * B).trace) 0 := by
  have hmul (t : ℂ) :
      A * (1 + t • (A⁻¹ * B)) = A + t • B := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← mul_assoc, Matrix.mul_nonsing_inv A hA, one_mul]
  simpa only [← Matrix.det_mul, hmul] using
    (det_one_add_smul_hasDerivAt_zero (A⁻¹ * B)).const_mul A.det


theorem det_quadratic_hasDerivAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B D : Matrix ι ι ℂ) (hA : IsUnit A.det) :
    HasDerivAt (fun t : ℂ => (A + t • B + t^2 • D).det)
      (A.det * (A⁻¹ * B).trace) 0 := by
  classical
  let f (t : ℂ) := A + t • B + t ^ 2 • D
  let g (t : ℂ) := A + t • B
  have hquad (i j : ι) : HasDerivAt (fun t => f t i j) (B i j) 0 := by
    have ha := (hasDerivAt_id (0 : ℂ)).mul_const (B i j)
    have hq := ((hasDerivAt_id (0 : ℂ)).pow 2).mul_const (D i j)
    simpa [f, Matrix.smul_apply, smul_eq_mul] using (ha.const_add (A i j)).fun_add hq
  have haff (i j : ι) : HasDerivAt (fun t => g t i j) (B i j) 0 := by
    simpa [g, Matrix.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℂ)).mul_const (B i j)).const_add (A i j)
  let d (σ : Equiv.Perm ι) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let s (σ : Equiv.Perm ι) : ℂ :=
    d σ * ∑ i : ι, (∏ j ∈ (Finset.univ.erase i), A (σ j) j) * B (σ i) i
  have hprod (σ : Equiv.Perm ι) :
      HasDerivAt (fun t => d σ * ∏ i : ι, f t (σ i) i) (s σ) 0 := by
    have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι))
      (fun i _ => hquad (σ i) i)
    simpa [s, f] using h.const_mul (d σ)
  have hprod' (σ : Equiv.Perm ι) :
      HasDerivAt (fun t => d σ * ∏ i : ι, g t (σ i) i) (s σ) 0 := by
    have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι))
      (fun i _ => haff (σ i) i)
    simpa [s, g] using h.const_mul (d σ)
  have hd (M : Matrix ι ι ℂ) :
      M.det = ∑ σ : Equiv.Perm ι, d σ * ∏ i, M (σ i) i := by
    simp [d, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hf : HasDerivAt (fun t => (f t).det) (∑ σ, s σ) 0 := by
    simpa only [hd] using HasDerivAt.fun_sum (fun σ _ => hprod σ)
  have hg : HasDerivAt (fun t => (g t).det) (∑ σ, s σ) 0 := by
    simpa only [hd] using HasDerivAt.fun_sum (fun σ _ => hprod' σ)
  exact (hg.unique (det_add_smul_hasDerivAt_zero A B hA)) ▸ hf
