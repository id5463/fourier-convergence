import FourierConvergence.DirichletKernel

/-!
# The Fejér kernel on `AddCircle T`

This file defines the Fejér kernel `fejerKernel T N x` as the Cesàro mean of the first `N`
Dirichlet kernels, and proves its three fundamental "good kernel" (approximate identity)
properties:
1. **Non-negativity** (`fejerKernel_nonneg`): `0 ≤ fejerKernel T N x` for all `x : AddCircle T`,
   via the exact square-modulus identity `∑ k < N, D_k(x) = ‖∑ k < N, fourier k x‖^2`.
2. **Unit integral** (`integral_fejerKernel`): for `N ≥ 1`, `∫ t, fejerKernel T N t ∂haarAddCircle = 1`.
3. **Tail bound** (`fejerKernel_le_inv_sin_sq`): away from `0` (`sin (π * t / T) ≠ 0`),
   `fejerKernel T N (t : AddCircle T) ≤ 1 / (N * sin (π * t / T) ^ 2)`.
-/

open scoped BigOperators Real
open Complex MeasureTheory AddCircle

namespace FourierConvergence

section

variable {T : ℝ}

/-- The `N`-th Fejér kernel on `AddCircle T` (`N ≥ 1`):
`F_N(x) = (1 / N) * ∑ k ∈ range N, Re(D_k(x))`. -/
noncomputable def fejerKernel (T : ℝ) (N : ℕ) (x : AddCircle T) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, (dirichletKernel T k x).re

/-- The `N`-th Fejér (Cesàro) mean of the Fourier series of `f`. -/
noncomputable def fejerSum (T : ℝ) [Fact (0 < T)] (f : AddCircle T → ℂ) (N : ℕ) (x : AddCircle T) : ℂ :=
  (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, fourierPartialSum T f k x

theorem fejerKernel_coe (N : ℕ) (x : AddCircle T) :
    (fejerKernel T N x : ℂ) = (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, dirichletKernel T k x := by
  unfold fejerKernel
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Complex.ext rfl (by simp [dirichletKernel_im_eq_zero k x])

/-- **Square-modulus identity for the Fejér kernel**:
`∑ k < N, D_k(x) = ‖∑ k < N, fourier k x‖^2` (as complex numbers). -/
theorem sum_dirichletKernel_eq_norm_sq (N : ℕ) (x : AddCircle T) :
    ∑ k ∈ Finset.range N, dirichletKernel T k x =
      ((‖∑ k ∈ Finset.range N, fourier (T := T) k x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  have hrhs : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      fourier (T := T) j x * starRingEnd ℂ (fourier (T := T) k x) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, fourier (T := T) ((j : ℤ) - k) x := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
  rw [hrhs]
  clear hrhs
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    have hdiag : dirichletKernel T n x =
        ∑ j ∈ Finset.range n, fourier (T := T) ((n : ℤ) - j) x +
          (∑ k ∈ Finset.range n, fourier (T := T) ((k : ℤ) - n) x +
            fourier (T := T) ((n : ℤ) - n) x) := by
      unfold dirichletKernel
      have hsplit : Finset.Icc (-(n : ℤ)) n =
          insert 0 ((Finset.Icc (1 : ℤ) n) ∪ (Finset.Icc (-(n : ℤ)) (-1))) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert, Finset.sum_union]
      · have hpos : ∑ m ∈ Finset.Icc (1 : ℤ) n, fourier (T := T) m x =
            ∑ j ∈ Finset.range n, fourier (T := T) ((n : ℤ) - j) x := by
          refine Finset.sum_bij (fun m _ => ((n : ℤ) - m).toNat) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
          · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            refine ⟨(n : ℤ) - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro m hm
            simp only [Finset.mem_Icc] at hm
            have heq : (n : ℤ) - ↑((n : ℤ) - m).toNat = m := by omega
            rw [heq]
        have hneg : ∑ m ∈ Finset.Icc (-(n : ℤ)) (-1), fourier (T := T) m x =
            ∑ k ∈ Finset.range n, fourier (T := T) ((k : ℤ) - n) x := by
          refine Finset.sum_bij (fun m _ => (m + (n : ℤ)).toNat) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
          · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨(k : ℤ) - n, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro m hm
            simp only [Finset.mem_Icc] at hm
            have heq : ↑(m + (n : ℤ)).toNat - (n : ℤ) = m := by omega
            rw [heq]
        rw [hpos, hneg, sub_self]
        ring
      · simp [Finset.disjoint_left]; intro m hm1 hm2; omega
      · simp [Finset.mem_union, Finset.mem_Icc]
    rw [hdiag]
    ring

/-- **Non-negativity of the Fejér kernel**: `0 ≤ fejerKernel T N x` for all `x`. -/
theorem fejerKernel_nonneg (N : ℕ) (x : AddCircle T) : 0 ≤ fejerKernel T N x := by
  unfold fejerKernel
  have hsum : ∑ k ∈ Finset.range N, (dirichletKernel T k x).re =
      ‖∑ k ∈ Finset.range N, fourier (T := T) k x‖ ^ 2 := by
    have h := congrArg Complex.re (sum_dirichletKernel_eq_norm_sq N x)
    simpa only [Complex.re_sum, Complex.ofReal_re] using h
  rw [hsum]
  positivity

variable [hT : Fact (0 < T)]

/-- **Unit integral of the Fejér kernel**: for `N ≥ 1`, `∫ t, fejerKernel T N t ∂haarAddCircle = 1`. -/
theorem integral_fejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ t : AddCircle T, fejerKernel T N t ∂haarAddCircle = 1 := by
  unfold fejerKernel
  rw [integral_const_mul, integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range N,
        ∫ t : AddCircle T, (dirichletKernel T k t).re ∂haarAddCircle = 1 := by
      intro k _
      have hint : Integrable (dirichletKernel T k) haarAddCircle :=
        (continuous_finset_sum _ fun m _ => (fourier m).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hre := integral_re hint
      have h := congrArg Complex.re (integral_dirichletKernel (T := T) k)
      simpa [RCLike.re_eq_complex_re] using hre.trans h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  · intro k _
    exact (Complex.continuous_re.comp
      (continuous_finset_sum _ fun m _ => (fourier m).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **Pointwise upper bound on the Fejér kernel away from 0**:
for `sin (π * t / T) ≠ 0` and `N ≥ 1`,
`fejerKernel T N (t : AddCircle T) ≤ 1 / (N * sin (π * t / T) ^ 2)`. -/
theorem fejerKernel_le_inv_sin_sq {N : ℕ} (hN : 0 < N) {t : ℝ}
    (hsin : Real.sin (Real.pi * t / T) ≠ 0) :
    fejerKernel T N (t : AddCircle T) ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * t / T) ^ 2) := by
  unfold fejerKernel
  have hsum : ∑ k ∈ Finset.range N, (dirichletKernel T k (t : AddCircle T)).re =
      ‖∑ k ∈ Finset.range N, fourier (T := T) k (t : AddCircle T)‖ ^ 2 := by
    have h := congrArg Complex.re (sum_dirichletKernel_eq_norm_sq N (t : AddCircle T))
    simpa only [Complex.re_sum, Complex.ofReal_re] using h
  rw [hsum]
  set θ : ℂ := ((Real.pi * t / T : ℝ) : ℂ)
  have hfourier : ∀ k : ℕ, fourier (T := T) k (t : AddCircle T) = Complex.exp (2 * I * (k : ℂ) * θ) := by
    intro k
    rw [fourier_coe_apply]
    congr 1
    simp only [θ]
    push_cast
    ring
  simp_rw [hfourier]
  have hsinC : Complex.sin θ ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hmul_exp : Complex.exp (I * θ) * (Complex.exp (I * θ) - Complex.exp (-I * θ)) =
      Complex.exp (2 * I * θ) - 1 := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : I * θ + I * θ = 2 * I * θ := by ring
    have hb : I * θ + -I * θ = 0 := by ring
    rw [ha, hb, Complex.exp_zero]
  have hexp_ne : Complex.exp (2 * I * θ) - 1 ≠ 0 := by
    intro h0
    have hsub : Complex.exp (I * θ) * (Complex.exp (I * θ) - Complex.exp (-I * θ)) = 0 :=
      hmul_exp.trans h0
    have hsin0 : Complex.exp (I * θ) - Complex.exp (-I * θ) = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (Complex.exp_ne_zero _)
    apply hsinC
    rw [Complex.sin]
    have h1 : Complex.exp (-θ * I) = Complex.exp (-I * θ) := by congr 1; ring
    have h2 : Complex.exp (θ * I) = Complex.exp (I * θ) := by congr 1; ring
    rw [h1, h2]
    have hneg0 : Complex.exp (-I * θ) - Complex.exp (I * θ) = 0 := by linear_combination -hsin0
    rw [hneg0, zero_mul, zero_div]
  have hgeom : ∀ M : ℕ, (Complex.exp (2 * I * θ) - 1) * ∑ k ∈ Finset.range M, Complex.exp (2 * I * (k : ℂ) * θ) =
      Complex.exp (2 * I * (M : ℂ) * θ) - 1 := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, ← Complex.exp_add, one_mul]
      push_cast
      have : 2 * I * θ + 2 * I * (k : ℂ) * θ = 2 * I * ((k : ℂ) + 1) * θ := by ring
      rw [this]
      ring
  have hnorm_num : ‖Complex.exp (2 * I * (N : ℂ) * θ) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (2 * I * (N : ℂ) * θ) - 1‖
        ≤ ‖Complex.exp (2 * I * (N : ℂ) * θ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
        have hre : (2 * I * (N : ℂ) * θ).re = 0 := by
          simp [θ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [Complex.norm_exp, hre, Real.exp_zero, norm_one]
      _ = 2 := by norm_num
  have hnorm_den : ‖Complex.exp (2 * I * θ) - 1‖ = 2 * |Real.sin (Real.pi * t / T)| := by
    have hfac : Complex.exp (2 * I * θ) - 1 =
        2 * I * Complex.exp (I * θ) * Complex.sin θ := by
      rw [Complex.sin]
      have h1 : Complex.exp (-θ * I) = Complex.exp (-I * θ) := by congr 1; ring
      have h2 : Complex.exp (θ * I) = Complex.exp (I * θ) := by congr 1; ring
      rw [h1, h2, ← hmul_exp]
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      linear_combination (cexp (I * θ) * (cexp (I * θ) - cexp (-I * θ))) * hI2
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have hre : (I * θ).re = 0 := by simp [θ, Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one]
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have hS : ‖∑ k ∈ Finset.range N, Complex.exp (2 * I * (k : ℂ) * θ)‖ ≤
      1 / |Real.sin (Real.pi * t / T)| := by
    have hdiv : ∑ k ∈ Finset.range N, Complex.exp (2 * I * (k : ℂ) * θ) =
        (Complex.exp (2 * I * (N : ℂ) * θ) - 1) / (Complex.exp (2 * I * θ) - 1) :=
      eq_div_of_mul_eq hexp_ne (by simpa [mul_comm] using hgeom N)
    rw [hdiv, norm_div, hnorm_den]
    have hpos : 0 < 2 * |Real.sin (Real.pi * t / T)| := by positivity
    calc ‖Complex.exp (2 * I * (N : ℂ) * θ) - 1‖ / (2 * |Real.sin (Real.pi * t / T)|)
        ≤ 2 / (2 * |Real.sin (Real.pi * t / T)|) := by gcongr
      _ = 1 / |Real.sin (Real.pi * t / T)| := by ring
  have hsq : ‖∑ k ∈ Finset.range N, Complex.exp (2 * I * (k : ℂ) * θ)‖ ^ 2 ≤
      1 / Real.sin (Real.pi * t / T) ^ 2 := by
    have h2 : ‖∑ k ∈ Finset.range N, Complex.exp (2 * I * (k : ℂ) * θ)‖ ^ 2 ≤
        (1 / |Real.sin (Real.pi * t / T)|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hS 2
    simpa [div_pow, sq_abs] using h2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (1 / (N : ℝ)) * ‖∑ k ∈ Finset.range N, Complex.exp (2 * I * (k : ℂ) * θ)‖ ^ 2
      ≤ (1 / (N : ℝ)) * (1 / Real.sin (Real.pi * t / T) ^ 2) := by gcongr
    _ = 1 / ((N : ℝ) * Real.sin (Real.pi * t / T) ^ 2) := by ring

end

end FourierConvergence
