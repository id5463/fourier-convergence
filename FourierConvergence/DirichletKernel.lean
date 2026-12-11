import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Dirichlet kernel on `AddCircle T`

This file defines the Dirichlet kernel `dirichletKernel T N x` and the `N`-th Fourier partial
sum `fourierPartialSum T f N x` for periodic functions on `AddCircle T = ℝ / ℤ • T`, and
establishes:
1. `integral_dirichletKernel`: `∫ t, dirichletKernel T N t ∂haarAddCircle = 1`.
2. `dirichletKernel_neg` & `dirichletKernel_conj`: evenness and real-valuedness.
3. `fourierPartialSum_eq_conv`: `fourierPartialSum T f N x = ∫ t, dirichletKernel T N t * f (x - t) ∂haarAddCircle`.
4. `dirichletKernel_eq_sin_div_sin`: the closed-form trigonometric ratio
   `sin ((2 * N + 1) * π * t / T) / sin (π * t / T)` away from `0`.
-/

open scoped BigOperators Real
open Complex MeasureTheory AddCircle

namespace FourierConvergence

section

variable {T : ℝ}

/-- The `N`-th Dirichlet kernel on `AddCircle T`: `D_N(x) = ∑ n ∈ [-N, N], exp(2πi n x / T)`. -/
noncomputable def dirichletKernel (T : ℝ) (N : ℕ) (x : AddCircle T) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourier n x

/-- The `N`-th symmetric Fourier partial sum of `f : AddCircle T → ℂ`. -/
noncomputable def fourierPartialSum (T : ℝ) [Fact (0 < T)] (f : AddCircle T → ℂ) (N : ℕ)
    (x : AddCircle T) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff f n * fourier n x

@[simp]
theorem dirichletKernel_zero (x : AddCircle T) : dirichletKernel T 0 x = 1 := by
  simp [dirichletKernel]

theorem dirichletKernel_at_zero (N : ℕ) : dirichletKernel T N 0 = (2 * N + 1 : ℂ) := by
  simp only [dirichletKernel]
  have h0 : ∀ n : ℤ, fourier (T := T) n 0 = 1 := fun n => by simp [fourier]
  simp_rw [h0, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hcard]
  push_cast
  ring

theorem dirichletKernel_neg (N : ℕ) (x : AddCircle T) :
    dirichletKernel T N (-x) = dirichletKernel T N x := by
  unfold dirichletKernel
  refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro a _ b _ h; omega
  · intro b hb; refine ⟨-b, by simp only [Finset.mem_Icc] at hb ⊢; omega, by simp⟩
  · intro n _; simp

theorem dirichletKernel_conj (N : ℕ) (x : AddCircle T) :
    starRingEnd ℂ (dirichletKernel T N x) = dirichletKernel T N x := by
  unfold dirichletKernel
  rw [map_sum]
  refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro a _ b _ h; omega
  · intro b hb; refine ⟨-b, by simp only [Finset.mem_Icc] at hb ⊢; omega, by simp⟩
  · intro n _
    exact (fourier_neg (T := T) (n := n) (x := x)).symm

theorem dirichletKernel_im_eq_zero (N : ℕ) (x : AddCircle T) :
    (dirichletKernel T N x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  exact dirichletKernel_conj N x

theorem norm_fourier_apply (n : ℤ) (x : AddCircle T) : ‖fourier (T := T) n x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem fourier_sub_arg (n : ℤ) (x u : AddCircle T) :
    fourier (T := T) n (x - u) = fourier (T := T) n x * fourier (T := T) (-n) u := by
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_sub, sub_eq_add_neg,
    toCircle_add, Circle.coe_mul, ← neg_zsmul]

variable [hT : Fact (0 < T)]

theorem continuous_mul_integrable {α : Type*} [NormedRing α] [NormedSpace ℝ α]
    {g : AddCircle T → α} {h : AddCircle T → α}
    (hg : Continuous g) (hh : Integrable h haarAddCircle) :
    Integrable (fun t => g t * h t) haarAddCircle := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.mono' (hh.norm.const_mul C)
    (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  refine ae_of_all _ fun t => ?_
  calc ‖g t * h t‖ ≤ ‖g t‖ * ‖h t‖ := norm_mul_le _ _
    _ ≤ C * ‖h t‖ := mul_le_mul_of_nonneg_right (hC t (Set.mem_univ t)) (norm_nonneg _)

theorem integral_fourier_eq (n : ℤ) :
    ∫ t : AddCircle T, fourier n t ∂haarAddCircle = if n = 0 then 1 else 0 := by
  have hfc := congrFun (fourierCoeff_fourier (T := T) n) 0
  have h0 : fourierCoeff (T := T) (fourier n) 0 =
      ∫ t : AddCircle T, fourier n t ∂haarAddCircle := by
    change ∫ t : AddCircle T, fourier (-0) t • fourier n t ∂haarAddCircle = _
    simp [fourier]
  rw [h0] at hfc
  rw [hfc]
  simp [Pi.single_apply, eq_comm]

theorem integral_dirichletKernel (N : ℕ) :
    ∫ t : AddCircle T, dirichletKernel T N t ∂haarAddCircle = 1 := by
  unfold dirichletKernel
  rw [integral_finsetSum]
  · simp_rw [integral_fourier_eq]
    rw [Finset.sum_ite_eq']
    simp
  · intro n _
    exact (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_neg_haarAddCircle (g : AddCircle T → ℂ) :
    ∫ t : AddCircle T, g (-t) ∂haarAddCircle = ∫ t : AddCircle T, g t ∂haarAddCircle := by
  have h1 := fourierCoeff_eq_intervalIntegral (T := T) (fun t => g (-t)) 0 0
  have h2 := fourierCoeff_eq_intervalIntegral (T := T) g 0 (-T)
  have hlhs1 : fourierCoeff (T := T) (fun t => g (-t)) 0 =
      ∫ t : AddCircle T, g (-t) ∂haarAddCircle := by
    change ∫ t, fourier (-0) t • g (-t) ∂haarAddCircle = _
    simp [fourier]
  have hlhs2 : fourierCoeff (T := T) g 0 = ∫ t : AddCircle T, g t ∂haarAddCircle := by
    change ∫ t, fourier (-0) t • g t ∂haarAddCircle = _
    simp [fourier]
  rw [hlhs1] at h1
  rw [hlhs2] at h2
  rw [h1, h2]
  simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul, zero_add, neg_add_cancel]
  congr 1
  have hneg := intervalIntegral.integral_comp_neg (fun t : ℝ => g (t : AddCircle T)) (a := 0) (b := T)
  simpa [AddCircle.coe_neg, neg_zero] using hneg

theorem integrable_comp_sub_left_haarAddCircle {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) :
    Integrable (fun t : AddCircle T => f (x - t)) haarAddCircle :=
  hf.comp_sub_left x

/-- **Convolution representation of Fourier partial sums**:
`S_N f (x) = ∫ t, D_N(t) * f(x - t) ∂haarAddCircle`. -/
theorem fourierPartialSum_eq_conv {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    (N : ℕ) (x : AddCircle T) :
    fourierPartialSum T f N x =
      ∫ t : AddCircle T, dirichletKernel T N t * f (x - t) ∂haarAddCircle := by
  unfold fourierPartialSum dirichletKernel
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro n _
    have hcoeff : fourierCoeff f n * fourier n x =
        ∫ u : AddCircle T, fourier n (x - u) * f u ∂haarAddCircle := by
      change (∫ u : AddCircle T, fourier (-n) u • f u ∂haarAddCircle) * fourier n x = _
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [fourier_sub_arg]
      simp only [smul_eq_mul]
      ring
    rw [hcoeff]
    have h1 : (∫ u : AddCircle T, fourier n (x - u) * f u ∂haarAddCircle) =
        ∫ t : AddCircle T, fourier n (x - (-t)) * f (-t) ∂haarAddCircle :=
      (integral_neg_haarAddCircle (fun u => fourier n (x - u) * f u)).symm
    have h2 : (∫ t : AddCircle T, fourier n (x - (-t)) * f (-t) ∂haarAddCircle) =
        ∫ t : AddCircle T, fourier n t * f (x - t) ∂haarAddCircle := by
      have hadd := integral_add_left_eq_self (μ := haarAddCircle)
        (fun t => fourier n (x + t) * f (-t)) (-x)
      simpa [sub_eq_add_neg, add_neg_cancel_left, neg_add_rev, add_comm] using hadd.symm
    exact h1.trans h2
  · intro n _
    have hfsub := integrable_comp_sub_left_haarAddCircle hf x
    have hbd : ∀ t, ‖fourier (T := T) n t * f (x - t)‖ = ‖f (x - t)‖ := by
      intro t
      rw [norm_mul, norm_fourier_apply, one_mul]
    refine Integrable.mono' hfsub.norm ?_ (ae_of_all _ fun t => (hbd t).le)
    exact (fourier n).continuous.aestronglyMeasurable.mul hfsub.aestronglyMeasurable

private theorem telescope_dirichlet (N : ℕ) (θ : ℂ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (Complex.exp (I * (2 * (n : ℂ) + 1) * θ) - Complex.exp (I * (2 * (n : ℂ) - 1) * θ)) =
      Complex.exp (I * (2 * (N : ℂ) + 1) * θ) - Complex.exp (-I * (2 * (N : ℂ) + 1) * θ) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : Finset.Icc (-(↑(k + 1) : ℤ)) ↑(k + 1) =
        insert (-(↑(k + 1) : ℤ)) (insert (↑(k + 1) : ℤ) (Finset.Icc (-(k : ℤ)) k)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm1 : (↑(k + 1) : ℤ) ∉ Finset.Icc (-(k : ℤ)) k := by
      simp only [Finset.mem_Icc]; omega
    have hm2 : (-(↑(k + 1) : ℤ)) ∉ insert (↑(k + 1) : ℤ) (Finset.Icc (-(k : ℤ)) k) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hm2, Finset.sum_insert hm1, ih]
    push_cast
    have e1 : Complex.exp (I * (2 * (-(↑k + 1 : ℂ)) + 1) * θ) =
        Complex.exp (I * (2 * (-(k : ℂ)) - 1) * θ) := by congr 1; ring
    have e2 : Complex.exp (I * (2 * (↑k + 1 : ℂ) - 1) * θ) =
        Complex.exp (I * (2 * (k : ℂ) + 1) * θ) := by congr 1; ring
    have e3 : Complex.exp (I * (2 * (-(↑k + 1 : ℂ)) - 1) * θ) =
        Complex.exp (-I * (2 * (↑k + 1 : ℂ) + 1) * θ) := by congr 1; ring
    rw [e1, e2, e3]
    ring

/-- Closed-form geometric-series identity for the Dirichlet kernel on `ℝ`:
for `sin (π * t / T) ≠ 0`, `D_N(t) = sin ((2N + 1) * π * t / T) / sin (π * t / T)`. -/
theorem dirichletKernel_eq_sin_div_sin (N : ℕ) {t : ℝ}
    (hsin : Real.sin (Real.pi * t / T) ≠ 0) :
    dirichletKernel T N (t : AddCircle T) =
      (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t / T) / Real.sin (Real.pi * t / T) : ℂ) := by
  set θ : ℂ := ((Real.pi * t / T : ℝ) : ℂ)
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  have hfourier : ∀ k : ℤ, fourier (T := T) k (t : AddCircle T) = Complex.exp (2 * I * (k : ℂ) * θ) := by
    intro k
    rw [fourier_coe_apply]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hsinC : Complex.sin θ ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hstep : (Complex.exp (I * θ) - Complex.exp (-(I * θ))) *
      dirichletKernel T N (t : AddCircle T) =
      Complex.exp (I * (2 * (N : ℂ) + 1) * θ) - Complex.exp (-(I * (2 * (N : ℂ) + 1) * θ)) := by
    unfold dirichletKernel
    simp_rw [hfourier]
    rw [Finset.mul_sum]
    have hsum : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
        (Complex.exp (I * θ) - Complex.exp (-(I * θ))) * Complex.exp (2 * I * (n : ℂ) * θ) =
        Complex.exp (I * (2 * (n : ℂ) + 1) * θ) - Complex.exp (I * (2 * (n : ℂ) - 1) * θ) := by
      intro n _
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> congr 1 <;> ring
    rw [Finset.sum_congr rfl hsum, telescope_dirichlet]
    congr 2
    ring
  have hsin_exp : Complex.sin θ = (Complex.exp (I * θ) - Complex.exp (-(I * θ))) / (2 * I) := by
    rw [Complex.sin]
    have h1 : -θ * I = -(I * θ) := by ring
    have h2 : θ * I = I * θ := by ring
    rw [h1, h2]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination (cexp (-(I * θ)) - cexp (I * θ)) * hI2
  have hsin_num : Complex.sin ((2 * (N : ℂ) + 1) * θ) =
      (Complex.exp (I * (2 * (N : ℂ) + 1) * θ) - Complex.exp (-(I * (2 * (N : ℂ) + 1) * θ))) / (2 * I) := by
    rw [Complex.sin]
    have h1 : -((2 * (N : ℂ) + 1) * θ) * I = -(I * (2 * (N : ℂ) + 1) * θ) := by ring
    have h2 : (2 * (N : ℂ) + 1) * θ * I = I * (2 * (N : ℂ) + 1) * θ := by ring
    rw [h1, h2]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination (cexp (-(I * (2 * ↑N + 1) * θ)) - cexp (I * (2 * ↑N + 1) * θ)) * hI2
  have h2I : (2 * I : ℂ) ≠ 0 := by norm_num
  have hden : Complex.exp (I * θ) - Complex.exp (-(I * θ)) ≠ 0 := by
    intro h0
    apply hsinC
    rw [hsin_exp, h0, zero_div]
  have hdiv : dirichletKernel T N (t : AddCircle T) =
      Complex.sin ((2 * (N : ℂ) + 1) * θ) / Complex.sin θ := by
    rw [hsin_num, hsin_exp, div_div_div_cancel_right₀ h2I, eq_div_iff hden, mul_comm]
    exact hstep
  rw [hdiv]
  simp only [θ, ← Complex.ofReal_sin, ← Complex.ofReal_div]
  push_cast
  congr 1
  congr 1
  ring

end

end FourierConvergence
