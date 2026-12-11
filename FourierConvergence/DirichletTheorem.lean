import FourierConvergence.DirichletKernel
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Dirichlet's Pointwise Convergence Theorem for 1D Fourier Series

This file proves the classical Dirichlet convergence theorem on `AddCircle T`:
1. `tendsto_intervalIntegral_sin_mul`: Riemann–Lebesgue lemma for `sin (w * t)` on `[a, b]`.
2. `DiniAt`: Dini's integrability condition for `(f (x - t) - f x) / sin (π * t / T)` on `[-T/2, T/2]`.
3. `dirichlet_tendsto_of_dini`: if `f ∈ L¹(haarAddCircle)` satisfies `DiniAt T f x`, then
   `fourierPartialSum T f N x → f x` as `N → ∞`.
-/

open scoped BigOperators Real
open Complex MeasureTheory AddCircle Filter

namespace FourierConvergence

section

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Riemann–Lebesgue lemma on a compact interval**:
if `g : ℝ → ℂ` is integrable on `[a, b]`, then
`∫ t in a..b, g t * (Real.sin (w * t) : ℂ) → 0` as `w → +∞`. -/
theorem tendsto_intervalIntegral_sin_mul {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun w : ℝ => ∫ t in a..b, g t * (Real.sin (w * t) : ℂ)) atTop (nhds 0) := by
  let G : ℝ → ℂ := (Set.Ioc a b).indicator g
  have hG : Integrable G volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg)
  have hrl := Real.tendsto_integral_exp_smul_cocompact G
  have hpos : Tendsto (fun w : ℝ => w / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity : 0 < 2 * Real.pi)).mono_right atTop_le_cocompact
  have hneg : Tendsto (fun w : ℝ => -w / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const (by positivity : 0 < 2 * Real.pi)).mono_right
      atBot_le_cocompact
  have h1 := hrl.comp hneg
  have h2 := hrl.comp hpos
  have hdiff : Tendsto (fun w : ℝ =>
      ((∫ v : ℝ, Real.fourierChar (-(v * (-w / (2 * Real.pi)))) • G v) -
       (∫ v : ℝ, Real.fourierChar (-(v * (w / (2 * Real.pi)))) • G v)) / (2 * I))
      atTop (nhds 0) := by
    have h0 := (h1.sub h2).div_const (2 * I)
    simpa using h0
  refine hdiff.congr (fun w => ?_)
  have hint_eq : ∀ u : ℝ,
      (∫ v : ℝ, Real.fourierChar (-(v * u)) • G v) =
        ∫ t in a..b, g t * Complex.exp (-2 * Real.pi * I * t * u) := by
    intro u
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Set.Ioc a b
    · simp only [G, Set.indicator_of_mem ht]
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm _ (g t)]
      congr 1
      congr 1
      push_cast
      ring
    · simp [G, Set.indicator_of_notMem ht]
  rw [hint_eq (-w / (2 * Real.pi)), hint_eq (w / (2 * Real.pi))]
  have h2I : (2 * I : ℂ) ≠ 0 := by norm_num
  rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_div]
  · refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have he1 : Complex.exp (-2 * Real.pi * I * t * ((-w / (2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (I * (w * t : ℝ)) := by
      congr 1; push_cast; field_simp
    have he2 : Complex.exp (-2 * Real.pi * I * t * ((w / (2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (-(I * (w * t : ℝ))) := by
      congr 1; push_cast; field_simp
    rw [← mul_sub, he1, he2, mul_div_assoc]
    congr 1
    rw [Complex.ofReal_sin, Complex.sin]
    have ha : -((w * t : ℝ) : ℂ) * I = -(I * ((w * t : ℝ) : ℂ)) := by ring
    have hb : ((w * t : ℝ) : ℂ) * I = I * ((w * t : ℝ) : ℂ) := by ring
    rw [ha, hb]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination (cexp (I * ((w * t : ℝ) : ℂ)) - cexp (-(I * ((w * t : ℝ) : ℂ)))) * hI2
  · have hb : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * I * t * ((-w / (2 * Real.pi) : ℝ) : ℂ))) := by
      fun_prop
    exact hg.mul_continuousOn hb.continuousOn
  · have hb : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * I * t * ((w / (2 * Real.pi) : ℝ) : ℂ))) := by
      fun_prop
    exact hg.mul_continuousOn hb.continuousOn

/-- **Dini's condition** at `x : AddCircle T`:
the quotient `t ↦ (f (x - t) - f x) / sin (π * t / T)` is integrable on `[-T/2, T/2]`. -/
def DiniAt (T : ℝ) (f : AddCircle T → ℂ) (x : AddCircle T) : Prop :=
  IntervalIntegrable
    (fun t : ℝ => (f (x - (t : AddCircle T)) - f x) / (Real.sin (Real.pi * t / T) : ℂ))
    volume (-T / 2) (T / 2)

private lemma sin_ne_zero_of_mem_Ioo {t : ℝ} (ht1 : -T / 2 < t) (ht2 : t < T / 2) (ht0 : t ≠ 0) :
    Real.sin (Real.pi * t / T) ≠ 0 := by
  have hTpos : 0 < T := hT.out
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · have hnt : 0 < -t := neg_pos.mpr hlt
    have hneg : Real.sin (Real.pi * (-t) / T) > 0 := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · calc Real.pi * (-t) / T < Real.pi * (T / 2) / T := by
              have : -t < T / 2 := by linarith
              gcongr
          _ = Real.pi / 2 := by field_simp [hTpos.ne']
          _ < Real.pi := by linarith [Real.pi_pos]
    rw [show Real.pi * t / T = -(Real.pi * (-t) / T) by ring, Real.sin_neg]
    linarith
  · have hpos : Real.sin (Real.pi * t / T) > 0 := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · calc Real.pi * t / T < Real.pi * (T / 2) / T := by gcongr
          _ = Real.pi / 2 := by field_simp [hTpos.ne']
          _ < Real.pi := by linarith [Real.pi_pos]
    linarith

/-- **Dirichlet's Pointwise Convergence Theorem (Dini's Criterion)**:
if `f ∈ L¹(haarAddCircle)` satisfies `DiniAt T f x`, then the symmetric Fourier partial sums
`fourierPartialSum T f N x` converge to `f x` as `N → ∞`. -/
theorem dirichlet_tendsto_of_dini {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {x : AddCircle T} (hdini : DiniAt T f x) :
    Tendsto (fun N => fourierPartialSum T f N x) atTop (nhds (f x)) := by
  have hsub : ∀ N : ℕ, fourierPartialSum T f N x - f x =
      (1 / (T : ℂ)) * ∫ t in (-T / 2)..(T / 2),
        ((f (x - (t : AddCircle T)) - f x) / (Real.sin (Real.pi * t / T) : ℂ)) *
          (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t / T) : ℂ) := by
    intro N
    rw [fourierPartialSum_eq_conv hf]
    have h1 : f x = ∫ t : AddCircle T, dirichletKernel T N t * f x ∂haarAddCircle := by
      rw [integral_mul_const, integral_dirichletKernel, one_mul]
    conv_lhs => rhs; rw [h1]
    have hdk_cont : Continuous (dirichletKernel T N) :=
      continuous_finsetSum _ fun m _ => (fourier m).continuous
    rw [← integral_sub (continuous_mul_integrable hdk_cont (integrable_comp_sub_left_haarAddCircle hf x))
      ((hdk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const (f x))]
    simp_rw [← mul_sub]
    set F : AddCircle T → ℂ := fun t => dirichletKernel T N t * (f (x - t) - f x)
    have hF_eq : ∫ t : AddCircle T, F t ∂haarAddCircle =
        (1 / (T : ℂ)) * ∫ t in (-T / 2)..(T / 2), F (t : AddCircle T) := by
      have hfc := fourierCoeff_eq_intervalIntegral (T := T) F 0 (-T / 2)
      have h0 : fourierCoeff (T := T) F 0 = ∫ t : AddCircle T, F t ∂haarAddCircle := by
        change ∫ t : AddCircle T, fourier (-0) t • F t ∂haarAddCircle = _
        simp [fourier]
      rw [h0] at hfc
      rw [hfc]
      simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul, one_div, Complex.real_smul,
        Complex.ofReal_inv]
      congr 2
      ring
    rw [hF_eq]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    have haeT : ∀ᵐ t : ℝ ∂volume, t ≠ T / 2 := by
      rw [ae_iff]
      simp
    filter_upwards [hae0, haeT] with t ht0 htT htmem
    have hle : -T / 2 ≤ T / 2 := by linarith [hT.out]
    rw [Set.uIoc_of_le hle] at htmem
    have hsin : Real.sin (Real.pi * t / T) ≠ 0 :=
      sin_ne_zero_of_mem_Ioo htmem.1 (lt_of_le_of_ne htmem.2 htT) ht0
    have hdk := dirichletKernel_eq_sin_div_sin (T := T) N hsin
    simp only [F, hdk]
    have hsinC : (Real.sin (Real.pi * t / T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    push_cast
    field_simp
  have hrl := tendsto_intervalIntegral_sin_mul (by linarith [hT.out] : -T / 2 ≤ T / 2) hdini
  have hw : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) * Real.pi / T) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    exact (h1.atTop_mul_const Real.pi_pos).atTop_div_const hT.out
  have hconv : Tendsto (fun N : ℕ =>
      (1 / (T : ℂ)) * ∫ t in (-T / 2)..(T / 2),
        ((f (x - (t : AddCircle T)) - f x) / (Real.sin (Real.pi * t / T) : ℂ)) *
          (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t / T) : ℂ)) atTop (nhds 0) := by
    have hcomp := hrl.comp hw
    have hmul := tendsto_const_nhds (x := (1 / (T : ℂ))) |>.mul hcomp
    simp only [mul_zero] at hmul
    refine hmul.congr (fun N => ?_)
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [show (2 * (N : ℝ) + 1) * Real.pi / T * t = (2 * (N : ℝ) + 1) * Real.pi * t / T by ring]
  have hsub_tendsto : Tendsto (fun N : ℕ => fourierPartialSum T f N x - f x) atTop (nhds 0) :=
    hconv.congr (fun N => (hsub N).symm)
  simpa using hsub_tendsto.add_const (f x)

end

end FourierConvergence
