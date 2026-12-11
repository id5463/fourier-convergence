import FourierConvergence.FejerKernel

/-!
# Fejér's Convergence Theorems for 1D Fourier Series

This file proves the classical Fejér theorems on `AddCircle T`:
1. `fejerSum_eq_conv`: `fejerSum T f N x = ∫ t, (fejerKernel T N t : ℂ) * f (x - t) ∂haarAddCircle`.
2. `fejer_tendsto_of_continuousAt`: if `f ∈ L¹(haarAddCircle)` is continuous at `x`, then
   `fejerSum T f N x → f x` as `N → ∞`.
3. `fejer_tendstoUniformly`: if `f : C(AddCircle T, ℂ)`, then `fejerSum T f N` converges
   uniformly to `f` on `AddCircle T` as `N → ∞`.
-/

open scoped BigOperators Real
open Complex MeasureTheory AddCircle Filter

namespace FourierConvergence

section

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
private lemma continuous_fejerKernel_coe (N : ℕ) :
    Continuous (fun t : AddCircle T => (fejerKernel T N t : ℂ)) := by
  rw [show (fun t : AddCircle T => (fejerKernel T N t : ℂ)) =
      fun t => (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, dirichletKernel T k t by
    ext t; exact fejerKernel_coe N t]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun m _ => (fourier m).continuous)

omit hT in
private lemma continuous_fejerKernel (N : ℕ) :
    Continuous (fun t : AddCircle T => fejerKernel T N t) := by
  have h : (fun t : AddCircle T => fejerKernel T N t) =
      fun t => ((fejerKernel T N t : ℂ)).re := by ext t; simp
  rw [h]
  exact Complex.continuous_re.comp (continuous_fejerKernel_coe N)

theorem fejerSum_eq_conv {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    (N : ℕ) (x : AddCircle T) :
    fejerSum T f N x = ∫ t : AddCircle T, (fejerKernel T N t : ℂ) * f (x - t) ∂haarAddCircle := by
  unfold fejerSum
  simp_rw [fourierPartialSum_eq_conv hf]
  rw [← integral_finsetSum]
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [fejerKernel_coe, mul_assoc, Finset.sum_mul]
  · intro k _
    have hbd : ∀ t, ‖dirichletKernel T k t * f (x - t)‖ ≤
        (2 * (k : ℝ) + 1) * ‖f (x - t)‖ := by
      intro t
      rw [norm_mul]
      gcongr
      unfold dirichletKernel
      calc ‖∑ n ∈ Finset.Icc (-(k : ℤ)) k, fourier (T := T) n t‖
          ≤ ∑ n ∈ Finset.Icc (-(k : ℤ)) k, ‖fourier (T := T) n t‖ := norm_sum_le _ _
        _ = 2 * (k : ℝ) + 1 := by
          simp only [norm_fourier_apply, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
          rw [hcard]
          push_cast
          ring
    refine Integrable.mono' ((integrable_comp_sub_left_haarAddCircle hf x).norm.const_mul (2 * (k : ℝ) + 1)) ?_
      (ae_of_all _ hbd)
    exact (continuous_finsetSum _ fun m _ => (fourier m).continuous).aestronglyMeasurable.mul
      (integrable_comp_sub_left_haarAddCircle hf x).aestronglyMeasurable

theorem fejerSum_sub_eq {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {N : ℕ} (hN : 0 < N) (x : AddCircle T) :
    fejerSum T f N x - f x =
      ∫ t : AddCircle T, (fejerKernel T N t : ℂ) * (f (x - t) - f x) ∂haarAddCircle := by
  rw [fejerSum_eq_conv hf]
  have hint : f x = ∫ t : AddCircle T, (fejerKernel T N t : ℂ) * f x ∂haarAddCircle := by
    rw [integral_mul_const]
    have h1 : ∫ t : AddCircle T, (fejerKernel T N t : ℂ) ∂haarAddCircle = 1 := by
      have h := congrArg (Complex.ofReal) (integral_fejerKernel (T := T) hN)
      simpa [integral_complex_ofReal] using h
    rw [h1, one_mul]
  conv_lhs => rhs; rw [hint]
  rw [← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun t => by ring)
  · exact continuous_mul_integrable (continuous_fejerKernel_coe N) (integrable_comp_sub_left_haarAddCircle hf x)
  · exact ((continuous_fejerKernel_coe N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const (f x)

/-- Upper bound on `fejerKernel T N t` outside `Metric.ball 0 δ` for `0 < δ < T / 2`. -/
private lemma fejerKernel_le_of_not_mem_ball {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < T / 2) {t : AddCircle T}
    (ht : t ∉ Metric.ball (0 : AddCircle T) δ) :
    fejerKernel T N t ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * δ / T) ^ 2) := by
  have hTpos : 0 < T := hT.out
  rw [Metric.mem_ball, dist_zero_right] at ht
  push_neg at ht
  obtain ⟨b, hb, hbeq⟩ := AddCircle.eq_coe_Ioc (p := T) (t + ↑(T / 2))
  set s : ℝ := b - T / 2
  have hs_eq : (s : AddCircle T) = t := by
    have : (s : AddCircle T) = ↑b - ↑(T / 2) := by simp [s]
    rw [this, hbeq, add_sub_cancel_right]
  have hs_mem : s ∈ Set.Ioc (-T / 2) (T / 2) := by
    have hs_def : s = b - T / 2 := rfl
    simp only [Set.mem_Ioc] at hb ⊢
    constructor <;> linarith [hb.1, hb.2, hs_def]
  have hnorm_le : ‖t‖ ≤ |s| := by
    rw [← hs_eq]
    have hq : ‖(s : AddCircle T)‖ ≤ ‖s‖ := QuotientAddGroup.norm_mk_le_norm
    simpa [Real.norm_eq_abs] using hq
  have hs_abs_ge : δ ≤ |s| := le_trans ht hnorm_le
  have hs_abs_le : |s| ≤ T / 2 := abs_le.mpr ⟨by linarith [hs_mem.1], hs_mem.2⟩
  have hsin_pos : 0 < Real.sin (Real.pi * δ / T) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · calc Real.pi * δ / T < Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hTpos.ne']
        _ < Real.pi := by linarith [Real.pi_pos]
  have hsin_mono : Real.sin (Real.pi * δ / T) ≤ Real.sin (Real.pi * |s| / T) := by
    apply Real.strictMonoOn_sin.monotoneOn
    · refine ⟨by linarith [Real.pi_pos, show 0 < Real.pi * δ / T by positivity], ?_⟩
      calc Real.pi * δ / T ≤ Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hTpos.ne']
    · refine ⟨by linarith [Real.pi_pos, show 0 ≤ Real.pi * |s| / T by positivity], ?_⟩
      calc Real.pi * |s| / T ≤ Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hTpos.ne']
    · gcongr
  have hsin_abs : |Real.sin (Real.pi * s / T)| = Real.sin (Real.pi * |s| / T) := by
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · calc Real.pi * s / T ≤ Real.pi * (T / 2) / T := by gcongr; exact hs_mem.2
          _ = Real.pi / 2 := by field_simp [hTpos.ne']
          _ ≤ Real.pi := by linarith [Real.pi_pos]
    · have hns0 : 0 ≤ -s := neg_nonneg.mpr hs0
      have hns_le : -s ≤ T / 2 := by linarith [hs_mem.1]
      rw [abs_of_nonpos hs0, show Real.pi * (-s) / T = -(Real.pi * s / T) by ring,
        Real.sin_neg, abs_of_nonpos]
      have hns : 0 ≤ Real.sin (Real.pi * (-s) / T) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · positivity
        · calc Real.pi * (-s) / T ≤ Real.pi * (T / 2) / T := by gcongr
            _ = Real.pi / 2 := by field_simp [hTpos.ne']
            _ ≤ Real.pi := by linarith [Real.pi_pos]
      rw [show Real.pi * (-s) / T = -(Real.pi * s / T) by ring, Real.sin_neg] at hns
      linarith
  have hsin_sq : Real.sin (Real.pi * δ / T) ^ 2 ≤ Real.sin (Real.pi * s / T) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * s / T)), hsin_abs]
    exact pow_le_pow_left₀ hsin_pos.le hsin_mono 2
  have hsin_ne : Real.sin (Real.pi * s / T) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsin_sq
    linarith [sq_pos_of_pos hsin_pos]
  rw [← hs_eq]
  calc fejerKernel T N (s : AddCircle T)
      ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * s / T) ^ 2) := fejerKernel_le_inv_sin_sq hN hsin_ne
    _ ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * δ / T) ^ 2) := by
        gcongr

private lemma fejer_bound_of_uniform {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {N : ℕ} (hN : 0 < N) {x : AddCircle T} {δ ε M : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < T / 2)
    (hball : ∀ t ∈ Metric.ball (0 : AddCircle T) δ, ‖f (x - t) - f x‖ ≤ ε / 2)
    (hM : ∫ t : AddCircle T, ‖f (x - t) - f x‖ ∂haarAddCircle ≤ M)
    (hN_gt : M / (Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2)) < N)
    (hε : 0 < ε) :
    ‖fejerSum T f N x - f x‖ < ε := by
  have hTpos : 0 < T := hT.out
  rw [fejerSum_sub_eq hf hN]
  set B : Set (AddCircle T) := Metric.ball (0 : AddCircle T) δ
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have h_diff_norm : Integrable (fun t : AddCircle T => ‖f (x - t) - f x‖) haarAddCircle :=
    ((integrable_comp_sub_left_haarAddCircle hf x).sub (integrable_const (f x))).norm
  have h_int_norm : Integrable (fun t : AddCircle T => fejerKernel T N t * ‖f (x - t) - f x‖)
      haarAddCircle :=
    continuous_mul_integrable (continuous_fejerKernel N) h_diff_norm
  have h_le : ‖∫ t : AddCircle T, (fejerKernel T N t : ℂ) * (f (x - t) - f x) ∂haarAddCircle‖ ≤
      ∫ t : AddCircle T, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle := by
    calc ‖∫ t : AddCircle T, (fejerKernel T N t : ℂ) * (f (x - t) - f x) ∂haarAddCircle‖
        ≤ ∫ t : AddCircle T, ‖(fejerKernel T N t : ℂ) * (f (x - t) - f x)‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
      _ = ∫ t : AddCircle T, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg N t)]
  have h_split : ∫ t : AddCircle T, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle =
      (∫ t in B, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle) +
      (∫ t in Bᶜ, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle) :=
    (integral_add_compl hB_meas h_int_norm).symm
  have h_part1 : ∫ t in B, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle ≤ ε / 2 := by
    calc ∫ t in B, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle
        ≤ ∫ t in B, fejerKernel T N t * (ε / 2) ∂haarAddCircle := by
          refine setIntegral_mono_on ?_ ?_ hB_meas fun t ht => ?_
          · exact h_int_norm.integrableOn
          · exact ((continuous_fejerKernel N).mul_const (ε / 2)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _) |>.integrableOn
          · exact mul_le_mul_of_nonneg_left (hball t ht) (fejerKernel_nonneg N t)
      _ ≤ ∫ t : AddCircle T, fejerKernel T N t * (ε / 2) ∂haarAddCircle := by
          refine setIntegral_le_integral ?_ (ae_of_all _ fun t => ?_)
          · exact ((continuous_fejerKernel N).mul_const (ε / 2)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact mul_nonneg (fejerKernel_nonneg N t) (by linarith)
      _ = (∫ t : AddCircle T, fejerKernel T N t ∂haarAddCircle) * (ε / 2) :=
          integral_mul_const _ _
      _ = ε / 2 := by rw [integral_fejerKernel hN, one_mul]
  set C : ℝ := 1 / ((N : ℝ) * Real.sin (Real.pi * δ / T) ^ 2)
  have hC_nonneg : 0 ≤ C := by positivity
  have h_part2 : ∫ t in Bᶜ, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle ≤ C * M := by
    calc ∫ t in Bᶜ, fejerKernel T N t * ‖f (x - t) - f x‖ ∂haarAddCircle
        ≤ ∫ t in Bᶜ, C * ‖f (x - t) - f x‖ ∂haarAddCircle := by
          refine setIntegral_mono_on h_int_norm.integrableOn ?_ hB_meas.compl fun t ht => ?_
          · exact (h_diff_norm.const_mul C).integrableOn
          · exact mul_le_mul_of_nonneg_right
              (fejerKernel_le_of_not_mem_ball hN hδ_pos hδ_lt ht) (norm_nonneg _)
      _ ≤ ∫ t : AddCircle T, C * ‖f (x - t) - f x‖ ∂haarAddCircle := by
          refine setIntegral_le_integral (h_diff_norm.const_mul C)
            (ae_of_all _ fun t => mul_nonneg hC_nonneg (norm_nonneg _))
      _ = C * ∫ t : AddCircle T, ‖f (x - t) - f x‖ ∂haarAddCircle :=
          integral_const_mul _ _
      _ ≤ C * M := mul_le_mul_of_nonneg_left hM hC_nonneg
  have hsin_pos : 0 < Real.sin (Real.pi * δ / T) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · calc Real.pi * δ / T < Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hTpos.ne']
        _ < Real.pi := by linarith [Real.pi_pos]
  have hCM : C * M < ε / 2 := by
    have hden : 0 < Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2) := by positivity
    have hmul := (div_lt_iff₀ hden).mp hN_gt
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [show C * M = M / ((N : ℝ) * Real.sin (Real.pi * δ / T) ^ 2) by ring]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- **Fejér's Pointwise Convergence Theorem**:
if `f ∈ L¹(haarAddCircle)` is continuous at `x`, then `fejerSum T f N x → f x` as `N → ∞`. -/
theorem fejer_tendsto_of_continuousAt {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {x : AddCircle T} (hx : ContinuousAt f x) :
    Tendsto (fun N => fejerSum T f N x) atTop (nhds (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ', hδ', hcont⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  set δ : ℝ := min (δ' / 2) (T / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ') (by linarith [hT.out])
  have hδ_lt : δ < T / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hT.out])
  set M : ℝ := ∫ t : AddCircle T, ‖f (x - t) - f x‖ ∂haarAddCircle
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M / (Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2)))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN)
  have hN_gt : M / (Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2)) < N := by
    calc M / (Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2))
        < N₀ := hN₀
      _ ≤ max N₀ 1 := by exact_mod_cast le_max_left N₀ 1
      _ ≤ N := by exact_mod_cast hN
  rw [Complex.dist_eq]
  refine fejer_bound_of_uniform hf hN_pos hδ_pos hδ_lt ?_ (le_refl M) hN_gt hε
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hdist : dist (x - t) x < δ' := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (by linarith))
  have hfx := hcont hdist
  rw [dist_eq_norm] at hfx
  exact hfx.le

/-- **Fejér's Uniform Convergence Theorem**:
for any continuous function `f : C(AddCircle T, ℂ)`, `fejerSum T f N` converges uniformly
to `f` on `AddCircle T` as `N → ∞`. -/
theorem fejer_tendstoUniformly (f : C(AddCircle T, ℂ)) :
    TendstoUniformly (fun N => fejerSum T f N) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ', hδ', hcont⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  set δ : ℝ := min (δ' / 2) (T / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ') (by linarith [hT.out])
  have hδ_lt : δ < T / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hT.out])
  set M : ℝ := 2 * ‖f‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M / (Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2)))
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun N hN x => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN)
  have hN_gt : M / (Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2)) < N := by
    calc M / (Real.sin (Real.pi * δ / T) ^ 2 * (ε / 2))
        < N₀ := hN₀
      _ ≤ max N₀ 1 := by exact_mod_cast le_max_left N₀ 1
      _ ≤ N := by exact_mod_cast hN
  have hf_int : Integrable (f : AddCircle T → ℂ) haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM_le : ∫ t : AddCircle T, ‖f (x - t) - f x‖ ∂haarAddCircle ≤ M := by
    calc ∫ t : AddCircle T, ‖f (x - t) - f x‖ ∂haarAddCircle
        ≤ ∫ _ : AddCircle T, M ∂haarAddCircle := by
          refine integral_mono ?_ (integrable_const M) fun t => ?_
          · exact (integrable_comp_sub_left_haarAddCircle hf_int x).sub (integrable_const (f x)) |>.norm
          · calc ‖f (x - t) - f x‖
                ≤ ‖f (x - t)‖ + ‖f x‖ := norm_sub_le _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = M := by ring
      _ = M := by simp
  rw [dist_comm, Complex.dist_eq]
  refine fejer_bound_of_uniform hf_int hN_pos hδ_pos hδ_lt ?_ hM_le hN_gt hε
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hdist : dist (x - t) x < δ' := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (by linarith))
  have hfx := hcont hdist
  rw [dist_eq_norm] at hfx
  exact hfx.le

end

end FourierConvergence
