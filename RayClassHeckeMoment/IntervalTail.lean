import RayClassHeckeMoment.UniformTail

open NumberField Filter
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

private theorem interval_coprime_sum (q : IntegralIdealNZ K) (T : ℕ) (f : Ideal (𝓞 K) → ℝ) :
    ∑ a ∈ shortCoprime K q.val T, f a.val = ∑ a ∈ coprimeIdealsUpTo K q.val T, f a := by
  classical
  refine Finset.sum_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro a ha
    refine (mem_coprimeIdealsUpTo K).mpr ⟨(mem_idealsUpTo K).mpr
      ⟨a.property.1, (mem_shortCoprime K _ _ _).mp ha⟩, ?_⟩
    apply (primeDivs_not_dvd_iff_isCoprimeTo K _ _ q.property a.property.1).mpr
    rw [unitToFrac_eq]
    exact isCoprimeTo_of_isCoprime _ _ a.property.1 a.property.2
  · intro a ha
    obtain ⟨ha', hc⟩ := (mem_coprimeIdealsUpTo K).mp ha
    obtain ⟨h0, hT⟩ := (mem_idealsUpTo K).mp ha'
    have h := (primeDivs_not_dvd_iff_isCoprimeTo K _ _ q.property h0).mp hc
    rw [unitToFrac_eq] at h
    exact ⟨⟨a, h0, isCoprime_of_isCoprimeTo _ _ h0 h⟩, (mem_shortCoprime K _ _ _).mpr hT, rfl⟩

private def intervalWeight (q : IntegralIdealNZ K) (σ : ℝ) (a : CoprimeIdealNZ K q.val) : ℂ :=
  ((1 / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ)

private theorem interval_weight_le (q : IntegralIdealNZ K) (σ : ℝ) (hs : 1 ≤ σ)
    (a : CoprimeIdealNZ K q.val) : ‖intervalWeight K q σ a‖ ≤ 1 / (Ideal.absNorm a.val : ℝ) := by
  have hn : 1 ≤ (Ideal.absNorm a.val : ℝ) := one_le_idealNorm K (forgetCoprime K q.val a)
  unfold intervalWeight
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le hn)
    (by simpa using Real.rpow_le_rpow_of_exponent_le hn hs)

private theorem interval_p_sum (q : IntegralIdealNZ K) (σ : ℝ) (χ : RayCharStd K q.val) (T : ℕ) :
    momentP K σ q χ T = ∑ a ∈ shortCoprime K q.val T,
      intervalWeight K q σ a * pinnedWStd K q.val χ a.val := by
  classical
  let t := shortCoprime K q.val T
  let e := forgetCoprime K q.val
  let g := fun a : IntegralIdealNZ K => ((1 / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) *
    pinnedWStd K q.val χ a.val
  have h : t.image e ⊆ shortSet K T := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_preimage.mp hb
  change ∑ a ∈ shortSet K T, g a = ∑ a ∈ t, g (e a)
  rw [← Finset.sum_image (forgetCoprime_inj K q.val).injOn]
  refine (Finset.sum_subset h ?_).symm
  intro a ha hn
  have hc : ¬ IsCoprime a.val q.val := fun hd => hn (Finset.mem_image.mpr
    ⟨⟨a.val,a.property,hd⟩, Finset.mem_preimage.mpr ha,rfl⟩)
  have he : classOfIdealStd K q.val a.val = none := by
    apply (classOfIdealStd_eq_none_iff K a.property).mpr
    rw [unitToFrac_eq]
    exact mt (isCoprime_of_isCoprimeTo q.val a.val a.property) hc
  simp [g, pinnedWStd_eq_classOfIdealStd, he]

/-- 论文第 351–368 行的有限区间项，两个界均对 σ 和 T 一致。 -/
theorem interval_tail_bounds [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in modulusLimit K, ∀ σ : ℝ, 1 ≤ σ → ∀ T : ℕ,
      1 ≤ T → T ≤ gapX K q.val →
      (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
        ‖momentP K σ q χ (gapX K q.val) - momentP K σ q χ T‖ ^ 2) ≤
          C * (rayClassNumberStd K q.val : ℝ) / T ∧
      ∀ χ : RayCharStd K q.val, ‖momentP K σ q χ (gapX K q.val) - momentP K σ q χ T‖ ≤
        C * Real.log (Ideal.absNorm q.val : ℝ) := by
  classical
  obtain ⟨A, hA, hsq⟩ := HqCoprimeSq_tail_diff K
  obtain ⟨B, _, hlog⟩ := HqCoprime_le_log_cutoff K
  refine ⟨max A B, hA.le.trans (le_max_left _ _), ?_⟩
  have hQ : Tendsto (fun q : IntegralIdealNZ K => (Ideal.absNorm q.val : ℝ))
      (modulusLimit K) atTop := tendsto_natCast_atTop_atTop.comp tendsto_comap
  filter_upwards [hQ.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp hQ).eventually (eventually_ge_atTop 1)] with q hq hl
  change 1 ≤ Real.log (Ideal.absNorm q.val : ℝ) at hl
  intro σ hs T hT hTX
  let X := gapX K q.val
  let s := shortCoprime K q.val X \ shortCoprime K q.val T
  have hsub : shortCoprime K q.val T ⊆ shortCoprime K q.val X := fun a ha =>
    (mem_shortCoprime K _ _ _).mpr (((mem_shortCoprime K _ _ _).mp ha).trans hTX)
  have hmem : s ⊆ shortCoprime K q.val X := Finset.sdiff_subset
  have heq (χ : RayCharStd K q.val) : momentP K σ q χ X - momentP K σ q χ T =
      ∑ a ∈ s, intervalWeight K q σ a * pinnedWStd K q.val χ a.val := by
    rw [interval_p_sum, interval_p_sum, Finset.sum_sdiff_eq_sub hsub]
  constructor
  · have hdiag : ∑ a ∈ s, ‖intervalWeight K q σ a‖ ^ 2 ≤ A / T := by
      calc
        _ ≤ ∑ a ∈ s, 1 / (Ideal.absNorm a.val : ℝ)^2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          simpa only [div_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg _)
            (interval_weight_le K q σ hs a) 2
        _ = HqCoprimeSq K q.val X - HqCoprimeSq K q.val T := by
          rw [Finset.sum_sdiff_eq_sub hsub, HqCoprimeSq_eq_sum_coprimeIdealsUpTo,
            HqCoprimeSq_eq_sum_coprimeIdealsUpTo,
            ← interval_coprime_sum K q X, ← interval_coprime_sum K q T]
        _ ≤ _ := hsq q.val q.property T X hT hTX
    change (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentP K σ q χ X - momentP K σ q χ T‖ ^ 2) ≤ _
    simp only [heq]
    rw [weighted_short_std K hfin q.val q.property s
      (fun a ha => (mem_shortCoprime K _ _ _).mp (hmem ha)) (intervalWeight K q σ)]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    rw [mul_comm (max A B), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hdiag.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg T))) (Nat.cast_nonneg _)
  · intro χ
    have hw := norm_pinnedWStd_le_one K q.val (finite_rayClassGroupStd_of_ne_bot K _ q.property) χ
    rw [heq]
    calc
      _ ≤ ∑ a ∈ s, 1 / (Ideal.absNorm a.val : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (interval_weight_le K q σ hs a)
      _ ≤ ∑ a ∈ shortCoprime K q.val X, 1 / (Ideal.absNorm a.val : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hmem (fun _ _ _ => by positivity)
      _ = HqCoprime K q.val X := interval_coprime_sum K q X (fun a => 1 / (Ideal.absNorm a : ℝ))
      _ ≤ B * Real.log (Ideal.absNorm q.val : ℝ) := hlog _ _ hl (hT.trans hTX)
        ((gapX_le_norm K hq).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hl)

end RayClassHeckeMoment
