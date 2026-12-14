import RayClassHeckeMoment.ShortContinuity

open NumberField Filter Topology
namespace RayClassHeckeMoment

private theorem mean_three_errors {ι : Type*} (s : Finset ι) (H : ℝ) (hH : 0 < H)
    (hc : (s.card : ℝ) ≤ H) (u v p r : ι → ℂ) (B E : ℝ)
    (hu : (∑ i ∈ s, ‖u i - p i‖^2) / H ≤ B)
    (hv : (∑ i ∈ s, ‖v i - r i‖^2) / H ≤ B)
    (hp : ∀ i, ‖p i - r i‖ < E) :
    (∑ i ∈ s, ‖u i - v i‖^2) / H ≤ 3 * (B + B + E^2) := by
  have h (i : ι) : ‖u i - v i‖^2 ≤ 3 * (‖u i - p i‖^2 + ‖v i - r i‖^2 + E^2) := by
    have ht : ‖u i - v i‖ ≤ ‖u i - p i‖ + ‖v i - r i‖ + E := by
      calc
        _ = ‖(u i - p i) - (v i - r i) + (p i - r i)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (hp i).le)
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    nlinarith only [sq_nonneg (‖u i - p i‖ - ‖v i - r i‖),
      sq_nonneg (‖u i - p i‖ - E), sq_nonneg (‖v i - r i‖ - E)]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) hH.le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_div_assoc, add_div, add_div]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu hv) ?_) (by norm_num)
  exact (div_le_iff₀ hH).mpr (by rw [mul_comm (E^2)]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- 论文第 801–813 行。先选截断长度，再选右邻域，最后统一限制模理想的范数。 -/
theorem mean_continuity_of_tail (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (ht : UniformMomentTail K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : IntegralIdealNZ K in modulusLimit K,
      ∀ σ : ℝ, 1 < σ → σ ≤ 1+δ →
      (∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖momentL K 1 q χ - momentL K σ q χ‖^2) /
        (rayClassNumberStd K q.val : ℝ) < η := by
  obtain ⟨C,_,htail⟩ := ht
  have hTlim : Tendsto (fun n : ℕ => C * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [one_div, mul_zero] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul C)
  obtain ⟨T,hT,hTC⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hTlim.eventually (gt_mem_nhds (show (0:ℝ) < η / 24 by positivity)))).exists
  obtain ⟨δ,hδ,hsmall⟩ := momentP_uniform_continuity K T (Real.sqrt (η/12)) (by positivity)
  have hHlim : Tendsto (fun q : IntegralIdealNZ K => C * (1 / (rayClassNumberStd K q.val : ℝ)))
      (modulusLimit K) (𝓝 0) := by
    simpa only [one_div, mul_zero] using
      ((rayClassNumberStd_tendsto K hfin).inv_tendsto_atTop.const_mul C)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [htail, (gapX_atTop K).eventually (eventually_ge_atTop T),
    hHlim.eventually (gt_mem_nhds (show (0:ℝ) < η / 24 by positivity))] with q hq hX hHC
  intro σ hσ hs
  have hc : ((nonPrincipalCharsStd K q.val q.property).card : ℝ) ≤ rayClassNumberStd K q.val := by
    exact_mod_cast nonPrincipal_card_le K q
  refine (mean_three_errors _ _ (classNumberStd_pos K q) hc (momentL K 1 q) (momentL K σ q)
    (fun χ => momentP K 1 q χ T) (fun χ => momentP K σ q χ T) _ _
    (hq 1 le_rfl T hT hX).2 (hq σ hσ.le T hT hX).2 (hsmall σ hσ hs q)).trans_lt ?_
  change C * (1 / (T : ℝ)) < η / 24 at hTC
  change C * (1 / (rayClassNumberStd K q.val : ℝ)) < η / 24 at hHC
  rw [Real.sq_sqrt (by positivity), mul_add C]
  linarith

end RayClassHeckeMoment
