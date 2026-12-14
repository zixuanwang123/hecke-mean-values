import RayClassHeckeMoment.LongLimit
import RayClassHeckeMoment.MeanContinuity
import RayClassHeckeMoment.HighMoment
import RayClassHeckeMoment.PowerDifference

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

theorem realMoment_I1 [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : IntegralIdealNZ K in modulusLimit K, ∀ σ : ℝ,
      1 < σ → σ ≤ 1+δ → |realMomentStd K α q - momentAbove K α σ q| < ε/3 := by
  obtain ⟨k,hk⟩ := exists_nat_gt α
  have hk0 : 0 < k := by exact_mod_cast ha.trans hk
  have ht := uniformMomentTail_proof K hfin
  obtain ⟨B,hB⟩ := high_moment_of_tail K hfin ht k hk0
  let C := max 1 (α * Real.sqrt (1 + |B|))
  let p := min α 1 / 2
  have hp : 0 < p := by unfold p; positivity
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hlim : Tendsto (fun x : ℝ => C * x ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => C * x ^ p) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨η,hη,hsmall⟩ := (eventually_mem_nhdsWithin.and
    (hlim.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity)))).exists
  obtain ⟨δ,hδ,hd⟩ := mean_continuity_of_tail K hfin ht (η := η) hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hB,hd] with q hq hq'
  intro σ hσ hu
  have h := mean_power_difference α k B ha hk0 (by linarith) (nonPrincipalCharsStd K q.val q.property)
    (rayClassNumberStd K q.val : ℝ) (classNumberStd_pos K q) (by exact_mod_cast nonPrincipal_card_le K q)
    (momentL K 1 q) (momentL K σ q) (hq 1 le_rfl) (hq σ hσ.le)
  have hs := lt_of_le_of_lt (h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (hq' σ hσ hu).le hp.le) hC)) hsmall
  simpa only [realMomentStd, momentAbove, momentL, if_true, if_neg hσ.ne'] using hs

/-- 定理 1.3。固定 σ 后才取模理想的极限。 -/
theorem theorem_1_3_std [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {α : ℝ} (ha : 0 < α) :
    Tendsto (fun q : IntegralIdealNZ K => realMomentStd K α q - diagonalK K (α/2) q.val)
      (modulusLimit K) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨d₁,h₁,H₁⟩ := realMoment_I1 K hfin ha he
  obtain ⟨d₂,h₂,_,H₂⟩ := realMoment_I2 K (z := α/2) (by positivity) he
  let σ := 1 + min d₁ d₂
  have hs : 1 < σ := lt_add_of_pos_right _ (lt_min h₁ h₂)
  have H₃ := Metric.tendsto_nhds.mp (realMoment_I3 K hfin ha hs) (ε/3) (by positivity)
  filter_upwards [H₁,H₃] with q hq hi
  have hA := abs_lt.mp (hq σ hs (add_le_add_right (min_le_left d₁ d₂) 1))
  have hB := abs_lt.mp (H₂ σ hs (add_le_add_right (min_le_right d₁ d₂) 1) q.val)
  rw [Real.dist_eq, sub_zero, abs_lt] at hi ⊢
  constructor <;> linarith

theorem theorem_1_3_complete_statement : Theorem13StdStatement K := by
  intro inst hfin α ha
  exact theorem_1_3_std K hfin ha

end RayClassHeckeMoment
