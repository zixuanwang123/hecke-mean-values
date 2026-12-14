import RayClassHeckeMoment.RealMomentI3

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

def momentP (σ : ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) (T : ℕ) : ℂ :=
  ∑ a ∈ shortSet K T, ((1 / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * pinnedWStd K q.val χ a.val

def momentL (σ : ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) : ℂ :=
  if σ = 1 then LK K (pinnedWStd K q.val χ) else LAbove K σ q χ

theorem momentP_one (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) (T : ℕ) :
    momentP K 1 q χ T = Pchi K (pinnedWStd K q.val χ) T := by
  unfold momentP Pchi
  refine Finset.sum_bij (fun a _ => a.val) (fun a ha => (mem_idealsUpTo K).mpr
    ⟨a.property, (mem_shortSet K T a).mp ha⟩) (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
  · intro a ha
    obtain ⟨h,he⟩ := (mem_idealsUpTo K).mp ha
    exact ⟨⟨a,h⟩, (mem_shortSet K T _).mpr he,rfl⟩
  · intro a _
    simp only [Real.rpow_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [div_mul_eq_mul_div, one_mul]

theorem momentP_tendsto [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {σ : ℝ} (hs : 1 ≤ σ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) (hχ : χ ≠ 1) :
    Tendsto (momentP K σ q χ) atTop (𝓝 (momentL K σ q χ)) := by
  unfold momentL
  split_ifs with h
  · subst σ
    simpa only [show momentP K 1 q χ = Pchi K (pinnedWStd K q.val χ) from funext (momentP_one K q χ)] using
      ((moduleEGap (K := K) hfin) q.val q.property χ hχ)
  have hσ : 1 < σ := lt_of_le_of_ne hs (Ne.symm h)
  have hw := norm_pinnedWStd_le_one K q.val (finite_rayClassGroupStd_of_ne_bot K q.val q.property) χ
  have hsum : Summable (fun a : IntegralIdealNZ K =>
      ((1 / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * pinnedWStd K q.val χ a.val) := by
    refine (summable_norm_rpow K σ hσ).of_norm_bounded fun a => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hw _)
  have ht : Tendsto (shortSet K) atTop atTop := by
    rw [tendsto_atTop]
    intro t
    let N := fun a : IntegralIdealNZ K => Ideal.absNorm a.val
    filter_upwards [eventually_ge_atTop (t.sup N)] with n hn
    intro a ha
    exact (mem_shortSet K _ a).mpr ((Finset.le_sup (f := N) ha).trans hn)
  exact hsum.hasSum.comp ht

def UniformMomentTail : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : IntegralIdealNZ K in modulusLimit K,
    ∀ σ : ℝ, 1 ≤ σ → ∀ T : ℕ, 1 ≤ T → T ≤ gapX K q.val →
    (∀ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentL K σ q χ - momentP K σ q χ T‖ ≤ C * Real.log (Ideal.absNorm q.val : ℝ)) ∧
    (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentL K σ q χ - momentP K σ q χ T‖^2) / (rayClassNumberStd K q.val : ℝ) ≤
      C * (1 / (T : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))

end RayClassHeckeMoment
