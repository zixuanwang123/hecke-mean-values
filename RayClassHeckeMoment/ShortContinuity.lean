import RayClassHeckeMoment.UniformTail

open NumberField
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 固定截断长度后，系数差的绝对值之和与模理想、特征无关。 -/
theorem momentP_uniform_continuity (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ →
      ∀ (q : IntegralIdealNZ K) (χ : RayCharStd K q.val),
        ‖momentP K 1 q χ T - momentP K σ q χ T‖ < ε := by
  let c := fun (a : IntegralIdealNZ K) (s : ℝ) => 1 / (Ideal.absNorm a.val : ℝ) ^ s
  let F := fun s : ℝ => ∑ a ∈ shortSet K T, |c a 1 - c a s|
  have hc (a : IntegralIdealNZ K) : Continuous (c a) := by
    have hn := zero_lt_one.trans_le (one_le_idealNorm K a)
    exact continuous_const.div (continuous_const.rpow continuous_id (fun _ => Or.inl hn.ne'))
      (fun s => (Real.rpow_pos_of_pos hn s).ne')
  have hF : Continuous F := continuous_finsetSum _ fun a _ => (continuous_const.sub (hc a)).abs
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := 1)) ε hε
  refine ⟨r/2, half_pos hr, fun σ hσ hs q χ => ?_⟩
  have hdist : dist σ 1 < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hσ)]
    linarith
  have hsmall := h hdist
  rw [Real.dist_eq, show F 1 = 0 by simp [F], sub_zero] at hsmall
  apply lt_of_le_of_lt _ ((le_abs_self (F σ)).trans_lt hsmall)
  unfold momentP
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_pinnedWStd_le_one K q.val
    (finite_rayClassGroupStd_of_ne_bot K q.val q.property) χ a.val)

end RayClassHeckeMoment
