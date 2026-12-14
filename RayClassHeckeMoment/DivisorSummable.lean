import RayClassHeckeMoment.DiagonalSeries

open NumberField
namespace RayClassHeckeMoment

/-- 论文第 839 行的非负级数。取增长指数为 (σ−1)/2，余下的指数仍大于 1。 -/
theorem summable_divisorK_rpow (K : Type*) [Field K] [NumberField K] (z σ : ℝ)
    (hz : 0 ≤ z) (hs : 1 < σ) :
    Summable (fun a : IntegralIdealNZ K => divisorK K z a.val / (Ideal.absNorm a.val : ℝ) ^ σ) := by
  obtain ⟨C, _, h⟩ := divisorK_bound K z ((σ - 1) / 2) hz (by linarith)
  refine Summable.of_nonneg_of_le (fun a => div_nonneg (divisorK_nonneg K hz a.val)
    (by positivity)) ?_ ((summable_norm_rpow K ((σ + 1) / 2) (by linarith)).mul_left C)
  intro a
  have hp : 0 < (Ideal.absNorm a.val : ℝ) := zero_lt_one.trans_le (one_le_idealNorm K a)
  refine le_trans (div_le_div_of_nonneg_right (h a.val a.property) (by positivity)) ?_
  rw [mul_div_assoc, ← Real.rpow_sub hp, show (σ - 1) / 2 - σ = -((σ + 1) / 2) by ring,
    Real.rpow_neg hp.le, one_div]

end RayClassHeckeMoment
