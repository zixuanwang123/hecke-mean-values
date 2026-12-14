import RayClassHeckeMoment.WeightedMean
import RayClassHeckeMoment.GlobalBinomial

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 仅在 σ > 1 时取绝对收敛的理想级数。 -/
def LAbove (σ : ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) : ℂ :=
  ∑' a : IntegralIdealNZ K, ((1 / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * pinnedWStd K q.val χ a.val

def momentAbove (α σ : ℝ) (q : IntegralIdealNZ K) : ℝ :=
  (∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖LAbove K σ q χ‖ ^ α) /
    (rayClassNumberStd K q.val : ℝ)

def realWeight (z σ : ℝ) (a : IntegralIdealNZ K) : ℝ :=
  divisorK K z a.val / (Ideal.absNorm a.val : ℝ)^σ

theorem realWeight_sq (z σ : ℝ) (a : IntegralIdealNZ K) :
    realWeight K z σ a ^ 2 = diagTerm K z σ a := by
  unfold realWeight diagTerm
  rw [div_pow, mul_comm (2:ℝ) σ, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem momentAbove_eq {α σ : ℝ} (ha : 0 < α) (hs : 1 < σ) (q : IntegralIdealNZ K) :
    momentAbove K α σ q = squareAvg K q (weightedValue K (realWeight K (α/2) σ) q) := by
  unfold momentAbove squareAvg
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  have h := norm_tsum_divisorK_pinnedWStd K (α/2) σ (by positivity) hs q.val q.property χ
  simp only [divisorK_one] at h
  unfold weightedValue realWeight LAbove
  rw [h, ← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num

theorem realMoment_I3 [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {α σ : ℝ} (ha : 0 < α) (hs : 1 < σ) :
    Tendsto (fun q : IntegralIdealNZ K => momentAbove K α σ q - diagonalSigma K (α/2) σ q.val)
      (modulusLimit K) (𝓝 0) := by
  have hz : 0 ≤ α/2 := by positivity
  have hf : ∀ a, 0 ≤ realWeight K (α/2) σ a := fun a =>
    div_nonneg (divisorK_nonneg K hz a.val) (by positivity)
  have hsq : Summable (fun a => realWeight K (α/2) σ a ^ 2) := by
    simp only [realWeight_sq]
    exact diagTerm_sum K hz hs.le
  have ht := weighted_mean_tendsto K hfin hf (summable_divisorK_rpow K _ _ hz hs) hsq
  simp only [realWeight_sq] at ht
  simp only [momentAbove_eq K ha hs, diagonalSigma]
  exact ht

end RayClassHeckeMoment
