import RayClassHeckeMoment.MixedPowers
import RayClassHeckeMoment.MixedArithmetic
import RayClassHeckeMoment.MixedFinalBound
open NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

theorem mixed_std_estimate (q d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)]
    (a : rayClassGroupStd K d.val → ℂ) (A : ℕ → rayClassGroupStd K d.val → ℂ)
    (m u v : ℕ) (hu : u ≤ m) (hv : v ≤ m) {H E : ℝ} (hH : 1 ≤ H) (hE : 0 ≤ E)
    (hL : ∀ ψ : RayCharStd K d.val, ψ ≠ 1 → mixedFT a ψ = LK K (inducedWeight K q.val d.val ψ))
    (ha : ∑ x, ‖a x‖ ≤ H) (he : ∀ χ, mixedFT (A 0) χ = 1)
    (hA : ∀ n ≤ m, ∑ x, ‖A n x‖ ≤ H ^ n)
    (hstep : ∀ n < m, ∀ x, ‖mixedConv a (A n) x - A (n+1) x‖ ≤ E) :
    ‖mixedMoment K u v q d - (rayClassNumberStd K d.val : ℂ) * ∑ x, A u x * conj (A v x)‖ ≤
      (rayClassNumberStd K d.val : ℝ) * (2 * H^m * (m * H^m * E)) + (H^m)^2 := by
  have h := @mixedPow_estimate (rayClassGroupStd K d.val) (instCommGroupRayClassGroupStd K d.val)
    _ (instFintypeRayCharStd K d.val) (Classical.decEq _) a A m u v hu hv H E hH hE ha he hA hstep
  have hset : nonPrincipalCharsStd K d.val d.property = @Finset.erase (rayClassGroupStd K d.val →* ℂˣ)
      (Classical.decEq _) (@Finset.univ _ (instFintypeRayCharStd K d.val)) 1 := by
    ext ψ
    simp [mem_nonPrincipalCharsStd]
  have heq : mixedMoment K u v q d = ∑ ψ ∈ nonPrincipalCharsStd K d.val d.property,
      mixedFT a ψ ^ u * conj (mixedFT a ψ) ^ v := by
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    rw [hL ψ ((mem_nonPrincipalCharsStd K _ _).mp hψ)]
  rw [heq,hset]
  exact h

end RayClassHeckeMoment
