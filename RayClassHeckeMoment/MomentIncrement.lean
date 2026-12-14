import RayClassHeckeMoment.UniformTail
open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

theorem momentP_increment (σ : ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) (n : ℕ) :
    momentP K σ q χ (n+1) - momentP K σ q χ n =
    (((n+1 : ℕ) : ℝ) ^ (1-σ) : ℝ) * (momentP K 1 q χ (n+1) - momentP K 1 q χ n) := by
  classical
  have h : shortSet K n ⊆ shortSet K (n+1) := fun a ha =>
    (mem_shortSet K _ _).mpr (((mem_shortSet K _ _).mp ha).trans (Nat.le_succ n))
  unfold momentP
  rw [← Finset.sum_sdiff_eq_sub h, ← Finset.sum_sdiff_eq_sub h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hn := Finset.mem_sdiff.mp ha
  simp only [mem_shortSet] at hn
  have he : Ideal.absNorm a.val = n+1 := by omega
  rw [he, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hp : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  rw [Real.rpow_sub hp, Real.rpow_one]
  field_simp

theorem momentP_interval (σ : ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val)
    (X N : ℕ) (hXN : X ≤ N) :
    momentP K σ q χ N - momentP K σ q χ X =
    ∑ n ∈ Finset.Ico X N, (((n+1 : ℕ) : ℝ) ^ (1-σ) : ℝ) *
      ((Pchi K (pinnedWStd K q.val χ) (n+1) - Pchi K (pinnedWStd K q.val χ) X) -
       (Pchi K (pinnedWStd K q.val χ) n - Pchi K (pinnedWStd K q.val χ) X)) := by
  rw [← Finset.sum_Ico_sub (momentP K σ q χ) hXN]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [momentP_increment, momentP_one, momentP_one, sub_sub_sub_cancel_right]

end RayClassHeckeMoment
