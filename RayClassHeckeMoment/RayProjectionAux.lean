import RayClassHeckeMoment.DivisorBasic
import RayClassHeckeMoment.PinnedMul

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K] (q d : Ideal (𝓞 K)) (hdq : d ∣ q)

theorem isOneMod_of_dvd (hdq : d ∣ q) (hq : q ≠ 0) {x : K} (h : IsOneMod K q x) :
    IsOneMod K d x := by
  intro p hp
  obtain ⟨hv, hs⟩ := h p (dvd_trans hp hdq)
  refine ⟨hv, hs.trans (WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr ?_)))⟩
  obtain ⟨a,rfl⟩ := hdq
  obtain ⟨hd,ha⟩ := mul_ne_zero_iff.mp hq
  simp only [multIn, idealFactors_mul K hd ha, Multiset.count_add, Nat.le_add_right]

theorem Pq_of_dvd (hdq : d ∣ q) (hq : q ≠ 0) : Pq K q ≤ Pq K d := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u, isOneMod_of_dvd K q d hdq hq hu, rfl⟩

/-- 对非零模理想取自然降模映射。零模不在论文的范围内，约定取平凡同态。 -/
def rayProjectionStd (hdq : d ∣ q) : rayClassGroupStd K q →* rayClassGroupStd K d :=
  if hq : q ≠ 0 then
    QuotientGroup.map ((Pq K q).subgroupOf (Ifrac K q)) ((Pq K d).subgroupOf (Ifrac K d))
      (Subgroup.inclusion (Ifrac_anti K hdq)) (fun _ h => Pq_of_dvd K q d hdq hq h)
  else { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (one_mul _).symm }

theorem rayProjectionStd_mk (hdq : d ∣ q) (hq : q ≠ 0) (a : Ifrac K q) :
    rayProjectionStd K q d hdq (QuotientGroup.mk a) =
    QuotientGroup.mk (⟨a.val, Ifrac_anti K hdq a.property⟩ : Ifrac K d) := by
  rw [rayProjectionStd, dif_pos hq]
  rfl

def induceStd (hdq : d ∣ q) (ψ : RayCharStd K d) : RayCharStd K q :=
  ψ.comp (rayProjectionStd K q d hdq)

theorem induceStd_self (hq : q ≠ 0) (ψ : RayCharStd K q) : induceStd K q q dvd_rfl ψ = ψ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  rw [induceStd, MonoidHom.comp_apply, rayProjectionStd_mk K q q dvd_rfl hq]

private theorem pinnedWStd_zero_or_bad (ψ : RayCharStd K q) (a : Ideal (𝓞 K))
    (h : a = 0 ∨ ¬ IsCoprime a q) : pinnedWStd K q ψ a = 0 := by
  unfold pinnedWStd
  apply dif_neg
  rintro ⟨ha, hc⟩
  change IsCoprimeTo K q (unitToFrac a ha) at hc
  rw [unitToFrac_eq] at hc
  exact h.elim ha (fun hn => hn (isCoprime_of_isCoprimeTo q a ha hc))

/-- 诱导字符在所有整理想上的扩零公式，含零理想。 -/
theorem pinnedWStd_induceStd (hdq : d ∣ q) (hq : q ≠ 0) (ψ : RayCharStd K d) (a : Ideal (𝓞 K)) :
    pinnedWStd K q (induceStd K q d hdq ψ) a =
      if IsCoprime a q then pinnedWStd K d ψ a else 0 := by
  by_cases hc : IsCoprime a q
  · rw [if_pos hc]
    by_cases ha : a = 0
    · rw [pinnedWStd_zero_or_bad K q _ a (.inl ha), pinnedWStd_zero_or_bad K d _ a (.inl ha)]
    have h : toFractionalIdealUnit K a ha ∈ Ifrac K q := by
      change IsCoprimeTo K q (unitToFrac a ha)
      rw [unitToFrac_eq]
      exact isCoprimeTo_of_isCoprime q a ha hc
    rw [pinnedWStd_apply K q _ a ha h, pinnedWStd_apply K d _ a ha (Ifrac_anti K hdq h),
      induceStd, MonoidHom.comp_apply, rayClassOfIdealStd, rayProjectionStd_mk K q d hdq hq]
    rfl
  · rw [if_neg hc, pinnedWStd_zero_or_bad K q _ a (.inr hc)]

end RayClassHeckeMoment
