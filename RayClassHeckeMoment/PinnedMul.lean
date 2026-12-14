import RayClassHeckeMoment.FinalGap

open NumberField
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K)) (χ : RayCharStd K q)

private def coprimeLift (a : Ideal (𝓞 K)) (ha : a ≠ 0) (hc : IsCoprime a q) : Ifrac K q :=
  ⟨toFractionalIdealUnit K a ha, by
    change IsCoprimeTo K q (unitToFrac a ha)
    rw [unitToFrac_eq]
    exact isCoprimeTo_of_isCoprime q a ha hc⟩

private theorem eval_lift (a : Ideal (𝓞 K)) (ha : a ≠ 0) (hc : IsCoprime a q) :
    pinnedWStd K q χ a = (χ (QuotientGroup.mk (coprimeLift K q a ha hc)) : ℂ) :=
  pinnedWStd_apply K q χ a ha (coprimeLift K q a ha hc).property

private theorem eval_zero (a : Ideal (𝓞 K)) (hc : ¬ IsCoprime a q) :
    pinnedWStd K q χ a = 0 := by
  unfold pinnedWStd
  apply dif_neg
  rintro ⟨ha, h⟩
  change IsCoprimeTo K q (unitToFrac a ha) at h
  rw [unitToFrac_eq] at h
  exact hc (isCoprime_of_isCoprimeTo q a ha h)

theorem pinnedWStd_one : pinnedWStd K q χ 1 = 1 := by
  have hc : IsCoprime (1 : Ideal (𝓞 K)) q := isCoprime_one_left
  have h : coprimeLift K q 1 one_ne_zero hc = 1 := by
    apply Subtype.ext
    apply Units.ext
    change unitToFrac 1 one_ne_zero = 1
    rw [unitToFrac_eq, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
  rw [eval_lift K q χ 1 one_ne_zero hc, h, QuotientGroup.mk_one, map_one, Units.val_one]

theorem pinnedWStd_mul (a b : Ideal (𝓞 K)) (ha : a ≠ 0) (hb : b ≠ 0) :
    pinnedWStd K q χ (a * b) = pinnedWStd K q χ a * pinnedWStd K q χ b := by
  by_cases hca : IsCoprime a q
  · by_cases hcb : IsCoprime b q
    · have h : coprimeLift K q (a*b) (mul_ne_zero ha hb) (hca.mul_left hcb) =
          coprimeLift K q a ha hca * coprimeLift K q b hb hcb := by
        apply Subtype.ext
        apply Units.ext
        change unitToFrac (a*b) (mul_ne_zero ha hb) = unitToFrac a ha * unitToFrac b hb
        rw [unitToFrac_eq, unitToFrac_eq, unitToFrac_eq, FractionalIdeal.coeIdeal_mul]
      rw [eval_lift K q χ (a*b) (mul_ne_zero ha hb) (hca.mul_left hcb), h,
        QuotientGroup.mk_mul, map_mul, Units.val_mul, eval_lift K q χ a ha hca,
        eval_lift K q χ b hb hcb]
    · rw [eval_zero K q χ (a*b) (fun h => hcb h.of_mul_left_right), eval_zero K q χ b hcb, mul_zero]
  · rw [eval_zero K q χ (a*b) (fun h => hca h.of_mul_left_left), eval_zero K q χ a hca, zero_mul]

end RayClassHeckeMoment
