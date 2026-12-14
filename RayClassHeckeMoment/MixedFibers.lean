import RayClassHeckeMoment.MixedShortAux

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K] (q d : IntegralIdealNZ K)

/-- 按乘积 a 分组的短理想对。 -/
abbrev mixedFiber (a : CoprimeIdealNZ K q.val) :=
  ((shortCoprime K q.val (gapX K q.val)).product (shortCoprime K q.val (gapX K d.val))).filter
    (fun p => mulCoprime K q.val p.1 p.2 = a)

private theorem fiber_mul {a : CoprimeIdealNZ K q.val} {p : CoprimeIdealNZ K q.val × CoprimeIdealNZ K q.val}
    (hp : p ∈ mixedFiber K q d a) : p.1.val * p.2.val = a.val :=
  congrArg (fun u : CoprimeIdealNZ K q.val => u.val) (Finset.mem_filter.mp hp).2

private theorem fiber_image_subset (a : CoprimeIdealNZ K q.val) :
    (mixedFiber K q d a).image (fun p => p.2.val) ⊆ idealDivisors K a.val := by
  intro c hc
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
  exact (mem_idealDivisors K a.property.1).mpr ⟨p.1.val, (fiber_mul K q d hp).symm.trans (mul_comm _ _)⟩

private theorem fiber_image_sum (r : ℕ) (a : CoprimeIdealNZ K q.val) :
    ∑ p ∈ mixedFiber K q d a, mixedShortPairWeight K q r p.1 p.2 =
      (∑ c ∈ (mixedFiber K q d a).image (fun p => p.2.val), divisorK K r c) /
        (Ideal.absNorm a.val : ℝ) := by
  have hi : Set.InjOn (fun p : CoprimeIdealNZ K q.val × CoprimeIdealNZ K q.val => p.2.val)
      ↑(mixedFiber K q d a) := by
    intro p hp t ht e
    change p.2.val = t.2.val at e
    refine Prod.ext (Subtype.ext (mul_right_cancel₀ t.2.property.1 ?_)) (Subtype.ext e)
    exact (congrArg (p.1.val * ·) e.symm).trans ((fiber_mul K q d hp).trans (fiber_mul K q d ht).symm)
  rw [Finset.sum_image hi, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mixedShortPairWeight, shortPairWeight_eq K q r, fiber_mul K q d hp]

private theorem fiber_image_eq (hdq : d.val ∣ q.val) (a : CoprimeIdealNZ K q.val)
    (ha : Ideal.absNorm a.val ≤ gapX K d.val) :
    (mixedFiber K q d a).image (fun p => p.2.val) = idealDivisors K a.val := by
  apply Finset.Subset.antisymm (fiber_image_subset K q d a)
  intro c hc
  obtain ⟨b,he⟩ := (mem_idealDivisors K a.property.1).mp hc
  have h0 : c * b ≠ 0 := he ▸ a.property.1
  have hcop : IsCoprime (c*b) q.val := he ▸ a.property.2
  let B : CoprimeIdealNZ K q.val := ⟨b, (mul_ne_zero_iff.mp h0).2, hcop.of_mul_left_right⟩
  let C : CoprimeIdealNZ K q.val := ⟨c, (mul_ne_zero_iff.mp h0).1, hcop.of_mul_left_left⟩
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp a.property.1)
  have hb : b ∣ a.val := ⟨c, he.trans (mul_comm _ _)⟩
  refine Finset.mem_image.mpr ⟨(B,C), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,
    Subtype.ext ((mul_comm b c).trans he.symm)⟩, rfl⟩
  · exact (mem_shortCoprime K _ _ _).mpr ((Nat.le_of_dvd hn (Ideal.absNorm.map_dvd hb)).trans
      (ha.trans (gapX_mono_of_dvd K hdq)))
  · exact (mem_shortCoprime K _ _ _).mpr ((Nat.le_of_dvd hn (Ideal.absNorm.map_dvd
      ((mem_idealDivisors K a.property.1).mp hc))).trans ha)

theorem mixedFiber_le (r : ℕ) (a : CoprimeIdealNZ K q.val) :
    ∑ p ∈ mixedFiber K q d a, mixedShortPairWeight K q r p.1 p.2 ≤
      divisorK K (↑(r+1 : ℕ)) a.val / (Ideal.absNorm a.val : ℝ) := by
  rw [fiber_image_sum, ← divisorK_convolution K r a.val a.property.1]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (fiber_image_subset K q d a) (fun _ _ _ => divisorK_nonneg K (Nat.cast_nonneg _) _)) (by positivity)

theorem mixedFiber_eq (hdq : d.val ∣ q.val) (r : ℕ) (a : CoprimeIdealNZ K q.val)
    (ha : Ideal.absNorm a.val ≤ gapX K d.val) :
    ∑ p ∈ mixedFiber K q d a, mixedShortPairWeight K q r p.1 p.2 =
      divisorK K (↑(r+1 : ℕ)) a.val / (Ideal.absNorm a.val : ℝ) := by
  rw [fiber_image_sum, fiber_image_eq K q d hdq a ha, divisorK_convolution K r a.val a.property.1]

end RayClassHeckeMoment
