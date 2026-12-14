import RayClassHeckeMoment.DivisorConvolution

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

/-- 若 b 是尾部的乘积，首因子 c 满足 b * c = a。 -/
private def firstFactor (a b : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  if h : b ∣ a then Classical.choose h else 0

private theorem firstFactor_spec {a b : Ideal (𝓞 K)} (h : b ∣ a) :
    b * firstFactor K a b = a := by
  rw [firstFactor, dif_pos h]
  exact (Classical.choose_spec h).symm

/-- 按尾部乘积分组，枚举所有长度为 k、乘积为 a 的有序理想列表。 -/
def orderedFactors : ℕ → Ideal (𝓞 K) → Finset (List (Ideal (𝓞 K)))
  | 0, a => if a = ⊤ then {[]} else ∅
  | k + 1, a => ((idealDivisors K a).sigma (fun b => orderedFactors k b)).image
      (fun t => firstFactor K a t.1 :: t.2)

private theorem ordered_divisor_ne_zero {a b : Ideal (𝓞 K)} (h : b ∈ idealDivisors K a) :
    b ≠ 0 := (Finset.mem_filter.mp h).2.1

theorem mem_orderedFactors (k : ℕ) {a : Ideal (𝓞 K)} (ha : a ≠ 0) (l : List (Ideal (𝓞 K))) :
    l ∈ orderedFactors K k a ↔ l.length = k ∧ l.prod = a := by
  induction k generalizing a l with
  | zero =>
    by_cases h : a = ⊤ <;> cases l <;> simp [orderedFactors, h, Ideal.one_eq_top, Ne.symm]
  | succ k ih =>
    rw [orderedFactors, Finset.mem_image]
    constructor
    · rintro ⟨⟨b,t⟩, h, rfl⟩
      obtain ⟨hb, ht⟩ := Finset.mem_sigma.mp h
      obtain ⟨hlen, hprod⟩ := (ih (ordered_divisor_ne_zero K hb) t).mp ht
      exact ⟨congrArg Nat.succ hlen, by
        rw [List.prod_cons, hprod, mul_comm, firstFactor_spec K ((mem_idealDivisors K ha).mp hb)]⟩
    · cases l with
      | nil => simp
      | cons c t =>
        rintro ⟨hlen, hprod⟩
        rw [List.prod_cons, mul_comm] at hprod
        have hd : t.prod ∣ a := ⟨c, hprod.symm⟩
        have hb := (mem_idealDivisors K ha).mpr hd
        have hn := ordered_divisor_ne_zero K hb
        refine ⟨⟨t.prod,t⟩, Finset.mem_sigma.mpr ⟨hb, (ih hn t).mpr ⟨Nat.succ.inj hlen, rfl⟩⟩, ?_⟩
        exact congrArg (fun x => x :: t) (mul_left_cancel₀ hn ((firstFactor_spec K hd).trans hprod.symm))

theorem orderedFactors_card_succ (k : ℕ) (a : Ideal (𝓞 K)) :
    (orderedFactors K (k+1) a).card = ∑ b ∈ idealDivisors K a, (orderedFactors K k b).card := by
  rw [orderedFactors, ← Finset.card_sigma, Finset.card_image_iff]
  rintro ⟨b,t⟩ ht ⟨c,u⟩ hu he
  obtain ⟨hb,ht'⟩ := Finset.mem_sigma.mp ht
  obtain ⟨hc,hu'⟩ := Finset.mem_sigma.mp hu
  have htb := ((mem_orderedFactors K k (ordered_divisor_ne_zero K hb) t).mp ht').2
  have huc := ((mem_orderedFactors K k (ordered_divisor_ne_zero K hc) u).mp hu').2
  have et : t = u := (List.cons.inj he).2
  exact Sigma.ext (htb.symm.trans ((congrArg List.prod et).trans huc)) (heq_of_eq et)

/-- 论文第 73 行。k = 0 时仅单位理想有一种分解，即空列表。 -/
theorem orderedFactors_card (k : ℕ) {a : Ideal (𝓞 K)} (ha : a ≠ 0) :
    ((orderedFactors K k a).card : ℝ) = divisorK K k a := by
  induction k generalizing a with
  | zero =>
    by_cases h : a = ⊤
    · subst a
      simp [orderedFactors]
    · simp [orderedFactors, h, divisorK_at_zero K ha h]
  | succ k ih =>
    rw [orderedFactors_card_succ, Nat.cast_sum, ← divisorK_convolution K k a ha]
    exact Finset.sum_congr rfl fun _ hb => ih (ordered_divisor_ne_zero K hb)

end RayClassHeckeMoment
