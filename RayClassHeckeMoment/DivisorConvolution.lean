import RayClassHeckeMoment.DivisorBasic

open NumberField UniqueFactorizationMonoid
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

def idealDivisors (a : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  ((Ideal.finite_setOf_absNorm_le (S := 𝓞 K) (Ideal.absNorm a)).toFinset).filter
    (fun b => b ≠ 0 ∧ b ∣ a)

theorem mem_idealDivisors {a b : Ideal (𝓞 K)} (ha : a ≠ 0) :
    b ∈ idealDivisors K a ↔ b ∣ a := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2.2, fun h => ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, h⟩
  · rw [Set.Finite.mem_toFinset]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha))
      (Ideal.absNorm.map_dvd h)
  · rintro rfl
    exact ha (zero_dvd_iff.mp h)

theorem idealCoprime {a b : Ideal (𝓞 K)} (h : IsRelPrime a b) : IsCoprime a b :=
  Ideal.isCoprime_iff_sup_eq.mpr (Ideal.isUnit_iff.mp
    (h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right)))

theorem divisorSum_prime_pow (k : ℕ) {p : Ideal (𝓞 K)} (hp : Prime p) (j : ℕ) :
    ∑ b ∈ idealDivisors K (p ^ j), divisorK K k b = divisorK K (↑(k+1 : ℕ)) (p ^ j) := by
  rw [divisorK_prime_pow K _ hp, ← divisorLocal_sum, eq_comm]
  have hm := fun {b : Ideal (𝓞 K)} => mem_idealDivisors K (b := b) (pow_ne_zero j hp.ne_zero)
  refine Finset.sum_bij (fun i _ => p ^ i) (fun i hi => hm.mpr (pow_dvd_pow p (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) ?_ ?_ ?_
  · intro i _ l _ he
    have h := congrArg (fun a => multIn K a p) he
    simpa only [multIn, idealFactors_prime_pow K hp, Multiset.count_nsmul,
      Multiset.count_singleton_self, mul_one] using h
  · intro b hb
    obtain ⟨i, hi, he⟩ := (dvd_prime_pow hp j).mp (hm.mp hb)
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), (ideal_associated_eq K he).symm⟩
  · exact fun i _ => (divisorK_prime_pow K _ hp i).symm

theorem divisorSum_mul (z : ℝ) {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsRelPrime a b) :
    ∑ c ∈ idealDivisors K (a*b), divisorK K z c =
      (∑ x ∈ idealDivisors K a, divisorK K z x) * ∑ y ∈ idealDivisors K b, divisorK K z y := by
  have hx : ∀ t ∈ idealDivisors K a ×ˢ idealDivisors K b, t.1 ∣ a ∧ t.2 ∣ b := by
    simp only [Finset.mem_product, mem_idealDivisors K ha, mem_idealDivisors K hb]
    exact fun _ ht => ht
  have hc : ∀ {x y : Ideal (𝓞 K)}, x ∣ a → y ∣ b → IsRelPrime x y :=
    fun dx dy => (h.of_dvd_left dx).of_dvd_right dy
  rw [eq_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => t.1*t.2) (fun t ht => (mem_idealDivisors K (mul_ne_zero ha hb)).mpr
    (mul_dvd_mul (hx t ht).1 (hx t ht).2)) ?_ ?_ ?_
  · intro t ht u hu he
    change t.1*t.2 = u.1*u.2 at he
    obtain ⟨tx,ty⟩ := hx t ht
    obtain ⟨ux,uy⟩ := hx u hu
    have dx := (hc tx uy).dvd_of_dvd_mul_right (he ▸ dvd_mul_right t.1 t.2 : t.1 ∣ u.1*u.2)
    have du := (hc ux ty).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right u.1 u.2 : u.1 ∣ t.1*t.2)
    have e := le_antisymm (Ideal.dvd_iff_le.mp du) (Ideal.dvd_iff_le.mp dx)
    exact Prod.ext e (mul_left_cancel₀ (show u.1 ≠ 0 from fun hz => ha (zero_dvd_iff.mp (hz ▸ ux))) (by rwa [e] at he))
  · intro c hc'
    obtain ⟨x,y,dx,dy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ((mem_idealDivisors K (mul_ne_zero ha hb)).mp hc')
    exact ⟨(x,y), Finset.mem_product.mpr ⟨(mem_idealDivisors K ha).mpr dx, (mem_idealDivisors K hb).mpr dy⟩, rfl⟩
  · intro t ht
    obtain ⟨dx,dy⟩ := hx t ht
    exact (divisorK_mul K z (fun hz => ha (zero_dvd_iff.mp (hz ▸ dx)))
      (fun hz => hb (zero_dvd_iff.mp (hz ▸ dy))) (idealCoprime K (hc dx dy))).symm

theorem divisorK_convolution (k : ℕ) (a : Ideal (𝓞 K)) : a ≠ 0 →
    ∑ b ∈ idealDivisors K a, divisorK K k b = divisorK K (↑(k+1 : ℕ)) a := by
  induction a using induction_on_coprime with
  | h0 => exact fun h => (h rfl).elim
  | @h1 x h =>
    intro ha
    have hs : idealDivisors K x = {⊤} := by
      ext b
      rw [mem_idealDivisors K ha, Ideal.dvd_iff_le, Ideal.isUnit_iff.mp h, top_le_iff, Finset.mem_singleton]
    rw [hs, Finset.sum_singleton, Ideal.isUnit_iff.mp h, divisorK_top, divisorK_top]
  | hpr j hp => exact fun _ => divisorSum_prime_pow K k hp j
  | hcp h ih₁ ih₂ =>
    intro hab
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
    rw [divisorSum_mul K _ ha hb h, ih₁ ha, ih₂ hb, divisorK_mul K _ ha hb (idealCoprime K h)]

end RayClassHeckeMoment
