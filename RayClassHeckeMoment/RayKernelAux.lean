import RayClassHeckeMoment.RayProjection

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

/-- 素理想幂整除非零理想的判据。 -/
private theorem rk_pow_iff (p : HeightSpectrum K) (a : Ideal (𝓞 K)) (ha : a ≠ 0) (n : ℕ) :
    p.asIdeal ^ n ∣ a ↔ n ≤ multIn K a p.asIdeal := by
  constructor
  · rintro ⟨c,rfl⟩
    have hc := (mul_ne_zero_iff.mp ha).2
    simp only [multIn, idealFactors_mul K (pow_ne_zero _ p.prime.ne_zero) hc,
      idealFactors_prime_pow K p.prime, Multiset.count_add, Multiset.count_nsmul,
      Multiset.count_singleton_self, mul_one, Nat.le_add_right]
  · intro hn
    by_cases h : n = 0
    · simp [h]
    have hmem : p.asIdeal ∈ primeDivs K a :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Nat.pos_of_ne_zero h).trans_le hn))
    refine (pow_dvd_pow _ hn).trans ?_
    exact (Finset.dvd_prod_of_mem (fun P => P ^ multIn K a P) hmem).trans
      (dvd_of_eq (prod_primeDivs_pow_multIn a ha).symm)

theorem ray_multIn_mono (p : HeightSpectrum K) {a q : Ideal (𝓞 K)} (hq : q ≠ 0) (ha : a ∣ q) :
    multIn K a p.asIdeal ≤ multIn K q p.asIdeal := by
  have ha0 : a ≠ 0 := fun h => hq (zero_dvd_iff.mp (h ▸ ha))
  exact (rk_pow_iff K p q hq _).mp (((rk_pow_iff K p a ha0 _).mpr le_rfl).trans ha)

theorem ray_multIn_sup (p : HeightSpectrum K) {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (hb : b ≠ 0) :
    multIn K (a ⊔ b) p.asIdeal = min (multIn K a p.asIdeal) (multIn K b p.asIdeal) := by
  have h : a ⊔ b ≠ 0 := fun e => ha (bot_unique (le_sup_left.trans (le_of_eq e)))
  refine le_antisymm (le_min (ray_multIn_mono K p ha (Ideal.dvd_iff_le.mpr le_sup_left))
    (ray_multIn_mono K p hb (Ideal.dvd_iff_le.mpr le_sup_right))) ?_
  rw [← rk_pow_iff K p _ h, Ideal.dvd_iff_le, sup_le_iff, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le,
    rk_pow_iff K p _ ha, rk_pow_iff K p _ hb]
  exact ⟨min_le_left _ _, min_le_right _ _⟩

/-- 在各个素位给定局部单位，用中国剩余定理同时逼近，并保持 q 处是单位。 -/
theorem ray_approx_units (q : Ideal (𝓞 K)) (hq : q ≠ 0) (t : HeightSpectrum K → K)
    (ht : ∀ p : HeightSpectrum K, p.asIdeal ∣ q → p.valuation K (t p) = 1) :
    ∃ y : Kˣ, y ∈ KS K q ∧ ∀ p : HeightSpectrum K, p.asIdeal ∣ q →
      p.valuation K ((y : K) - t p) ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := by
  by_cases hs : ∃ p : HeightSpectrum K, p.asIdeal ∣ q
  case neg => exact ⟨1, (KS K q).one_mem, fun p hp => (hs ⟨p,hp⟩).elim⟩
  obtain ⟨p₀,hp₀⟩ := hs
  let s := (show {p : HeightSpectrum K | p.asIdeal ∣ q}.Finite from Ideal.finite_factors hq).toFinset
  have hm (p : HeightSpectrum K) : p ∈ s ↔ p.asIdeal ∣ q := Set.Finite.mem_toFinset _
  choose c hc using fun p : ↥s => exists_intValuation_sub_le_of_valuation_eq_one K p.val
    (multIn K q p.val.asIdeal) (t p.val) (ht _ ((hm _).mp p.property))
  obtain ⟨y,hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun p => p.asIdeal)
    (fun p => multIn K q p.asIdeal) (fun p _ => p.prime)
    (fun _ _ _ _ hne he => hne (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective he)) c
  let Y := algebraMap (𝓞 K) K y
  have hval (p : HeightSpectrum K) (hp : p.asIdeal ∣ q) :
      p.valuation K (Y - t p) ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := by
    let i : ↥s := ⟨p,(hm p).mpr hp⟩
    have h0 : p.valuation K (Y - algebraMap (𝓞 K) K (c i)) ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := by
      unfold Y
      rw [← map_sub, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact hy p i.property
    rw [show Y - t p = (Y - algebraMap (𝓞 K) K (c i)) - (t p - algebraMap (𝓞 K) K (c i)) by ring]
    exact (p.valuation K).map_sub_le h0 (hc i)
  have hu (p : HeightSpectrum K) (hp : p.asIdeal ∣ q) : p.valuation K Y = 1 := by
    refine ((p.valuation K).map_eq_of_sub_lt (x := t p) (y := Y) ?_).trans (ht p hp)
    rw [ht p hp]
    have hpos := Nat.pos_of_ne_zero (multIn_ne_zero_of_dvd K q hq p hp)
    exact (hval p hp).trans_lt (show WithZero.exp (-(multIn K q p.asIdeal : ℤ)) < WithZero.exp (0 : ℤ)
      from WithZero.exp_lt_exp.mpr (by omega))
  have hY : Y ≠ 0 := by
    intro h
    have ht0 := hu p₀ hp₀
    rw [h, map_zero] at ht0
    exact zero_ne_one ht0
  exact ⟨Units.mk0 Y hY, hu, hval⟩

end RayClassHeckeMoment
