import RayClassHeckeMoment.RayProjectionAux

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K] (q d : Ideal (𝓞 K))

/-- 用中国剩余定理在 d 处指定余数 1，在 q 的其余素因子处指定非负指数。 -/
private theorem projection_adjust_nat (hdq : d ∣ q) (hq : q ≠ 0)
    (n : HeightSpectrum K → ℕ) (hn : ∀ p : HeightSpectrum K, p.asIdeal ∣ d → n p = 0) :
    ∃ P : FI K, P ∈ Pq K d ∧ ∀ p : HeightSpectrum K, p.asIdeal ∣ q →
      FractionalIdeal.count K p P.val = (n p : ℤ) := by
  by_cases hS : ∃ p : HeightSpectrum K, p.asIdeal ∣ q
  case neg => exact ⟨1, (Pq K d).one_mem, fun p hp => (hS ⟨p,hp⟩).elim⟩
  obtain ⟨p₀,hp₀⟩ := hS
  let s := (show {p : HeightSpectrum K | p.asIdeal ∣ q}.Finite from Ideal.finite_factors hq).toFinset
  have hs (p : HeightSpectrum K) : p ∈ s ↔ p.asIdeal ∣ q := Set.Finite.mem_toFinset _
  obtain ⟨b,_,hb⟩ := exists_element_pow_notMem K q hq n
  let c := fun p : HeightSpectrum K => if p.asIdeal ∣ d then (1 : 𝓞 K) else b
  let e := fun p : HeightSpectrum K => n p + 1 + multIn K d p.asIdeal
  obtain ⟨a,ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s)
    (fun p => p.asIdeal) e (fun p _ => p.prime)
    (fun _ _ _ _ hne he => hne (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective he))
    (fun p => c p.val)
  have hval (p : HeightSpectrum K) (hp : p.asIdeal ∣ q) :
      a ∈ p.asIdeal ^ n p ∧ a ∉ p.asIdeal ^ (n p + 1) := by
    have hc : c p ∈ p.asIdeal ^ n p ∧ c p ∉ p.asIdeal ^ (n p + 1) := by
      by_cases hd : p.asIdeal ∣ d
      · rw [hn p hd, show c p = 1 from if_pos hd, pow_zero, Ideal.one_eq_top, zero_add, pow_one]
        exact ⟨Submodule.mem_top, fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
      · rw [show c p = b from if_neg hd]
        exact hb p hp
    have hx : a - c p ∈ p.asIdeal ^ (n p + 1) :=
      Ideal.pow_le_pow_right (Nat.le_add_right _ _) (ha p ((hs p).mpr hp))
    constructor
    · have hy : a - c p ∈ p.asIdeal ^ n p := Ideal.pow_le_pow_right (Nat.le_succ _) hx
      simpa only [sub_add_cancel] using Ideal.add_mem _ hy hc.1
    · intro h
      exact hc.2 (by simpa only [sub_sub_cancel] using Ideal.sub_mem _ h hx)
  have ha0 : a ≠ 0 := fun h => (hval p₀ hp₀).2 (h.symm ▸ Submodule.zero_mem _)
  have hK : algebraMap (𝓞 K) K a ≠ 0 := fun h => ha0 (IsFractionRing.injective (𝓞 K) K
    (by rw [h,map_zero]))
  let u := Units.mk0 (algebraMap (𝓞 K) K a) hK
  refine ⟨principalUnit K u, ⟨u,?_,rfl⟩, fun p hp =>
    count_principalUnit_eq_of_mem_pow_notMem_pow_succ K p a u rfl _ (hval p hp).1 (hval p hp).2⟩
  intro p hp
  have hpq := dvd_trans hp hdq
  have hx : a - c p ∈ p.asIdeal ^ multIn K d p.asIdeal :=
    Ideal.pow_le_pow_right (Nat.le_add_left _ _) (ha p ((hs p).mpr hpq))
  rw [show c p = 1 from if_pos hp] at hx
  change p.valuation K (algebraMap (𝓞 K) K a) = 1 ∧
    p.valuation K (algebraMap (𝓞 K) K a - 1) ≤ _
  constructor
  · apply p.valuation_eq_one_iff_notMem.mpr
    simpa only [hn p hp, zero_add, pow_one] using (hval p hpq).2
  · rw [← map_one (algebraMap (𝓞 K) K), ← map_sub,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
    exact hx

/-- 取两个主理想的商，允许待调整的指数为负数。 -/
private theorem projection_adjust (hdq : d ∣ q) (hq : q ≠ 0) (x : Ifrac K d) :
    ∃ P : FI K, P ∈ Pq K d ∧ P⁻¹ * x.val ∈ Ifrac K q := by
  let v := fun p : HeightSpectrum K => FractionalIdeal.count K p x.val.val
  have hv (p : HeightSpectrum K) (hp : p.asIdeal ∣ d) : v p = 0 := x.property p hp
  obtain ⟨A,hA,hcA⟩ := projection_adjust_nat K q d hdq hq (fun p => (v p).toNat)
    (fun p hp => by simp [hv p hp])
  obtain ⟨B,hB,hcB⟩ := projection_adjust_nat K q d hdq hq (fun p => (-v p).toNat)
    (fun p hp => by simp [hv p hp])
  refine ⟨A * B⁻¹, (Pq K d).mul_mem hA ((Pq K d).inv_mem hB), ?_⟩
  intro p hp
  have hc : FractionalIdeal.count K p (A * B⁻¹).val = v p := by
    rw [Units.val_mul, FractionalIdeal.count_mul K p (units_val_ne_zero K A) (units_val_ne_zero K B⁻¹),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hcA p hp, hcB p hp, ← sub_eq_add_neg]
    exact Int.toNat_sub_toNat_neg _
  rw [Units.val_mul, FractionalIdeal.count_mul K p (units_val_ne_zero K (A * B⁻¹)⁻¹)
    (units_val_ne_zero K x.val), Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hc]
  exact neg_add_cancel _

theorem rayProjectionStd_surjective (hdq : d ∣ q) (hq : q ≠ 0) :
    Function.Surjective (rayProjectionStd K q d hdq) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨P,hP,h⟩ := projection_adjust K q d hdq hq x
  refine ⟨QuotientGroup.mk (⟨P⁻¹ * x.val, h⟩ : Ifrac K q), ?_⟩
  rw [rayProjectionStd_mk K q d hdq hq, QuotientGroup.eq]
  change (P⁻¹ * x.val)⁻¹ * x.val ∈ Pq K d
  rwa [mul_inv_rev, inv_inv, mul_comm x.val⁻¹ P, mul_assoc, inv_mul_cancel, mul_one]

theorem induceStd_injective (hdq : d ∣ q) (hq : q ≠ 0) :
    Function.Injective (induceStd K q d hdq) := by
  intro ψ ψ' h
  apply MonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := rayProjectionStd_surjective K q d hdq hq y
  exact DFunLike.congr_fun h x

theorem induceStd_ne_one (hdq : d ∣ q) (hq : q ≠ 0) (ψ : RayCharStd K d) (hψ : ψ ≠ 1) :
    induceStd K q d hdq ψ ≠ 1 := by
  intro h
  exact hψ (induceStd_injective K q d hdq hq (show induceStd K q d hdq ψ = induceStd K q d hdq 1 from h))

end RayClassHeckeMoment
