import RayClassHeckeMoment.MixedBasic
import RayClassHeckeMoment.RayProjection

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K] (q d : Ideal (𝓞 K))

def extraPrimes := primeDivs K q \ primeDivs K d
abbrev sieveIdeal (s : Finset (Ideal (𝓞 K))) := radProd K s

variable {s : Finset (Ideal (𝓞 K))}

theorem sieve_prime (hs : s ∈ (extraPrimes K q d).powerset) (p : Ideal (𝓞 K)) (hp : p ∈ s) :
    Prime p := UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hs hp)).1)

theorem sieveIdeal_ne_zero (hs : s ∈ (extraPrimes K q d).powerset) : sieveIdeal K s ≠ 0 :=
  radProd_ne_zero K (fun p hp => (sieve_prime K q d hs p hp).ne_zero)

theorem sieveIdeal_dvd_iff (hs : s ∈ (extraPrimes K q d).powerset) (a : Ideal (𝓞 K)) :
    sieveIdeal K s ∣ a ↔ ∀ p ∈ s, p ∣ a :=
  radProd_dvd_iff K (fun p hp => (Ideal.prime_iff_isPrime (sieve_prime K q d hs p hp).ne_zero).mp
    (sieve_prime K q d hs p hp)) (fun p hp => (sieve_prime K q d hs p hp).ne_zero) a

theorem sieveIdeal_coprime (hd : d ≠ 0) (hs : s ∈ (extraPrimes K q d).powerset) :
    IsCoprime (sieveIdeal K s) d := by
  refine IsCoprime.prod_left fun p hp => ?_
  have hp' := sieve_prime K q d hs p hp
  have hi := (Ideal.prime_iff_isPrime hp'.ne_zero).mp hp'
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply (hi.isMaximal hp'.ne_zero).out.2
  refine lt_of_le_not_ge le_sup_left fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hs hp)).2 ?_
  exact mem_primeDivs_of_dvd K hd (v := ⟨p,hi,hp'.ne_zero⟩) (Ideal.dvd_iff_le.mpr (le_sup_right.trans h))

theorem sieveIdeal_mul_dvd (hdq : d ∣ q) (hq : q ≠ 0) (hs : s ∈ (extraPrimes K q d).powerset) :
    sieveIdeal K s * d ∣ q := by
  have hd : d ≠ 0 := fun e => hq (zero_dvd_iff.mp (e ▸ hdq))
  exact (sieveIdeal_coprime K q d hd hs).mul_dvd ((sieveIdeal_dvd_iff K q d hs q).mpr
    (fun p hp => primeDivs_dvd K (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hs hp)).1)) hdq

private theorem extra_indicator (a : Ideal (𝓞 K)) :
    (∑ s ∈ (extraPrimes K q d).powerset, if sieveIdeal K s ∣ a then (-1 : ℂ)^s.card else 0) =
      if ∀ p ∈ extraPrimes K q d, ¬ p ∣ a then 1 else 0 := by
  let A := (extraPrimes K q d).filter (fun p => p ∣ a)
  have hA : A ⊆ extraPrimes K q d := Finset.filter_subset _ _
  have h0 : A = ∅ ↔ ∀ p ∈ extraPrimes K q d, ¬ p ∣ a := by simp [A, Finset.ext_iff]
  have H := congrArg Complex.ofReal (sum_mobiusSign_filter _ A hA)
  simp only [Complex.ofReal_sum, mobiusSign, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    apply_ite Complex.ofReal, Complex.ofReal_zero, h0, Finset.sum_filter] at H
  refine Eq.trans (Finset.sum_congr rfl (fun s hs => ?_)) H
  have he : sieveIdeal K s ∣ a ↔ s ⊆ A := by
    rw [sieveIdeal_dvd_iff K q d hs]
    exact ⟨fun h p hp => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hs hp, h p hp⟩,
      fun h p hp => (Finset.mem_filter.mp (h hp)).2⟩
  simp only [he]

theorem inducedWeight_sieve (hq : q ≠ 0) (ψ : RayCharStd K d) (a : Ideal (𝓞 K)) (ha : a ≠ 0) :
    inducedWeight K q d ψ a = (∑ s ∈ (extraPrimes K q d).powerset,
      if sieveIdeal K s ∣ a then (-1 : ℂ)^s.card else 0) * pinnedWStd K d ψ a := by
  rw [extra_indicator, inducedWeight]
  by_cases hc : IsCoprime a d
  · have he : IsCoprime a q ↔ ∀ p ∈ extraPrimes K q d, ¬ p ∣ a := by
      have hf (b : Ideal (𝓞 K)) (h : IsCoprime a b) (p : Ideal (𝓞 K)) (hp : p ∈ primeDivs K b) : ¬ p ∣ a :=
        fun hpa => (UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp)).not_unit
          (h.isRelPrime hpa (primeDivs_dvd K hp))
      refine ⟨fun h p hp => hf q h p (Finset.mem_sdiff.mp hp).1, fun h => ?_⟩
      apply isCoprime_of_isCoprimeTo q a ha
      rw [← unitToFrac_eq a ha]
      apply (primeDivs_not_dvd_iff_isCoprimeTo K q a hq ha).mp
      intro p hp
      by_cases hpd : p ∈ primeDivs K d
      · exact hf d hc p hpd
      · exact h p (Finset.mem_sdiff.mpr ⟨hp,hpd⟩)
    simp [he, ite_mul]
  · have hw : pinnedWStd K d ψ a = 0 := by
      unfold pinnedWStd
      apply dif_neg
      rintro ⟨ha',hc'⟩
      change IsCoprimeTo K d (unitToFrac a ha') at hc'
      rw [unitToFrac_eq] at hc'
      exact hc (isCoprime_of_isCoprimeTo d a ha' hc')
    simp [hw]

end RayClassHeckeMoment
