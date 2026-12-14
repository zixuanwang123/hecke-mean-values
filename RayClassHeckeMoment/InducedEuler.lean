import RayClassHeckeMoment.InducedSieve

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

/-- 用乘以 b 的双射把截断点改为 N / Nb。 -/
theorem Pchi_dvd_pinned (d : Ideal (𝓞 K)) (ψ : RayCharStd K d) (b : Ideal (𝓞 K))
    (hb : b ≠ 0) (N : ℕ) :
    (∑ a ∈ (idealsUpTo K N).filter (fun a => b ∣ a), pinnedWStd K d ψ a / (Ideal.absNorm a : ℂ)) =
    pinnedWStd K d ψ b / (Ideal.absNorm b : ℂ) * Pchi K (pinnedWStd K d ψ) (N / Ideal.absNorm b) := by
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hb)
  rw [Pchi, Finset.mul_sum, eq_comm]
  refine Finset.sum_bij (fun a _ => b*a) ?_ (fun _ _ _ _ h => mul_left_cancel₀ hb h) ?_ ?_
  · intro a ha
    obtain ⟨ha0, hN⟩ := (mem_idealsUpTo K).mp ha
    refine Finset.mem_filter.mpr ⟨(mem_idealsUpTo K).mpr ⟨mul_ne_zero hb ha0, ?_⟩, dvd_mul_right _ _⟩
    rw [map_mul, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hn).mp hN
  · intro a ha
    obtain ⟨h, c, rfl⟩ := Finset.mem_filter.mp ha
    obtain ⟨h0,hN⟩ := (mem_idealsUpTo K).mp h
    refine ⟨c, (mem_idealsUpTo K).mpr ⟨(mul_ne_zero_iff.mp h0).2, ?_⟩,rfl⟩
    rw [map_mul, Nat.mul_comm] at hN
    exact (Nat.le_div_iff_mul_le hn).mpr hN
  · intro a ha
    rw [pinnedWStd_mul K d ψ b a hb ((mem_idealsUpTo K).mp ha).1,
      map_mul, Nat.cast_mul, div_mul_div_comm]

/-- 论文第 615–626 行。额外素理想的子集枚举所有平方自由除子。 -/
theorem Pchi_inducedWeight (q d : Ideal (𝓞 K)) (_hdq : d ∣ q) (hq : q ≠ 0)
    (ψ : RayCharStd K d) (N : ℕ) :
    Pchi K (inducedWeight K q d ψ) N =
      ∑ s ∈ (extraPrimes K q d).powerset, (-1:ℂ)^s.card * pinnedWStd K d ψ (sieveIdeal K s) /
        (Ideal.absNorm (sieveIdeal K s) : ℂ) * Pchi K (pinnedWStd K d ψ) (N / Ideal.absNorm (sieveIdeal K s)) := by
  let f (a : Ideal (𝓞 K)) (s : Finset (Ideal (𝓞 K))) : ℂ :=
    if sieveIdeal K s ∣ a then (-1:ℂ)^s.card * (pinnedWStd K d ψ a / (Ideal.absNorm a : ℂ)) else 0
  calc
    _ = ∑ a ∈ idealsUpTo K N, ∑ s ∈ (extraPrimes K q d).powerset, f a s := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [inducedWeight_sieve K q d hq ψ a ((mem_idealsUpTo K).mp ha).1,
        Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold f
      split_ifs <;> simp [mul_div_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      unfold f
      rw [← Finset.sum_filter, ← Finset.mul_sum, Pchi_dvd_pinned K d ψ _ (sieveIdeal_ne_zero K q d hs)]
      ring

variable [IsTotallyComplex K]

/-- 论文第 628–633 行。非主特征在 1 处的收敛按范数截断取极限。 -/
theorem LK_inducedWeight (hfin : Module.finrank ℚ K = 2) (q d : Ideal (𝓞 K))
    (hdq : d ∣ q) (hq : q ≠ 0) (ψ : RayCharStd K d) (hψ : ψ ≠ 1) :
    LK K (inducedWeight K q d ψ) =
      ∑ s ∈ (extraPrimes K q d).powerset, (-1:ℂ)^s.card * pinnedWStd K d ψ (sieveIdeal K s) /
        (Ideal.absNorm (sieveIdeal K s) : ℂ) * LK K (pinnedWStd K d ψ) := by
  have hd : d ≠ 0 := fun h => hq (zero_dvd_iff.mp (h ▸ hdq))
  have hL := moduleEGap (K := K) hfin q hq _ (induceStd_ne_one K q d hdq hq ψ hψ)
  have hw : pinnedWStd K q (induceStd K q d hdq ψ) = inducedWeight K q d ψ :=
    funext (pinnedWStd_induceStd K q d hdq hq ψ)
  rw [hw] at hL
  simp_rw [Pchi_inducedWeight K q d hdq hq ψ] at hL
  refine tendsto_nhds_unique hL (tendsto_finsetSum _ fun s hs => ?_)
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (sieveIdeal_ne_zero K q d hs))
  have ht : Tendsto (fun N : ℕ => N / Ideal.absNorm (sieveIdeal K s)) atTop atTop := by
    rw [tendsto_atTop]
    exact fun n => (eventually_ge_atTop (n * Ideal.absNorm (sieveIdeal K s))).mono
      (fun _ h => (Nat.le_div_iff_mul_le hn).mpr h)
  exact ((moduleEGap (K := K) hfin d hd ψ hψ).comp ht).const_mul _

/-- 论文第 636 行。两条有限容斥公式相减得到诱导尾项。 -/
theorem LK_sub_Pchi_inducedWeight (hfin : Module.finrank ℚ K = 2) (q d : Ideal (𝓞 K))
    (hdq : d ∣ q) (hq : q ≠ 0) (ψ : RayCharStd K d) (hψ : ψ ≠ 1) (N : ℕ) :
    LK K (inducedWeight K q d ψ) - Pchi K (inducedWeight K q d ψ) N =
      ∑ s ∈ (extraPrimes K q d).powerset, (-1:ℂ)^s.card * pinnedWStd K d ψ (sieveIdeal K s) /
        (Ideal.absNorm (sieveIdeal K s) : ℂ) * (LK K (pinnedWStd K d ψ) -
          Pchi K (pinnedWStd K d ψ) (N / Ideal.absNorm (sieveIdeal K s))) := by
  rw [LK_inducedWeight K hfin q d hdq hq ψ hψ, Pchi_inducedWeight K q d hdq hq ψ N,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

end RayClassHeckeMoment
