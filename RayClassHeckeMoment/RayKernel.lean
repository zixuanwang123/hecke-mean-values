import RayClassHeckeMoment.RayKernelAux

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

/-- Keune 13.19 的有限素位分解。两个因子均保持为 q 处的单位。 -/
theorem ray_unit_split (q a b : Ideal (𝓞 K)) (hq : q ≠ 0) (ha : a ∣ q) (hb : b ∣ q)
    (x : Kˣ) (hx : x ∈ KS K q) (hu : x ∈ Uq K (a ⊔ b)) :
    ∃ y : Kˣ, y ∈ KS K q ∧ y ∈ Uq K a ∧ x / y ∈ Uq K b := by
  have ha0 : a ≠ 0 := fun e => hq (zero_dvd_iff.mp (e ▸ ha))
  have hb0 : b ≠ 0 := fun e => hq (zero_dvd_iff.mp (e ▸ hb))
  let t := fun p : HeightSpectrum K => if multIn K a p.asIdeal ≤ multIn K b p.asIdeal then (x : K) else 1
  have ht (p : HeightSpectrum K) (hp : p.asIdeal ∣ q) : p.valuation K (t p) = 1 := by
    unfold t
    split_ifs
    · exact hx p hp
    · exact map_one _
  obtain ⟨y,hy,he⟩ := ray_approx_units K q hq t ht
  have hcommon (p : HeightSpectrum K) (hpa : p.asIdeal ∣ a) (hpb : p.asIdeal ∣ b) :
      p.valuation K ((x : K) - 1) ≤ WithZero.exp (-((min (multIn K a p.asIdeal) (multIn K b p.asIdeal) : ℕ) : ℤ)) := by
    rw [← ray_multIn_sup K p ha0 hb0]
    exact (hu p (Ideal.dvd_iff_le.mpr (sup_le (Ideal.dvd_iff_le.mp hpa) (Ideal.dvd_iff_le.mp hpb)))).2
  refine ⟨y,hy,?_,?_⟩
  · intro p hp
    have hpq := dvd_trans hp ha
    refine ⟨hy p hpq, ?_⟩
    have hy' := (he p hpq).trans (WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr
      (ray_multIn_mono K p hq ha))))
    unfold t at hy'
    split_ifs at hy' with h
    · have hpB : p.asIdeal ∣ b := by
        have hpos := (Nat.pos_of_ne_zero (multIn_ne_zero_of_dvd K a ha0 p hp)).trans_le h
        exact UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.count_pos.mp hpos)
      have h0 := hcommon p hp hpB
      rw [min_eq_left h] at h0
      rw [show (y : K) - 1 = ((y : K) - x) + ((x : K) - 1) by ring]
      exact ((p.valuation K).map_add _ _).trans (max_le hy' h0)
    · exact hy'
  · intro p hp
    have hpq := dvd_trans hp hb
    have hy' := (he p hpq).trans (WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr
      (ray_multIn_mono K p hq hb))))
    refine ⟨(KS K q).div_mem hx hy p hpq, ?_⟩
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv,
      div_sub_one y.ne_zero, map_div₀, hy p hpq, div_one]
    unfold t at hy'
    split_ifs at hy' with h
    · rw [(p.valuation K).map_sub_swap]
      exact hy'
    · have hpA : p.asIdeal ∣ a := by
        have hpos := (Nat.pos_of_ne_zero (multIn_ne_zero_of_dvd K b hb0 p hp)).trans_le (le_of_not_ge h)
        exact UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.count_pos.mp hpos)
      have h0 := hcommon p hpA hp
      rw [min_eq_right (le_of_not_ge h)] at h0
      rw [show (x : K) - y = ((x : K) - 1) - ((y : K) - 1) by ring]
      exact (p.valuation K).map_sub_le h0 hy'

private theorem rayKernel_mk (q d : Ideal (𝓞 K)) (hq : q ≠ 0) (hd : d ∣ q) (I : Ifrac K q) :
    QuotientGroup.mk I ∈ (rayProjectionStd K q d hd).ker ↔ I.val ∈ Pq K d := by
  erw [MonoidHom.mem_ker, rayProjectionStd_mk K q d hd hq I, QuotientGroup.eq_one_iff]
  rfl

private theorem sup_from_reps {G : Type*} [CommGroup G] (N : Subgroup G)
    (H A B : Subgroup (G ⧸ N))
    (split : ∀ g : G, QuotientGroup.mk g ∈ H → ∃ u v : G, QuotientGroup.mk u ∈ A ∧
      QuotientGroup.mk v ∈ B ∧ u * v = g) : H ≤ A ⊔ B := by
  intro z hz
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨u,v,hu,hv,rfl⟩ := split g hz
  exact Subgroup.mem_sup.mpr ⟨_, hu, _, hv, (QuotientGroup.mk_mul N u v).symm⟩

/-- Keune 13.20 的核包含关系，允许上层模 q 为任意公倍模。 -/
theorem rayKernel_sup (q a b : Ideal (𝓞 K)) (hq : q ≠ 0) (ha : a ∣ q) (hb : b ∣ q) :
    (rayProjectionStd K q (a ⊔ b) (Ideal.dvd_iff_le.mpr (le_sup_of_le_left (Ideal.dvd_iff_le.mp ha)))).ker ≤
      (rayProjectionStd K q a ha).ker ⊔ (rayProjectionStd K q b hb).ker := by
  refine sup_from_reps ((Pq K q).subgroupOf (Ifrac K q)) _ _ _ ?_
  intro I hz
  have hm := (rayKernel_mk K q (a ⊔ b) hq (Ideal.dvd_iff_le.mpr (le_sup_of_le_left (Ideal.dvd_iff_le.mp ha))) I).mp hz
  obtain ⟨x,hx,hI⟩ := hm
  have hxq := (principalUnit_mem_Ifrac_iff K q x).mp (hI.symm ▸ I.property)
  obtain ⟨y,hy,hya,hyb⟩ := ray_unit_split K q a b hq ha hb x hxq hx
  let A : Ifrac K q := ⟨principalUnit K y, (principalUnit_mem_Ifrac_iff K q y).mpr hy⟩
  let B : Ifrac K q := ⟨principalUnit K (x / y),
    (principalUnit_mem_Ifrac_iff K q _).mpr ((KS K q).div_mem hxq hy)⟩
  refine ⟨A, B, (rayKernel_mk K q a hq ha A).mpr ⟨y,hya,rfl⟩,
    (rayKernel_mk K q b hq hb B).mpr ⟨x / y,hyb,rfl⟩, ?_⟩
  apply Subtype.ext
  change principalUnit K y * principalUnit K (x / y) = I.val
  rw [← map_mul, mul_comm y, div_mul_cancel, hI]

end RayClassHeckeMoment
