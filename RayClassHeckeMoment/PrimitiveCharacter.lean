import RayClassHeckeMoment.RayConductor
import RayClassHeckeMoment.RayKernel
open NumberField
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K)) (hq : q ≠ 0)
include hq

/-- Keune 13.24：两个可诱导模的最大公因理想也是可诱导模。 -/
theorem rayFactors_gcd (χ : RayCharStd K q) {a b : Ideal (𝓞 K)}
    (ha : RayFactors K q χ a) (hb : RayFactors K q χ b) : RayFactors K q χ (a ⊔ b) := by
  have hd : (a ⊔ b) ∣ q := Ideal.dvd_iff_le.mpr (le_sup_of_le_left (Ideal.dvd_iff_le.mp ha.choose))
  exact (rayFactors_iff_ker K q _ hq hd χ).mpr ((rayKernel_sup K q a b hq ha.choose hb.choose).trans
    (sup_le ((rayFactors_iff_ker K q a hq ha.choose χ).mp ha) ((rayFactors_iff_ker K q b hq hb.choose χ).mp hb)))

theorem rayFactors_conductor (χ : RayCharStd K q) : RayFactors K q χ (rayConductor K q χ) :=
  rayConductor_mem_of_sup K q hq χ (fun _ _ => rayFactors_gcd K q hq χ)

theorem conductor_dvd_level (χ : RayCharStd K q) : rayConductor K q χ ∣ q :=
  rayConductor_dvd K q χ (rayFactors_self K q hq χ)

theorem rayFactors_iff_dvd (χ : RayCharStd K q) {d : Ideal (𝓞 K)} (hd : d ∣ q) :
    RayFactors K q χ d ↔ rayConductor K q χ ∣ d :=
  ⟨rayConductor_dvd K q χ, fun h => rayFactors_mono K q hq χ (rayFactors_conductor K q hq χ) h hd⟩

theorem rayPrimitive_iff (χ : RayCharStd K q) : RayPrimitive K q χ ↔
    ∀ d, RayFactors K q χ d → d = q := by
  constructor
  · intro hp d hd
    have hf := rayConductor_dvd K q χ hd
    rw [show rayConductor K q χ = q from hp] at hf
    exact le_antisymm (Ideal.dvd_iff_le.mp hf) (Ideal.dvd_iff_le.mp hd.choose)
  · exact fun h => h _ (rayFactors_conductor K q hq χ)

theorem primitive_source_iff (d : Ideal (𝓞 K)) (hd : d ∣ q) (ψ : RayCharStd K d) :
    RayPrimitive K d ψ ↔ rayConductor K q (induceStd K q d hd ψ) = d := by
  have hd0 : d ≠ 0 := fun h => hq (zero_dvd_iff.mp (h ▸ hd))
  let χ := induceStd K q d hd ψ
  have hf : rayConductor K q χ ∣ d := rayConductor_dvd K q χ ⟨hd,ψ,rfl⟩
  rw [rayPrimitive_iff K d hd0]
  constructor
  · intro hp
    obtain ⟨_,φ,hφ⟩ := rayFactors_conductor K q hq χ
    refine hp _ ⟨hf,φ,induceStd_injective K q d hd hq ?_⟩
    exact (induceStd_trans K q d _ hq hd hf φ).trans hφ
  · rintro h a ⟨ha,φ,rfl⟩
    have hx := rayConductor_dvd K q _ (d := a)
      (show RayFactors K q (induceStd K q d hd (induceStd K d a ha φ)) a from
        ⟨ha.trans hd,φ,(induceStd_trans K q d a hq hd ha φ).symm⟩)
    rw [h] at hx
    exact le_antisymm (Ideal.dvd_iff_le.mp hx) (Ideal.dvd_iff_le.mp ha)

theorem unique_primitive_source (χ : RayCharStd K q) :
    ∃! ψ : RayCharStd K (rayConductor K q χ), RayPrimitive K _ ψ ∧
      induceStd K q _ (conductor_dvd_level K q hq χ) ψ = χ := by
  obtain ⟨h,ψ,e⟩ := rayFactors_conductor K q hq χ
  refine ⟨ψ,⟨(primitive_source_iff K q hq _ h ψ).mpr (by rw [e]),e⟩,?_⟩
  exact fun φ hφ => induceStd_injective K q _ h hq (hφ.2.trans e.symm)

theorem rayConductor_one : rayConductor K q 1 = 1 := by
  have hf : RayFactors K q 1 1 := ⟨one_dvd _,1,by ext; simp [induceStd]⟩
  exact (Ideal.isUnit_iff.mp (isUnit_of_dvd_one (rayConductor_dvd K q 1 hf))).trans Ideal.one_eq_top.symm

end RayClassHeckeMoment
