import RayClassHeckeMoment.RayProjection
import RayClassHeckeMoment.DivisorConvolution

open NumberField
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- Keune, Number Fields, §13.2. -/
def RayFactors (q : Ideal (𝓞 K)) (χ : RayCharStd K q) (d : Ideal (𝓞 K)) : Prop :=
  ∃ h : d ∣ q, ∃ ψ : RayCharStd K d, induceStd K q d h ψ = χ

theorem rayFactors_self (q : Ideal (𝓞 K)) (hq : q ≠ 0) (χ : RayCharStd K q) :
    RayFactors K q χ q := ⟨dvd_rfl, χ, induceStd_self K q hq χ⟩

private theorem factors_kernel {G H : Type*} [Group G] [Group H] (p : G →* H)
    (hp : Function.Surjective p) (χ : G →* ℂˣ) :
    (∃ ψ : H →* ℂˣ, ψ.comp p = χ) ↔ p.ker ≤ χ.ker := by
  constructor
  · rintro ⟨ψ,rfl⟩ x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · intro h
    refine ⟨p.liftOfSurjective hp ⟨χ,h⟩, MonoidHom.ext fun x => ?_⟩
    exact p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨χ,h⟩ x

theorem rayFactors_iff_ker (q d : Ideal (𝓞 K)) (hq : q ≠ 0) (hd : d ∣ q)
    (χ : RayCharStd K q) : RayFactors K q χ d ↔ (rayProjectionStd K q d hd).ker ≤ χ.ker := by
  rw [← factors_kernel _ (rayProjectionStd_surjective K q d hd hq)]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨hd,h⟩⟩

theorem induceStd_trans (q d a : Ideal (𝓞 K)) (hq : q ≠ 0) (hd : d ∣ q) (ha : a ∣ d)
    (ψ : RayCharStd K a) : induceStd K q d hd (induceStd K d a ha ψ) =
      induceStd K q a (ha.trans hd) ψ := by
  have hd0 : d ≠ 0 := fun h => hq (zero_dvd_iff.mp (h ▸ hd))
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  simp only [induceStd, MonoidHom.comp_apply, rayProjectionStd_mk K _ _ _ hq,
    rayProjectionStd_mk K _ _ _ hd0]

theorem rayFactors_mono (q : Ideal (𝓞 K)) (hq : q ≠ 0) (χ : RayCharStd K q)
    {a d : Ideal (𝓞 K)} (h : RayFactors K q χ a) (ha : a ∣ d) (hd : d ∣ q) :
    RayFactors K q χ d := by
  obtain ⟨_,ψ,rfl⟩ := h
  exact ⟨hd,induceStd K d a ha ψ,induceStd_trans K q d a hq hd ha ψ⟩

def rayConductor (q : Ideal (𝓞 K)) (χ : RayCharStd K q) : Ideal (𝓞 K) :=
  sSup {d | RayFactors K q χ d}

def RayPrimitive (q : Ideal (𝓞 K)) (χ : RayCharStd K q) : Prop := rayConductor K q χ = q

theorem rayConductor_dvd (q : Ideal (𝓞 K)) (χ : RayCharStd K q) {d : Ideal (𝓞 K)}
    (h : RayFactors K q χ d) : rayConductor K q χ ∣ d :=
  Ideal.dvd_iff_le.mpr (le_sSup h)

theorem rayConductor_mem_of_sup (q : Ideal (𝓞 K)) (hq : q ≠ 0) (χ : RayCharStd K q)
    (hjoin : ∀ a b, RayFactors K q χ a → RayFactors K q χ b → RayFactors K q χ (a ⊔ b)) :
    RayFactors K q χ (rayConductor K q χ) := by
  classical
  let s := (idealDivisors K q).filter (RayFactors K q χ)
  have hs (d) : d ∈ s ↔ RayFactors K q χ d := by
    rw [show s = _ from rfl, Finset.mem_filter, mem_idealDivisors K hq]
    exact ⟨And.right, fun h => ⟨h.choose,h⟩⟩
  obtain ⟨d,hd,hmax⟩ := Finset.exists_maximal (s := s) ⟨q,(hs q).mpr (rayFactors_self K q hq χ)⟩
  have h : rayConductor K q χ = d := by
    refine le_antisymm ?_ (le_sSup (s := {a | RayFactors K q χ a}) ((hs d).mp hd))
    refine sSup_le fun a ha => ?_
    exact le_sup_right.trans (hmax ((hs _).mpr (hjoin d a ((hs d).mp hd) ha)) le_sup_left)
  rw [h]
  exact (hs d).mp hd

end RayClassHeckeMoment
