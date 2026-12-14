import RayClassHeckeMoment.RayConductor
import RayClassHeckeMoment.PrimitiveError

open NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

theorem induced_nonprincipal_image (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val) :
    (nonPrincipalCharsStd K d.val d.property).image (induceStd K q.val d.val hdq) =
      (nonPrincipalCharsStd K q.val q.property).filter (fun χ => RayFactors K q.val χ d.val) := by
  ext χ
  rw [Finset.mem_image, Finset.mem_filter, mem_nonPrincipalCharsStd]
  constructor
  · rintro ⟨ψ,hψ,rfl⟩
    exact ⟨induceStd_ne_one K _ _ hdq q.property ψ ((mem_nonPrincipalCharsStd K _ d.property).mp hψ),
      hdq, ψ, rfl⟩
  · rintro ⟨hn, _, ψ, rfl⟩
    refine ⟨ψ, (mem_nonPrincipalCharsStd K _ d.property).mpr ?_, rfl⟩
    rintro rfl
    exact hn rfl

/-- 沿诱导映射把除模的非主特征和改写为模 q 的特征和。 -/
theorem mixedMoment_eq_factor_sum (u v : ℕ) (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val) :
    mixedMoment K u v q d =
      ∑ χ ∈ (nonPrincipalCharsStd K q.val q.property).filter (fun χ => RayFactors K q.val χ d.val),
        LK K (pinnedWStd K q.val χ)^u * conj (LK K (pinnedWStd K q.val χ))^v := by
  rw [← induced_nonprincipal_image K q d hdq,
    Finset.sum_image (induceStd_injective K q.val d.val hdq q.property).injOn]
  unfold mixedMoment
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have heq : pinnedWStd K q.val (induceStd K q.val d.val hdq ψ) = inducedWeight K q.val d.val ψ :=
    funext (pinnedWStd_induceStd K _ _ hdq q.property ψ)
  rw [heq]

private theorem nonprincipal_card_exact (d : IntegralIdealNZ K) :
    (rayClassNumberStd K d.val : ℤ) = 1 + ((nonPrincipalCharsStd K d.val d.property).card : ℤ) := by
  haveI : Finite (rayClassGroupStd K d.val) := finite_rayClassGroupStd_of_ne_bot K _ d.property
  haveI : Fintype (rayClassGroupStd K d.val) := Fintype.ofFinite _
  haveI : Fintype (RayCharStd K d.val) := instFintypeRayCharStd K d.val
  have hc : Fintype.card (RayCharStd K d.val) = rayClassNumberStd K d.val := by
    rw [← Nat.card_eq_fintype_card, rayClassNumberStd,
      @Nat.card_eq_fintype_card _ (instFintypeRayCharStd K d.val),
      @Nat.card_eq_fintype_card _ (Fintype.ofFinite (rayClassGroupStd K d.val))]
    exact @card_monoidHom_units_eq _ (instCommGroupRayClassGroupStd K d.val)
      (Fintype.ofFinite _) (instFintypeRayCharStd K d.val)
  have he : nonPrincipalCharsStd K d.val d.property = Finset.univ.erase 1 := by
    ext ψ
    simp [mem_nonPrincipalCharsStd]
  rw [he, ← hc, ← Finset.card_univ]
  have h := Finset.card_erase_add_one (Finset.mem_univ (1 : RayCharStd K d.val))
  omega

theorem rayClassNumberStd_eq_factor_card (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val) :
    (rayClassNumberStd K d.val : ℤ) = 1 +
      (((nonPrincipalCharsStd K q.val q.property).filter (fun χ => RayFactors K q.val χ d.val)).card : ℤ) := by
  rw [← induced_nonprincipal_image K q d hdq,
    Finset.card_image_of_injective _ (induceStd_injective K q.val d.val hdq q.property)]
  exact nonprincipal_card_exact K d

end RayClassHeckeMoment
