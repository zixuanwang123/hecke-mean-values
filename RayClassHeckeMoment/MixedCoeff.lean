import RayClassHeckeMoment.MixedShortAux
import RayClassHeckeMoment.RayProjection
import RayClassHeckeMoment.UniformTail
open NumberField
open scoped ComplexConjugate Classical
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

private theorem coeff_inner {ι G : Type*} [Fintype G] [DecidableEq G] (s : Finset ι)
    (c : ι → G) (hi : Set.InjOn c s) (f g : ι → ℂ) :
    ∑ x, (∑ a ∈ s, if c a = x then f a else 0) * conj (∑ a ∈ s, if c a = x then g a else 0) =
      ∑ a ∈ s, f a * conj (g a) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single_of_mem (c a) (Finset.mem_univ _)]
  · rw [if_pos rfl, Finset.sum_eq_single_of_mem a ha, if_pos rfl]
    exact fun b hb hba => if_neg (fun h => hba (hi hb ha h))
  · intro x _ hx
    rw [if_neg (Ne.symm hx), zero_mul]

variable (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val) [Fintype (rayClassGroupStd K d.val)]

omit [Fintype (rayClassGroupStd K d.val)] in
private theorem single_mod_inj [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (a b : CoprimeIdealNZ K d.val) (ha : Ideal.absNorm a.val ≤ gapX K d.val)
    (hb : Ideal.absNorm b.val ≤ gapX K d.val) (h : coprimeClass K d.val a = coprimeClass K d.val b) :
    a.val = b.val := by
  have hx := (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp a.property.1)).trans_le ha
  refine short_ideal_unique K hfin d.property hx (gapX_uniqueness K d.property)
    ((mem_idealsUpTo K).mpr ⟨a.property.1,ha⟩) ((mem_idealsUpTo K).mpr ⟨b.property.1,hb⟩)
    (isCoprimeTo_of_isCoprime _ _ a.property.1 a.property.2)
    (isCoprimeTo_of_isCoprime _ _ b.property.1 b.property.2) ?_
  rw [classOfIdealStd_eq_some d.val _ _ (coprimeClassProof K d.val a),
    classOfIdealStd_eq_some d.val _ _ (coprimeClassProof K d.val b)]
  exact congrArg some h

omit [Fintype (rayClassGroupStd K d.val)] in
private theorem single_mod_eval (ψ : RayCharStd K d.val) (a : CoprimeIdealNZ K d.val) :
    pinnedWStd K d.val ψ a.val = (ψ (coprimeClass K d.val a) : ℂ) :=
  pinnedWStd_apply K d.val ψ a.val a.property.1 (coprimeClassProof K d.val a)

omit [Fintype (rayClassGroupStd K d.val)] in
private theorem changed_val (a : CoprimeIdealNZ K q.val) :
    (toCoprimeD K q d hdq a).val = a.val :=
  congrArg (fun t : CoprimeIdealNZ K d.val => t.val) (toCoprimeD.eq_def K q d hdq a)

omit [Fintype (rayClassGroupStd K d.val)] in
theorem mixedShort_class_injective [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    Set.InjOn (fun a : CoprimeIdealNZ K q.val => coprimeClass K d.val (toCoprimeD K q d hdq a))
      (shortCoprime K q.val (gapX K d.val)) := by
  intro a ha b hb h
  have hna := (mem_shortCoprime K q.val (gapX K d.val) a).mp ha
  have hnb := (mem_shortCoprime K q.val (gapX K d.val) b).mp hb
  rw [← changed_val K q d hdq a] at hna
  rw [← changed_val K q d hdq b] at hnb
  have he := single_mod_inj K d hfin (toCoprimeD K q d hdq a) (toCoprimeD K q d hdq b) hna hnb h
  exact Subtype.ext ((changed_val K q d hdq a).symm.trans (he.trans (changed_val K q d hdq b)))

theorem mixedShort_inner [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) (u v : ℕ) :
    (∑ x, mixedShortA K q d hdq u x * conj (mixedShortA K q d hdq v x)) =
      ((∑ a ∈ shortCoprime K q.val (gapX K d.val), mixedTerm K u v (forgetCoprime K q.val a) : ℝ) : ℂ) := by

  have hi := mixedShort_class_injective K q d hdq hfin

  simp only [mixedShortA, mixedClassCoeff_eq_sum, Complex.ofReal_sum]
  rw [coeff_inner _ _ hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mixedTerm, forgetCoprime, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, sq]

private theorem coeff_eval {ι G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (s : Finset ι) (c : ι → G) (f : ι → ℂ) (ψ : G →* ℂˣ) :
    mixedFT (fun x => ∑ a ∈ s, if c a = x then f a else 0) ψ =
      ∑ a ∈ s, f a * (ψ (c a) : ℂ) := by
  unfold mixedFT
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp [ite_mul]


theorem coeff_transform (r T : ℕ) (ψ : RayCharStd K d.val) :
    mixedFT (mixedClassCoeff K q d hdq r T) ψ =
      ∑ a ∈ shortCoprime K q.val T,
        ((divisorK K r a.val / (Ideal.absNorm a.val : ℝ) : ℝ) : ℂ) * pinnedWStd K d.val ψ a.val := by
  have e := coeff_eval (shortCoprime K q.val T)
    (fun a => coprimeClass K d.val (toCoprimeD K q d hdq a))
    (fun a => ((divisorK K r a.val / (Ideal.absNorm a.val : ℝ) : ℝ) : ℂ)) ψ
  have he (a : CoprimeIdealNZ K q.val) : pinnedWStd K d.val ψ a.val =
      (ψ (coprimeClass K d.val (toCoprimeD K q d hdq a)) : ℂ) :=
    (congrArg (pinnedWStd K d.val ψ) (changed_val K q d hdq a).symm).trans
      (single_mod_eval K d ψ (toCoprimeD K q d hdq a))
  simp only [he]
  have eq := funext (mixedClassCoeff_eq_sum K q d hdq r T)
  rw [eq]
  exact e

theorem mixedShort_zero (hx : 1 ≤ gapX K d.val) (ψ : RayCharStd K d.val) :
    mixedFT (mixedShortA K q d hdq 0) ψ = 1 := by
  let e : CoprimeIdealNZ K q.val := ⟨1,one_ne_zero,isCoprime_one_left⟩
  have he : e ∈ shortCoprime K q.val (gapX K d.val) :=
    (mem_shortCoprime K _ _ _).mpr (by simpa only [e, map_one] using hx)
  unfold mixedShortA
  rw [coeff_transform, Finset.sum_eq_single_of_mem e he]
  · have htop : divisorK K 0 1 = 1 := by rw [Ideal.one_eq_top, divisorK_top]
    simp only [e,Nat.cast_zero,htop,map_one,Nat.cast_one,div_one,Complex.ofReal_one,pinnedWStd_one,one_mul]
  · intro a _ ha
    have hn : a.val ≠ ⊤ := fun h => ha (Subtype.ext (h.trans Ideal.one_eq_top.symm))
    simp [divisorK_at_zero K a.property.1 hn]

theorem mixedShortP_transform (ψ : RayCharStd K d.val) :
    mixedFT (mixedShortP K q d hdq) ψ = Pchi K (inducedWeight K q.val d.val ψ) (gapX K q.val) := by
  rw [show mixedShortP K q d hdq = mixedClassCoeff K q d hdq 1 (gapX K q.val) from rfl, coeff_transform]
  let χ := induceStd K q.val d.val hdq ψ
  have he : inducedWeight K q.val d.val ψ = pinnedWStd K q.val χ :=
    funext fun a => (pinnedWStd_induceStd K _ _ hdq q.property ψ a).symm
  rw [he, ← momentP_one K q χ]
  change _ = weightedShortValue K (fun a => 1 / (Ideal.absNorm a.val : ℝ) ^ (1:ℝ)) q χ
  rw [weightedShortValue_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hw : pinnedWStd K q.val χ a.val = pinnedWStd K d.val ψ a.val := by
    rw [← he, inducedWeight, if_pos a.property.2]
  simp only [hw,forgetCoprime,Real.rpow_one,Nat.cast_one,divisorK_one]

end RayClassHeckeMoment
