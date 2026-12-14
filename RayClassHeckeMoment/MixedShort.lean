import RayClassHeckeMoment.MixedShortAux
import RayClassHeckeMoment.MixedFibers

open NumberField
open scoped Classical
noncomputable section
namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- `classOfIdealStd` 在互素理想上的值就是 `coprimeClass`。 -/
theorem classOfIdealStd_coprimeClass (d : Ideal (𝓞 K)) (a : CoprimeIdealNZ K d) :
    classOfIdealStd K d a.val = some (coprimeClass K d a) := by
  simpa [coprimeClass] using
    classOfIdealStd_eq_some (K := K) d a.val a.property.1 (coprimeClassProof K d a)

/-- 底层理想相同，则模 `d` 的射线类相同。 -/
theorem coprimeClass_eq_of_val_eq (d : Ideal (𝓞 K)) (a b : CoprimeIdealNZ K d)
    (h : a.val = b.val) :
    coprimeClass K d a = coprimeClass K d b := by
  have ha := classOfIdealStd_coprimeClass K d a
  have hb := classOfIdealStd_coprimeClass K d b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

/-- `≤ X` 部分的纤维和等于 `A_{r+1}`。 -/
theorem mixedShort_le_part_eq (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    [Fintype (rayClassGroupStd K d.val)]
    (hclass : ∀ (b c : CoprimeIdealNZ K q.val),
      classOfIdealStd K d.val (b.val * c.val) =
        some (coprimeClass K d.val (toCoprimeD K q d hdq b) *
          coprimeClass K d.val (toCoprimeD K q d hdq c)))
    (r : ℕ) (x : rayClassGroupStd K d.val) :
    (∑ p ∈ (shortCoprime K q.val (gapX K q.val)).product
        (shortCoprime K q.val (gapX K d.val)),
        if Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ gapX K d.val then
          if coprimeClass K d.val (toCoprimeD K q d hdq p.1) *
              coprimeClass K d.val (toCoprimeD K q d hdq p.2) = x
            then mixedShortPairWeight K q r p.1 p.2 else 0
        else 0)
      = (∑ a ∈ (shortCoprime K q.val (gapX K d.val)).filter
          (fun a => coprimeClass K d.val (toCoprimeD K q d hdq a) = x),
          divisorK K ((r + 1 : ℕ) : ℝ) a.val / (Ideal.absNorm a.val : ℝ)) := by
  classical
  let X := gapX K d.val
  let Y := gapX K q.val
  let cD : CoprimeIdealNZ K q.val → rayClassGroupStd K d.val :=
    fun a => coprimeClass K d.val (toCoprimeD K q d hdq a)
  let S := (shortCoprime K q.val Y).product (shortCoprime K q.val X)
  let Sle := S.filter (fun p => Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X)
  let Tle : Finset (CoprimeIdealNZ K q.val) :=
    (shortCoprime K q.val X).filter (fun a => cD a = x)
  have hsum : (∑ p ∈ S,
        if Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X then
          if cD p.1 * cD p.2 = x then mixedShortPairWeight K q r p.1 p.2 else 0
        else 0)
      = ∑ p ∈ Sle, if cD p.1 * cD p.2 = x
          then mixedShortPairWeight K q r p.1 p.2 else 0 := by
    exact (Finset.sum_filter (s := S)
      (p := fun p => Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X)
      (f := fun p => if cD p.1 * cD p.2 = x
        then mixedShortPairWeight K q r p.1 p.2 else 0)).symm
  have hsum2 : (∑ p ∈ Sle, if cD p.1 * cD p.2 = x
        then mixedShortPairWeight K q r p.1 p.2 else 0)
      = ∑ p ∈ Sle.filter (fun p => cD p.1 * cD p.2 = x),
          mixedShortPairWeight K q r p.1 p.2 := by
    exact (Finset.sum_filter (s := Sle)
      (p := fun p => cD p.1 * cD p.2 = x)
      (f := fun p => mixedShortPairWeight K q r p.1 p.2)).symm
  let SleX := Sle.filter (fun p => cD p.1 * cD p.2 = x)
  have hmap : ∀ p ∈ SleX, mulCoprime K q.val p.1 p.2 ∈ Tle := by
    intro p hp
    have hpSle : p ∈ Sle := (Finset.mem_filter.mp hp).1
    have hcond : cD p.1 * cD p.2 = x := (Finset.mem_filter.mp hp).2
    have hnorm : Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X :=
      (Finset.mem_filter.mp hpSle).2
    have hcls := hclass p.1 p.2
    rw [hcond] at hcls
    let gp := mulCoprime K q.val p.1 p.2
    have hcls2 := classOfIdealStd_coprimeClass K d.val
      (toCoprimeD K q d hdq gp)
    have hprod : (toCoprimeD K q d hdq gp).val = p.1.val * p.2.val := rfl
    rw [hprod] at hcls2
    exact Finset.mem_filter.mpr ⟨(mem_shortCoprime K q.val X _).mpr hnorm,
      Option.some.inj (hcls2.symm.trans hcls)⟩
  have hfiber : ∀ a ∈ Tle,
      SleX.filter (fun p => mulCoprime K q.val p.1 p.2 = a) = mixedFiber K q d a := by
    intro a ha
    ext p
    constructor
    · intro hp
      have hg : mulCoprime K q.val p.1 p.2 = a := (Finset.mem_filter.mp hp).2
      have hpSleX : p ∈ SleX := (Finset.mem_filter.mp hp).1
      have hpSle : p ∈ Sle := (Finset.mem_filter.mp hpSleX).1
      have hpS : p ∈ S := (Finset.mem_filter.mp hpSle).1
      exact Finset.mem_filter.mpr ⟨hpS, hg⟩
    · intro hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hg : mulCoprime K q.val p.1 p.2 = a := (Finset.mem_filter.mp hp).2
      have hna : Ideal.absNorm a.val ≤ X :=
        (mem_shortCoprime K q.val X a).mp (Finset.mem_filter.mp ha).1
      have hnorm : Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X := by
        rw [hg]
        exact hna
      let gp := mulCoprime K q.val p.1 p.2
      have hcls := hclass p.1 p.2
      have hcls2 := classOfIdealStd_coprimeClass K d.val (toCoprimeD K q d hdq gp)
      have hprod : (toCoprimeD K q d hdq gp).val = p.1.val * p.2.val := rfl
      rw [hprod] at hcls2
      have hprodcls : cD p.1 * cD p.2 = cD gp :=
        Option.some.inj (hcls.symm.trans hcls2)
      have hgp : cD gp = cD a := congrArg cD hg
      have hax : cD a = x := (Finset.mem_filter.mp ha).2
      have hcond : cD p.1 * cD p.2 = x := by rw [hprodcls, hgp, hax]
      have hpSle : p ∈ Sle := Finset.mem_filter.mpr ⟨hpS, hnorm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpSle, hcond⟩, hg⟩
  have hreindex : (∑ p ∈ SleX, mixedShortPairWeight K q r p.1 p.2) =
      ∑ a ∈ Tle, ∑ p ∈ SleX.filter (fun p => mulCoprime K q.val p.1 p.2 = a),
        mixedShortPairWeight K q r p.1 p.2 := by
    exact (Finset.sum_fiberwise_of_maps_to hmap
      (fun p => mixedShortPairWeight K q r p.1 p.2)).symm
  have hfiberval : ∀ a ∈ Tle,
      (∑ p ∈ SleX.filter (fun p => mulCoprime K q.val p.1 p.2 = a),
        mixedShortPairWeight K q r p.1 p.2)
        = divisorK K ((r + 1 : ℕ) : ℝ) a.val / (Ideal.absNorm a.val : ℝ) := by
    intro a ha
    rw [hfiber a ha]
    exact mixedFiber_eq K q d hdq r a
      ((mem_shortCoprime K q.val X a).mp (Finset.mem_filter.mp ha).1)
  calc (∑ p ∈ S,
        if Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X then
          if cD p.1 * cD p.2 = x then mixedShortPairWeight K q r p.1 p.2 else 0
        else 0)
      = ∑ p ∈ Sle, if cD p.1 * cD p.2 = x
          then mixedShortPairWeight K q r p.1 p.2 else 0 := hsum
    _ = ∑ p ∈ SleX, mixedShortPairWeight K q r p.1 p.2 := hsum2
    _ = ∑ a ∈ Tle, ∑ p ∈ SleX.filter (fun p => mulCoprime K q.val p.1 p.2 = a),
          mixedShortPairWeight K q r p.1 p.2 := hreindex
    _ = ∑ a ∈ Tle, divisorK K ((r + 1 : ℕ) : ℝ) a.val / (Ideal.absNorm a.val : ℝ) := by
        exact Finset.sum_congr rfl hfiberval

/-- `> X` 部分的纤维和由 `d_{r+1}(a)/N𝔞` 控制。 -/
theorem mixedShort_gt_part_le (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    [Fintype (rayClassGroupStd K d.val)]
    (hclass : ∀ (b c : CoprimeIdealNZ K q.val),
      classOfIdealStd K d.val (b.val * c.val) =
        some (coprimeClass K d.val (toCoprimeD K q d hdq b) *
          coprimeClass K d.val (toCoprimeD K q d hdq c)))
    (r : ℕ) (x : rayClassGroupStd K d.val) :
    (∑ p ∈ ((shortCoprime K q.val (gapX K q.val)).product
        (shortCoprime K q.val (gapX K d.val))).filter
        (fun p => ¬ Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ gapX K d.val),
        if coprimeClass K d.val (toCoprimeD K q d hdq p.1) *
              coprimeClass K d.val (toCoprimeD K q d hdq p.2) = x
          then mixedShortPairWeight K q r p.1 p.2 else 0)
      ≤ ∑ a ∈ (idealsUpTo K ((Ideal.absNorm q.val) ^ 2)).filter
          (fun a => gapX K d.val < Ideal.absNorm a ∧
            classOfIdealStd K d.val a = some x),
        divisorK K ((r + 1 : ℕ) : ℝ) a / (Ideal.absNorm a : ℝ) := by
  classical
  let X := gapX K d.val
  let Y := gapX K q.val
  let Q := Ideal.absNorm q.val
  let cD : CoprimeIdealNZ K q.val → rayClassGroupStd K d.val :=
    fun a => coprimeClass K d.val (toCoprimeD K q d hdq a)
  let S := (shortCoprime K q.val Y).product (shortCoprime K q.val X)
  let Sgt := S.filter (fun p => ¬ Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X)
  let SgtX := Sgt.filter (fun p => cD p.1 * cD p.2 = x)
  let Tgt : Finset (Ideal (𝓞 K)) :=
    (idealsUpTo K (Q ^ 2)).filter
      (fun a => X < Ideal.absNorm a ∧ classOfIdealStd K d.val a = some x)
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property)
  have hXQ : X ≤ Q := by
    refine (gapX_le_absNorm K d).trans ?_
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property))
      (Ideal.absNorm.map_dvd hdq)
  have hYQ : Y ≤ Q := gapX_le_absNorm K q
  have hsum : (∑ p ∈ Sgt, if cD p.1 * cD p.2 = x
        then mixedShortPairWeight K q r p.1 p.2 else 0)
      = ∑ p ∈ SgtX, mixedShortPairWeight K q r p.1 p.2 := by
    exact (Finset.sum_filter (s := Sgt)
      (p := fun p => cD p.1 * cD p.2 = x)
      (f := fun p => mixedShortPairWeight K q r p.1 p.2)).symm
  have hmap : ∀ p ∈ SgtX, p.1.val * p.2.val ∈ Tgt := by
    intro p hp
    have hpSgt : p ∈ Sgt := (Finset.mem_filter.mp hp).1
    have hcond : cD p.1 * cD p.2 = x := (Finset.mem_filter.mp hp).2
    have hpS : p ∈ S := (Finset.mem_filter.mp hpSgt).1
    have hnot : ¬ Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X :=
      (Finset.mem_filter.mp hpSgt).2
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
    have hn1 : Ideal.absNorm p.1.val ≤ Y := (mem_shortCoprime K q.val Y _).mp hp1
    have hn2 : Ideal.absNorm p.2.val ≤ X := (mem_shortCoprime K q.val X _).mp hp2
    have hprod : (mulCoprime K q.val p.1 p.2).val = p.1.val * p.2.val := rfl
    have hnorm : Ideal.absNorm (p.1.val * p.2.val) ≤ Q ^ 2 := by
      rw [map_mul]
      calc Ideal.absNorm p.1.val * Ideal.absNorm p.2.val ≤ Y * X :=
            Nat.mul_le_mul hn1 hn2
        _ ≤ Q * Q := Nat.mul_le_mul hYQ hXQ
        _ = Q ^ 2 := by ring
    have hXlt : X < Ideal.absNorm (p.1.val * p.2.val) := by
      rw [← hprod]
      exact Nat.lt_of_not_ge hnot
    have hclass' := hclass p.1 p.2
    rw [hcond] at hclass'
    refine Finset.mem_filter.mpr ⟨(mem_idealsUpTo K).mpr ⟨?_, hnorm⟩, ?_, hclass'⟩
    · exact mul_ne_zero p.1.property.1 p.2.property.1
    · exact hXlt
  have hreindex : (∑ p ∈ SgtX, mixedShortPairWeight K q r p.1 p.2) =
      ∑ a ∈ Tgt, ∑ p ∈ SgtX.filter (fun p => p.1.val * p.2.val = a),
        mixedShortPairWeight K q r p.1 p.2 := by
    exact (Finset.sum_fiberwise_of_maps_to hmap
      (fun p => mixedShortPairWeight K q r p.1 p.2)).symm
  calc (∑ p ∈ Sgt, if cD p.1 * cD p.2 = x
        then mixedShortPairWeight K q r p.1 p.2 else 0)
      = ∑ p ∈ SgtX, mixedShortPairWeight K q r p.1 p.2 := hsum
    _ = ∑ a ∈ Tgt, ∑ p ∈ SgtX.filter (fun p => p.1.val * p.2.val = a),
          mixedShortPairWeight K q r p.1 p.2 := hreindex
    _ ≤ ∑ a ∈ Tgt,
          divisorK K ((r + 1 : ℕ) : ℝ) a / (Ideal.absNorm a : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haT := (Finset.mem_filter.mp ha).1
        have ha0 : a ≠ ⊥ := (mem_idealsUpTo K).mp haT |>.1
        exact sum_shortPairs_le_divisorK K q r
          (SgtX.filter (fun p => p.1.val * p.2.val = a)) a ha0
          (fun p hp => (Finset.mem_filter.mp hp).2)

/-- **短卷积首次越界**（论文第 519–600 行）。

`hclass` 是类乘积桥：乘积理想的模 `d` 类等于两因子类之积。把它显式作为假设传入，
以便把有限纤维计数与类分组解耦。 -/
theorem mixedShort_conv_bound (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    [Fintype (rayClassGroupStd K d.val)]
    (hclass : ∀ (b c : CoprimeIdealNZ K q.val),
      classOfIdealStd K d.val (b.val * c.val) =
        some (coprimeClass K d.val (toCoprimeD K q d hdq b) *
          coprimeClass K d.val (toCoprimeD K q d hdq c)))
    (r : ℕ) (x : rayClassGroupStd K d.val) :
    ‖mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq r) x
        - mixedShortA K q d hdq (r + 1) x‖
      ≤ ∑ a ∈ (idealsUpTo K ((Ideal.absNorm q.val) ^ 2)).filter
          (fun a => gapX K d.val < Ideal.absNorm a ∧
            classOfIdealStd K d.val a = some x),
        divisorK K ((r + 1 : ℕ) : ℝ) a / (Ideal.absNorm a : ℝ) := by
  classical
  let X := gapX K d.val
  let Y := gapX K q.val
  let cD : CoprimeIdealNZ K q.val → rayClassGroupStd K d.val :=
    fun a => coprimeClass K d.val (toCoprimeD K q d hdq a)
  let wt : CoprimeIdealNZ K q.val × CoprimeIdealNZ K q.val → ℝ :=
    fun p => mixedShortPairWeight K q r p.1 p.2
  let S := (shortCoprime K q.val Y).product (shortCoprime K q.val X)
  let F : CoprimeIdealNZ K q.val × CoprimeIdealNZ K q.val → ℝ :=
    fun p => if cD p.1 * cD p.2 = x then wt p else 0
  let leSum := ∑ p ∈ S,
    if Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X then F p else 0
  let gtSum := ∑ p ∈ S.filter
    (fun p => ¬ Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X), F p
  let Tle : Finset (CoprimeIdealNZ K q.val) :=
    (shortCoprime K q.val X).filter (fun a => cD a = x)
  have hexp : mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq r) x =
      ((∑ p ∈ S, F p : ℝ) : ℂ) := by
    simpa [S, Y, X, cD, wt, F] using mixedConv_shortExpansion_real K q d hdq r x
  have hle := mixedShort_le_part_eq K q d hdq hclass r x
  have hgt := mixedShort_gt_part_le K q d hdq hclass r x
  have hle' : leSum = (∑ a ∈ Tle,
      divisorK K ((r + 1 : ℕ) : ℝ) a.val / (Ideal.absNorm a.val : ℝ)) := by
    simpa [leSum, S, F, cD, wt, Tle, X, Y] using hle
  have hgt' : gtSum ≤ ∑ a ∈ (idealsUpTo K ((Ideal.absNorm q.val) ^ 2)).filter
      (fun a => X < Ideal.absNorm a ∧ classOfIdealStd K d.val a = some x),
        divisorK K ((r + 1 : ℕ) : ℝ) a / (Ideal.absNorm a : ℝ) := by
    simpa [gtSum, S, F, cD, wt, X, Y] using hgt
  have hA_real : mixedShortA K q d hdq (r + 1) x =
      ((∑ a ∈ Tle,
        divisorK K ((r + 1 : ℕ) : ℝ) a.val / (Ideal.absNorm a.val : ℝ) : ℝ) : ℂ) := by
    unfold mixedShortA
    rw [mixedClassCoeff_eq_sum]
    rw [← Finset.sum_filter]
    rw [← Complex.ofReal_sum]
  have hsplit : (∑ p ∈ S, F p) = leSum + gtSum := by
    have h := Finset.sum_filter_add_sum_filter_not S
      (fun p => Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X) F
    have h1 : leSum = ∑ p ∈ S.filter
        (fun p => Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X), F p := by
      exact (Finset.sum_filter (s := S)
        (p := fun p => Ideal.absNorm (mulCoprime K q.val p.1 p.2).val ≤ X)
        (f := F)).symm
    rw [h1]
    exact h.symm
  have hdiff : mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq r) x -
      mixedShortA K q d hdq (r + 1) x = ((gtSum : ℝ) : ℂ) := by
    rw [hexp, hA_real]
    have hsum_eq : (∑ p ∈ S, F p) =
        (∑ a ∈ Tle,
          divisorK K ((r + 1 : ℕ) : ℝ) a.val / (Ideal.absNorm a.val : ℝ)) + gtSum := by
      rw [hsplit, hle']
    rw [hsum_eq]
    push_cast
    ring
  have hgt_nonneg : 0 ≤ gtSum := by
    refine Finset.sum_nonneg fun p _ => ?_
    by_cases h : cD p.1 * cD p.2 = x
    · simp only [F, h, if_true]
      exact mixedShortPairWeight_nonneg K q r p.1 p.2
    · simp [F, h]
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hgt_nonneg]
  exact hgt'

end RayClassHeckeMoment
