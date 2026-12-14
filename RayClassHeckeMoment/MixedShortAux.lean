import RayClassHeckeMoment.MixedFourier
import RayClassHeckeMoment.ShortHighMoment

/-!
# `MixedShortAux`：按模 `d` 射线类分组的短系数

本文件对应论文第 522–529 行中 `A_{C,r}`、`B_{C,r}` 的“短”部分：
把与 `q` 互素的短理想按模 `d` 的射线类分组，并按
`d_{r,K}(𝔞)/N𝔞` 加权。`d = q` 时这里就是论文的短截断系数 `A_C`。
-/

open NumberField
open scoped Classical
noncomputable section

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 短截断点不超过模理想范数。 -/
theorem gapX_le_absNorm (d : IntegralIdealNZ K) :
    gapX K d.val ≤ Ideal.absNorm d.val := by
  have h := gapX_le_real K d.val
  have h2 : gapXreal K d.val ≤ (Ideal.absNorm d.val : ℝ) := by
    unfold gapXreal
    exact div_le_self (Nat.cast_nonneg _) (by linarith [one_le_gapB K])
  have h3 : (gapX K d.val : ℝ) ≤ (Ideal.absNorm d.val : ℝ) := h.trans h2
  exact_mod_cast h3

/-- `d ∣ q` 时短截断点单调。 -/
theorem gapX_mono_of_dvd {q d : IntegralIdealNZ K} (hdq : d.val ∣ q.val) :
    gapX K d.val ≤ gapX K q.val := by
  have hN : Ideal.absNorm d.val ≤ Ideal.absNorm q.val := by
    exact Nat.le_of_dvd
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property))
      (Ideal.absNorm.map_dvd hdq)
  have hreal : gapXreal K d.val ≤ gapXreal K q.val := by
    unfold gapXreal
    exact div_le_div_of_nonneg_right (by exact_mod_cast hN)
      (by have := gapB_pos K; positivity)
  exact Nat.floor_mono hreal

/-- 把与 `q` 互素的理想 `a` 看作与 `d` 互素的理想（用 `d ∣ q`）。 -/
def toCoprimeD (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    (a : CoprimeIdealNZ K q.val) : CoprimeIdealNZ K d.val :=
  ⟨a.val, a.property.1, a.property.2.of_isCoprime_of_dvd_right hdq⟩

/-- 短系数：按模 `d` 的射线类 `x` 分组，对 `shortCoprime K q T` 求和
`d_{r,K}(𝔞)/N𝔞`。 -/
def mixedClassCoeff (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    (r T : ℕ) (x : rayClassGroupStd K d.val) : ℂ :=
  ∑ a ∈ (shortCoprime K q.val T).filter
      (fun a => coprimeClass K d.val (toCoprimeD K q d hdq a) = x),
    ((divisorK K (r : ℝ) a.val / (Ideal.absNorm a.val : ℝ) : ℝ) : ℂ)

/-- `A_r`：截断到 `gapX d` 的短系数。 -/
def mixedShortA (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    (r : ℕ) (x : rayClassGroupStd K d.val) : ℂ :=
  mixedClassCoeff K q d hdq r (gapX K d.val) x

/-- `p`：`r = 1`、截断到 `gapX q` 的短系数。 -/
def mixedShortP (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    (x : rayClassGroupStd K d.val) : ℂ :=
  mixedClassCoeff K q d hdq 1 (gapX K q.val) x

/-- 把 `filter` 形式的系数写成带 `if` 的和。 -/
theorem mixedClassCoeff_eq_sum (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    (r T : ℕ) (x : rayClassGroupStd K d.val) :
    mixedClassCoeff K q d hdq r T x =
      ∑ a ∈ shortCoprime K q.val T,
        if coprimeClass K d.val (toCoprimeD K q d hdq a) = x
          then ((divisorK K (r : ℝ) a.val / (Ideal.absNorm a.val : ℝ) : ℝ) : ℂ)
          else 0 := by
  classical
  unfold mixedClassCoeff
  rw [Finset.sum_filter]

/-- 两个与 `q` 互素的理想之积仍与 `q` 互素。 -/
def mulCoprime (q : Ideal (𝓞 K)) (a b : CoprimeIdealNZ K q) : CoprimeIdealNZ K q :=
  ⟨a.val * b.val, mul_ne_zero a.property.1 b.property.1, a.property.2.mul_left b.property.2⟩

/-- 射线类映射保持互素理想的乘积。 -/
theorem coprimeClass_mul (q : Ideal (𝓞 K)) (a b : CoprimeIdealNZ K q) :
    coprimeClass K q a * coprimeClass K q b = coprimeClass K q (mulCoprime K q a b) := by
  let A : Ifrac K q :=
    ⟨toFractionalIdealUnit K a.val a.property.1, by
      change IsCoprimeTo K q (unitToFrac a.val a.property.1)
      rw [unitToFrac_eq]
      exact isCoprimeTo_of_isCoprime q a.val a.property.1 a.property.2⟩
  let B : Ifrac K q :=
    ⟨toFractionalIdealUnit K b.val b.property.1, by
      change IsCoprimeTo K q (unitToFrac b.val b.property.1)
      rw [unitToFrac_eq]
      exact isCoprimeTo_of_isCoprime q b.val b.property.1 b.property.2⟩
  let C : Ifrac K q :=
    ⟨toFractionalIdealUnit K (a.val * b.val) (mul_ne_zero a.property.1 b.property.1), by
      change IsCoprimeTo K q (unitToFrac (a.val * b.val) (mul_ne_zero a.property.1 b.property.1))
      rw [unitToFrac_eq]
      exact isCoprimeTo_of_isCoprime q (a.val * b.val)
        (mul_ne_zero a.property.1 b.property.1) (a.property.2.mul_left b.property.2)⟩
  have h : C = A * B := by
    apply Subtype.ext
    apply Units.ext
    change unitToFrac (a.val * b.val) (mul_ne_zero a.property.1 b.property.1) =
      unitToFrac a.val a.property.1 * unitToFrac b.val b.property.1
    rw [unitToFrac_eq, unitToFrac_eq, unitToFrac_eq, FractionalIdeal.coeIdeal_mul]
  unfold coprimeClass
  rw [rayClassOfIdealStd, rayClassOfIdealStd, rayClassOfIdealStd]
  change QuotientGroup.mk A * QuotientGroup.mk B = QuotientGroup.mk C
  rw [← QuotientGroup.mk_mul, h]

/-- 在有限交换群上，两个“类指示函数”卷积后的逐点求和。 -/
private theorem sum_ite_class {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (A B x : G) (wb wc : ℂ) :
    (∑ y : G, (if A = y then wb else 0) * (if B = y⁻¹ * x then wc else 0))
      = if A * B = x then wb * wc else 0 := by
  have hB : B = A⁻¹ * x ↔ A * B = x := by
    constructor
    · intro h
      rw [h]
      group
    · intro h
      calc B = A⁻¹ * (A * B) := by group
        _ = A⁻¹ * x := by rw [h]
  rw [Finset.sum_eq_single A]
  · by_cases h : A * B = x
    · have hB' : B = A⁻¹ * x := hB.mpr h
      simp [h, hB']
    · have hB' : B ≠ A⁻¹ * x := fun hh => h (hB.mp hh)
      simp [h, hB']
  · intro y _ hy
    have hAy : A ≠ y := fun h => hy h.symm
    simp [hAy]
  · intro hA
    simp at hA

/-- 全部分解对（两张因子都在 `idealDivisors` 中）的加权和等于 `d_{r+1}`。 -/
private theorem sum_factorPairs_divisorK {a : Ideal (𝓞 K)} (ha : a ≠ 0) (r : ℕ) :
    (∑ p ∈ (idealDivisors K a ×ˢ idealDivisors K a).filter (fun p => p.1 * p.2 = a),
        divisorK K (r : ℝ) p.2) = divisorK K ((r + 1 : ℕ) : ℝ) a := by
  classical
  rw [← divisorK_convolution K r a ha]
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp q hq hpq
    have hp_prod : p.1 * p.2 = a := (Finset.mem_filter.mp hp).2
    have hq_prod : q.1 * q.2 = a := (Finset.mem_filter.mp hq).2
    have hq2 : q.2 ≠ 0 := by
      intro h0
      apply ha
      rw [← hq_prod, h0, mul_zero]
    have hpq' : p.2 = q.2 := hpq
    apply Prod.ext
    · apply mul_right_cancel₀ hq2
      calc p.1 * q.2 = p.1 * p.2 := by rw [hpq']
        _ = a := hp_prod
        _ = q.1 * q.2 := hq_prod.symm
    · exact hpq'
  · intro c hc
    have hcdvd : c ∣ a := (mem_idealDivisors K ha).mp hc
    obtain ⟨b, hb⟩ := hcdvd
    have hb0 : b ≠ 0 := by
      intro h0
      apply ha
      rw [hb, h0, mul_zero]
    have hb_dvd : b ∣ a := by
      refine ⟨c, ?_⟩
      rw [mul_comm]
      exact hb
    refine ⟨(b, c), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hc⟩, ?_⟩
    · exact (mem_idealDivisors K ha).mpr hb_dvd
    · rw [hb]
      exact mul_comm b c
  · intro p _
    rfl

/-- 短卷积中一对因子的权等于 `d_r(c)/N(bc)`。 -/
theorem shortPairWeight_eq (q : IntegralIdealNZ K) (r : ℕ)
    (b c : CoprimeIdealNZ K q.val) :
    ((divisorK K (1 : ℝ) b.val / (Ideal.absNorm b.val : ℝ) : ℝ) *
        (divisorK K (r : ℝ) c.val / (Ideal.absNorm c.val : ℝ) : ℝ))
      = divisorK K (r : ℝ) c.val /
          (Ideal.absNorm (b.val * c.val) : ℝ) := by
  rw [divisorK_one]
  have hb : (0 : ℝ) < (Ideal.absNorm b.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp b.property.1)
  have hc : (0 : ℝ) < (Ideal.absNorm c.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp c.property.1)
  rw [map_mul]
  push_cast
  field_simp [hb.ne', hc.ne']

/-- 短卷积中一对因子的实数权。 -/
def mixedShortPairWeight (q : IntegralIdealNZ K) (r : ℕ)
    (b c : CoprimeIdealNZ K q.val) : ℝ :=
  (divisorK K (1 : ℝ) b.val / (Ideal.absNorm b.val : ℝ)) *
    (divisorK K (r : ℝ) c.val / (Ideal.absNorm c.val : ℝ))

theorem mixedShortPairWeight_nonneg (q : IntegralIdealNZ K) (r : ℕ)
    (b c : CoprimeIdealNZ K q.val) :
    0 ≤ mixedShortPairWeight K q r b c := by
  unfold mixedShortPairWeight
  have hb : (0 : ℝ) ≤ divisorK K (1 : ℝ) b.val / (Ideal.absNorm b.val : ℝ) :=
    div_nonneg (divisorK_nonneg K (by norm_num) _)
      (by exact_mod_cast Nat.zero_le _)
  have hc : (0 : ℝ) ≤ divisorK K (r : ℝ) c.val / (Ideal.absNorm c.val : ℝ) :=
    div_nonneg (divisorK_nonneg K (Nat.cast_nonneg _) _) (by positivity)
  exact mul_nonneg hb hc

/-- 任意一族乘积等于 `a` 的短因子对，其权和不超过 `d_{r+1}(a)/N𝔞`。 -/
theorem sum_shortPairs_le_divisorK (q : IntegralIdealNZ K) (r : ℕ)
    (S : Finset (CoprimeIdealNZ K q.val × CoprimeIdealNZ K q.val))
    (a : Ideal (𝓞 K)) (ha : a ≠ 0)
    (hS : ∀ p ∈ S, p.1.val * p.2.val = a) :
    (∑ p ∈ S, mixedShortPairWeight K q r p.1 p.2) ≤
      divisorK K ((r + 1 : ℕ) : ℝ) a / (Ideal.absNorm a : ℝ) := by
  classical
  have hi : Set.InjOn (fun p : CoprimeIdealNZ K q.val × CoprimeIdealNZ K q.val => p.2.val)
      (S : Set _) := by
    intro p hp q hq e
    change p.2.val = q.2.val at e
    refine Prod.ext (Subtype.ext (mul_right_cancel₀ q.2.property.1 ?_)) (Subtype.ext e)
    calc p.1.val * q.2.val = p.1.val * p.2.val := by rw [← e]
      _ = a := hS p hp
      _ = q.1.val * q.2.val := (hS q hq).symm
  have hsum : (∑ p ∈ S, mixedShortPairWeight K q r p.1 p.2) =
      (∑ c ∈ S.image (fun p => p.2.val), divisorK K (r : ℝ) c) /
        (Ideal.absNorm a : ℝ) := by
    rw [Finset.sum_image hi, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mixedShortPairWeight, shortPairWeight_eq K q r, hS p hp]
  rw [hsum, ← divisorK_convolution K r a ha]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun c hc => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      exact (mem_idealDivisors K ha).mpr ⟨p.1.val,
        (hS p hp).symm.trans (mul_comm _ _)⟩)
    (fun _ _ _ => divisorK_nonneg K (Nat.cast_nonneg _) _)

/-- 卷积的类展开：把 `mixedConv p (A r)` 展开成对短理想对的二重和。 -/
theorem mixedConv_shortExpansion (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    [Fintype (rayClassGroupStd K d.val)] (r : ℕ)
    (x : rayClassGroupStd K d.val) :
    mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq r) x =
      ∑ b ∈ shortCoprime K q.val (gapX K q.val),
        ∑ c ∈ shortCoprime K q.val (gapX K d.val),
          if coprimeClass K d.val (toCoprimeD K q d hdq b) *
                coprimeClass K d.val (toCoprimeD K q d hdq c) = x
            then ((divisorK K ((1 : ℕ) : ℝ) b.val / (Ideal.absNorm b.val : ℝ) : ℝ) : ℂ) *
              ((divisorK K (r : ℝ) c.val / (Ideal.absNorm c.val : ℝ) : ℝ) : ℂ)
            else 0 := by
  unfold mixedConv mixedShortP mixedShortA
  simp only [mixedClassCoeff_eq_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact sum_ite_class
    (coprimeClass K d.val (toCoprimeD K q d hdq b))
    (coprimeClass K d.val (toCoprimeD K q d hdq c)) x
    ((divisorK K ((1 : ℕ) : ℝ) b.val / (Ideal.absNorm b.val : ℝ) : ℝ) : ℂ)
    ((divisorK K (r : ℝ) c.val / (Ideal.absNorm c.val : ℝ) : ℝ) : ℂ)

/-- 卷积的类展开（实数形式）。 -/
theorem mixedConv_shortExpansion_real (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    [Fintype (rayClassGroupStd K d.val)] (r : ℕ)
    (x : rayClassGroupStd K d.val) :
    mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq r) x =
      ((∑ p ∈ (shortCoprime K q.val (gapX K q.val)).product
          (shortCoprime K q.val (gapX K d.val)),
          if coprimeClass K d.val (toCoprimeD K q d hdq p.1) *
              coprimeClass K d.val (toCoprimeD K q d hdq p.2) = x
            then mixedShortPairWeight K q r p.1 p.2 else 0 : ℝ) : ℂ) := by
  rw [mixedConv_shortExpansion]
  let f : CoprimeIdealNZ K q.val × CoprimeIdealNZ K q.val → ℂ := fun p =>
    if coprimeClass K d.val (toCoprimeD K q d hdq p.1) *
        coprimeClass K d.val (toCoprimeD K q d hdq p.2) = x
      then ((divisorK K ((1 : ℕ) : ℝ) p.1.val /
            (Ideal.absNorm p.1.val : ℝ) : ℝ) : ℂ) *
          ((divisorK K (r : ℝ) p.2.val /
            (Ideal.absNorm p.2.val : ℝ) : ℝ) : ℂ)
      else 0
  change (∑ b ∈ shortCoprime K q.val (gapX K q.val),
      ∑ c ∈ shortCoprime K q.val (gapX K d.val), f (b, c)) = _
  rw [← Finset.sum_product]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · simp [f, h, mixedShortPairWeight, Complex.ofReal_mul]
  · simp [f, h]

end RayClassHeckeMoment
