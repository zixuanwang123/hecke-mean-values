import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.RingTheory.ClassGroup
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.MainTerm

/-! # 射线类群、其特征、二次矩与主项

本文件包含射线类群的定义层 `rayClassGroupCorrect = J/P_𝔮`、标准射线类群
`rayClassGroupStd = I(𝔮)/P_𝔮`、特征、`SKCorrect`、`mainTermCorrect`，
以及证明定理 1.1 所需的通用代数与分析引理。 -/

open Ideal NumberField MeasureTheory
open scoped ComplexConjugate BigOperators


/-
# 文件结构

1. **定义层**：`principalUnit : Kˣ →* (FractionalIdeal ...)ˣ`（`α ↦ (α)`）、
   `Pq`（`α ≡ 1 (mod 𝔮)` 生成的主分式理想子群）、
   `rayClassGroupCorrect K q = J / Pq`、`toClassGroup`、`RayCharCorrect`、
   `RayClassFiniteCorrect`、`rayClassNumberCorrect`、`fintype_of_finite_correct`、
   `nonPrincipalCharsCorrect`、`SKCorrect`、`mainTermCorrect`、`idealCountUpTo`。
2. **与数域无关的通用引理**：特征和的类 Cauchy–Schwarz 界、`J_2` 与 `I_1`
   的主项抵消、两条尾项积分、容斥恒等式、单位根共轭、有限交换群特征正交性、
   `I_1` 的无条件对角化。
3. **射线类群上的特化**：`char_sum_diagonalization_correct`、
   `double_truncation_correct`、`SK_correct_four_terms`。
4. **标准射线类群** `Cl_𝔮 = I(𝔮)/P_𝔮` 及 `finite_rayClassGroupStd`。
5. **公理审计**：末尾用 `#print axioms` 抽查主要结论，预期只出现 Lean 自带的
   `propext`、`Classical.choice`、`Quot.sound`。

## 两个射线类群定义

`rayClassGroupCorrect K q = J / P_𝔮` 里的 `P_𝔮` 只由「在 `𝔭 ∣ 𝔮` 处取值为 1 的 `α`」
生成的主理想组成，所以商 `J / P_𝔮` 仍保留 `𝔭 ∣ 𝔮` 处的赋值向量，是**无限群**
（`infinite_rayClassGroupCorrect`）。它不是论文的射线类群。

因此：

- `RayClassFiniteCorrect K q := Finite (rayClassGroupCorrect K q)` 是**显式前提**
  （`def ... : Prop`），不是定理；
- `finite_rayCharCorrect` 也只在给定 `Finite (rayClassGroupCorrect K q)` 时成立；
- 凡是写成「假设 `RayClassFiniteCorrect`」的定理，都是条件定理，不能当作
  射线类群有限性的证明。

论文用的（也是工程后续部分用的）是 `I(𝔮) / P_𝔮`，其中 `I(𝔮)` 是与 `𝔮` 互素的
分式理想，`|I(𝔮)/P_𝔮| = h_K·φ_K(𝔮)·w_𝔮/w_K` 有限。本文件后半部分给出
`rayClassGroupStd K q = I(𝔮)/P_𝔮` 及其有限性证明（`finite_rayClassGroupStd`）。

## 实例注册

`instGroupRayClassCorrect` 本身就是 `CommGroup` 实例，不另注册 `Group` 实例：
同一类型上同时有 `Group` 和 `CommGroup` 两个实例时，`Finite (G →* ℂˣ)` 的实例合成
会失败。`instCommGroupRayClassCorrect` 是同一实例的值别名，**故意不标成 `instance`**，
只为保留这个名字。
-/



namespace RayClassHeckeMoment

set_option maxHeartbeats 1600000

/-! ## 一、定义层：主分式理想、`P_𝔮` 与射线类群

这一节对应论文第 61–118 行（`Q = N𝔮`、`h_𝔮 = |Cl_𝔮|`、`λ_K`、`φ_K`、`Σ_𝔮`）。 -/

section Defs
variable (K : Type*) [Field K] [NumberField K]

/-- 主分式理想的单位化：`α ↦ (α)`，从 `Kˣ` 到分式理想单位群。

`spanSingleton` 由 `spanSingleton_mul_spanSingleton`、`spanSingleton_one`、
`spanSingleton_ne_zero_iff` 三条引理刻画，它们合起来说明它是保非零的乘法幺半群
同态，所以能提升到 `Units.mk0`。 -/
noncomputable def principalUnit : Kˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ where
  toFun α := Units.mk0 (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (α : K))
    (by rw [FractionalIdeal.spanSingleton_ne_zero_iff]; exact α.ne_zero)
  map_one' := by ext; simp [FractionalIdeal.spanSingleton_one]
  map_mul' α β := by ext; simp [FractionalIdeal.spanSingleton_mul_spanSingleton]

/-- 射线主理想子群 `P_𝔮`：`U_𝔮` 在 `α ↦ (α)` 下的像。

即「由 `α ≡ 1 (mod 𝔮)` 生成的主分式理想」组成的子群。 -/
noncomputable def Pq (q : Ideal (𝓞 K)) :
    Subgroup (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
  Subgroup.map (principalUnit K) (Uq K q)

/-- 射线类群 `Cl_𝔮 = J / P_𝔮`，`J` 是**全部**分式理想。

⚠ 注意：这个商不是论文的有限射线类群，见文件头「两个射线类群定义」。
真正的 `Cl_𝔮` 需要把 `J` 换成与 `𝔮` 互素的分式理想 `I(𝔮)`，
即本文件后半部分的 `rayClassGroupStd`。 -/
noncomputable def rayClassGroupCorrect (q : Ideal (𝓞 K)) : Type _ :=
  (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ ⧸ Pq K q

/-- `Cl_𝔮` 上的交换群结构（`CommGroup` 自动带出 `Group`）。

特征正交性需要交换性，所以这里用 `CommGroup`，并且**只注册一个** `CommGroup`
实例。同一类型上同时有 `Group` 和 `CommGroup` 两个实例时，`Finite (G →* ℂˣ)`
的实例合成会失败。 -/
noncomputable instance instGroupRayClassCorrect (q : Ideal (𝓞 K)) :
    CommGroup (rayClassGroupCorrect K q) := by
  unfold rayClassGroupCorrect
  infer_instance

/-- `instGroupRayClassCorrect` 的别名，为保留这个名字。

**故意不标成 `instance`**：同一类型上注册两个 `CommGroup` 实例会造成实例菱形，
下游的 `Finite (G →* ℂˣ)` 合成会因此失败。需要类型类时用
`instGroupRayClassCorrect`。 -/
@[implicit_reducible]
noncomputable def instCommGroupRayClassCorrect (q : Ideal (𝓞 K)) :
    CommGroup (rayClassGroupCorrect K q) :=
  instGroupRayClassCorrect K q

/-- 主分式理想的主理想类平凡：`(α)` 落在 `ClassGroup.mk` 的核里。

证明用 `ClassGroup.mk_eq_one_iff` 化成 `Submodule.IsPrincipal`，见证取 `α` 本身，
再用 `FractionalIdeal.coe_spanSingleton`（`↑(spanSingleton S x) = R ∙ x`）。
注意不要用方向相反的 `coeIdeal_span_singleton`。 -/
theorem principalUnit_mem_ker (α : Kˣ) :
    principalUnit K α ∈ (ClassGroup.mk K).ker := by
  rw [MonoidHom.mem_ker, ClassGroup.mk_eq_one_iff]
  refine ⟨(α : K), ?_⟩
  show ↑(FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (α : K)) = Submodule.span (𝓞 K) {(α : K)}
  rw [FractionalIdeal.coe_spanSingleton]

/-- `P_𝔮` 落在 `ClassGroup.mk` 的核里，于是 `J → ClassGroup` 可以过 `P_𝔮` 分解。 -/
theorem Pq_le_ker (q : Ideal (𝓞 K)) : Pq K q ≤ (ClassGroup.mk K).ker := by
  intro I hI
  rw [Pq, Subgroup.mem_map] at hI
  obtain ⟨α, -, rfl⟩ := hI
  exact principalUnit_mem_ker K α

/-- 到普通理想类群的映射 `J / P_𝔮 →* ClassGroup`。

这是「射线类群 → 普通类群」的满射，核是「主理想 / `P_𝔮`」。 -/
noncomputable def toClassGroup (q : Ideal (𝓞 K)) :
    rayClassGroupCorrect K q →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift (Pq K q) (ClassGroup.mk K) (Pq_le_ker K q)

/-- 普通理想类群有限（Mathlib 的 `NumberField.instFintypeClassGroup`）。

这个实例在 `Mathlib.NumberTheory.NumberField.ClassNumber` 里，不在
`ClassNumber.Finite`。 -/
noncomputable instance instFiniteClassGroup : Finite (ClassGroup (𝓞 K)) :=
  Finite.of_fintype _

/-- `toClassGroup` 满射。

`ClassGroup` 内部用的是 `FractionRing R` 的分式理想，所以 `QuotientGroup.mk_surjective`
对不上；正确入口是 `ClassGroup.mk0_surjective`（从非零整理想出发）配
`ClassGroup.mk_mk0`。 -/
theorem toClassGroup_surjective (q : Ideal (𝓞 K)) :
    Function.Surjective (toClassGroup K q) := by
  intro x
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective x
  refine ⟨QuotientGroup.mk (FractionalIdeal.mk0 K I), ?_⟩
  show ClassGroup.mk K (FractionalIdeal.mk0 K I) = x
  rw [ClassGroup.mk_mk0]
  exact hI

/-- `toClassGroup` 的核的元素刻画。

`J / P_𝔮` 里落到普通类群核中的元素，恰是「普通理想类平凡的分式理想」的像。
证明用 `Quotient.inductionOn` 做商类型归纳，再用 `simp only [toClassGroup, QuotientGroup.lift_mk]`
展开 `def`（直接 `rw` 匹配不上）。 -/
theorem toClassGroup_ker_iff (q : Ideal (𝓞 K)) (x : rayClassGroupCorrect K q) :
    toClassGroup K q x = 1 ↔
      ∃ I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ,
        ClassGroup.mk K I = 1 ∧ x = QuotientGroup.mk I := by
  constructor
  · intro hx
    induction x using Quotient.inductionOn with
    | h I =>
      exact ⟨I, by simpa only [toClassGroup, QuotientGroup.lift_mk] using hx, rfl⟩
  · rintro ⟨I, hI, rfl⟩
    simpa only [toClassGroup, QuotientGroup.lift_mk] using hI

/-- `P_𝔮` 含在主分式理想群里：`P_𝔮 ⊆ {主理想} ⊆ J`。

这把核的图景补全：`P_𝔮 ⊆ 主理想 ⊆ J`，两级商分别是 `核` 和 `ClassGroup`。 -/
theorem Pq_le_principal (q : Ideal (𝓞 K)) :
    Pq K q ≤ Subgroup.map (principalUnit K) ⊤ := by
  intro I hI
  rw [Pq, Subgroup.mem_map] at hI
  obtain ⟨α, -, rfl⟩ := hI
  exact Subgroup.mem_map.mpr ⟨α, Subgroup.mem_top α, rfl⟩

/-- 正确的特征类型：`Ĝ_𝔮 = Hom(Cl_𝔮, ℂ^×)`。 -/
abbrev RayCharCorrect (q : Ideal (𝓞 K)) := rayClassGroupCorrect K q →* ℂˣ

/-- 射线类群有限时，特征集也有限。

Mathlib 有 `Finite (L →* Rˣ)` 的实例（`instFiniteMonoidHomUnits`，要求 `L` 是
`LeftCancelMonoid`、`R` 是 `CommRing` 且 `IsDomain`），`L = rayClassGroupCorrect K q`、
`R = ℂ` 正好符合；只给 `[Finite (rayClassGroupCorrect K q)]` 就能直接 `inferInstance`，
不需要另外做 `Fintype`。 -/
theorem finite_rayCharCorrect (q : Ideal (𝓞 K))
    [Finite (rayClassGroupCorrect K q)] : Finite (RayCharCorrect K q) :=
  inferInstance

/-- 射线类群有限（作为**前提**使用，不是定理）。

对应论文第 108–110 行的 `h_𝔮 = |Cl_𝔮|`。标准结果 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`
说明的是标准射线类群的有限性；本文件里的 `rayClassGroupCorrect K q` 是无限群
（见文件头），所以 `RayClassFiniteCorrect` 只能作条件定理的假设。 -/
def RayClassFiniteCorrect (q : Ideal (𝓞 K)) : Prop :=
  Finite (rayClassGroupCorrect K q)

/-- 正确的射线类数 `h_𝔮 = |Cl_𝔮|`。

无限类型上 `Nat.card` 返回 `0`，这正是 `rayClassGroupCorrect K q` 的缺陷之一。 -/
noncomputable def rayClassNumberCorrect (q : Ideal (𝓞 K)) : ℕ :=
  Nat.card (rayClassGroupCorrect K q)

/-- 有限性给 `Fintype` 实例。

`Fintype` 是数据不是命题，所以用 `noncomputable def`（不能用 `theorem`）；
又因为实例合成找不到 `Fintype.ofFinite`，要显式传 `@Fintype.ofFinite _ h`。
标 `@[reducible]` 是为了让下游的类型类搜索能直接看穿它。 -/
@[reducible]
noncomputable def fintype_of_finite_correct (q : Ideal (𝓞 K))
    (h : RayClassFiniteCorrect K q) : Fintype (rayClassGroupCorrect K q) :=
  @Fintype.ofFinite _ h

/-- 非零理想的商环有限。

`Ideal.absNorm_ne_zero_iff` 是入口：`absNorm q ≠ 0 ↔ Finite (𝒪_K ⧸ q)`，
配 `Ideal.absNorm_eq_zero_iff`（`absNorm q = 0 ↔ q = ⊥`）。
注意它的完整签名还需要 `Nontrivial (𝓞 K)`、`Module.Free ℤ (𝓞 K)`、`IsDedekindDomain (𝓞 K)`
三个类型类，要显式 `haveI` 提供，否则实例合成找不到。 -/
theorem finite_quotient_of_ne_bot (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finite (𝓞 K ⧸ q) := by
  classical
  haveI : Nontrivial (𝓞 K) := inferInstance
  haveI : Module.Free ℤ (𝓞 K) := inferInstance
  haveI : IsDedekindDomain (𝓞 K) := inferInstance
  refine (Ideal.absNorm_ne_zero_iff q).mp ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact hq

/-- `(𝒪_K/𝔮)^×` 有限，即 `φ_K(𝔮)` 有限。 -/
theorem finite_units_quotient_of_ne_bot (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finite (𝓞 K ⧸ q)ˣ := by
  haveI := finite_quotient_of_ne_bot K q hq
  infer_instance

/-- 非主特征集 `{χ ≠ 1}`，即 `univ.erase 1`。

它必须定义上等于 `Finset.univ.erase 1`：`Hest.lean` 里有
`nonPrincipalCharsCorrect K q = Finset.univ.erase 1 := rfl`。 -/
noncomputable def nonPrincipalCharsCorrect (q : Ideal (𝓞 K))
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)] :
    Finset (RayCharCorrect K q) :=
  Finset.univ.erase 1

/-- 二次矩 `S_K(𝔮) = Σ_{χ ≠ 1} |L_K(1,χ)|²`。

定义上就是 `∑ χ ∈ nonPrincipalCharsCorrect, ‖LK χ‖ ^ 2`，
`Hest.lean` 的 `SK_eq_four_terms` 依赖这个 `rfl` 展开。 -/
noncomputable def SKCorrect (q : Ideal (𝓞 K))
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    (LK : RayCharCorrect K q → ℂ) : ℝ :=
  ∑ χ ∈ nonPrincipalCharsCorrect K q, ‖LK χ‖ ^ 2

/-- 主项：

```
mainTerm = h_𝔮·ζ_K(2)·∏_{𝔭|𝔮}(1 − 1/(N𝔭)²)
             − λ_K²·(φ_K(𝔮)/Q)²·(log Q + Σ_𝔮)²
```

与论文第 94–101 行方框公式逐项对应。 -/
noncomputable def mainTermCorrect (q : Ideal (𝓞 K)) : ℝ :=
  (rayClassNumberCorrect K q : ℝ) * zetaTwo K * eulerFactor K q
    - (lambdaK K) ^ 2 * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)) ^ 2
        * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) ^ 2

/-- 范数不超过 `x` 的非零整理想个数。

用 `Ideal.finite_setOf_absNorm_le`（范数有界的理想有限）取 `toFinset`，
再滤掉零理想。它给 `lemma_2_1` 提供真实的计数内容。 -/
noncomputable def idealCountUpTo (x : ℝ) : ℕ :=
  ((Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌊x⌋₊).toFinset.filter (· ≠ ⊥)).card

end Defs

/-! ## 二、通用代数与分析引理

这一节的结论都与数域无关，是模块 E、F 用到的通用零件。 -/

/-- **容斥恒等式**（论文第 350–368 行）：

```
∏_{i∈s} (1 − w i) = Σ_{t ⊆ s} (−1)^{|t|}·∏_{i∈t} w i
```

取 `s = {𝔭 ∣ 𝔮}`、`w 𝔭 = 1/N𝔭` 就得到 `∏(1 − 1/N𝔭)` 的展开。
证明直接用 Mathlib 的 `Finset.prod_one_add`（`∏(1 + f i) = Σ_{t ⊆ s} ∏_{i∈t} f i`），
取 `f = −w`，再用 `Finset.prod_neg` 提出 `(−1)^{|t|}`。 -/
theorem prod_one_sub_eq_sum_powerset {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    ∏ i ∈ s, (1 - w i) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ i ∈ t, w i := by
  calc ∏ i ∈ s, (1 - w i) = ∏ i ∈ s, (1 + (-w i)) := by
        refine Finset.prod_congr rfl ?_
        intro i _; ring
    _ = ∑ t ∈ s.powerset, ∏ i ∈ t, (-w i) := Finset.prod_one_add (s := s) (f := fun i => -w i)
    _ = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ i ∈ t, w i := by
        refine Finset.sum_congr rfl ?_
        intro t _
        rw [Finset.prod_neg]

/-- **`J_2` 的两个共同密度主项严格抵消**（论文第 581–586 行）。

若每类的差可写成 `M_C = c + D_C`（`c` 是共同密度项），则双线性型
```
card·Σ w_C·M_C − (Σ w_C)(Σ M_C)
```
与把 `M_C` 换成 `D_C` 后的表达式相等。 -/
theorem J2_main_term_cancels {ι : Type*} (s : Finset ι) (w M D : ι → ℝ) (c : ℝ)
    (hM : ∀ C ∈ s, M C = c + D C) :
    (s.card : ℝ) * (∑ C ∈ s, w C * M C) - (∑ C ∈ s, w C) * (∑ C ∈ s, M C)
      = (s.card : ℝ) * (∑ C ∈ s, w C * D C)
        - (∑ C ∈ s, w C) * (∑ C ∈ s, D C) := by
  have h1 : ∑ C ∈ s, w C * M C = c * (∑ C ∈ s, w C) + ∑ C ∈ s, w C * D C := by
    rw [show ∑ C ∈ s, w C * M C = ∑ C ∈ s, (w C * c + w C * D C) from
      Finset.sum_congr rfl fun C hC => by rw [hM C hC]; ring]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul]
    ring
  have h2 : ∑ C ∈ s, M C = (s.card : ℝ) * c + ∑ C ∈ s, D C := by
    rw [show ∑ C ∈ s, M C = ∑ C ∈ s, (c + D C) from Finset.sum_congr rfl hM]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  ring

/-- **单位根的共轭等于逆**。

`z ^ n = 1` 且 `n ≠ 0` ⟹ `conj z = z⁻¹`。
先由 `Complex.norm_eq_one_of_pow_eq_one` 得 `‖z‖ = 1`，
再用 `Complex.inv_eq_conj`（`‖z‖ = 1 → z⁻¹ = conj z`）。 -/
theorem conj_eq_inv_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n = 1) :
    conj z = z⁻¹ :=
  (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h hn)).symm

/-- 尾项积分 `∫_X^∞ x⁻² dx = 1/X`（论文第 606 行）。

先把被积函数逐点化成 `x^(-2)`（`Real.rpow_neg` + `Real.rpow_ofNat`），
再用 `integral_Ioi_rpow_of_lt`（`a = -2 < -1`）。 -/
theorem integral_Ioi_one_div_sq (X : ℝ) (hX : 0 < X) :
    ∫ x in Set.Ioi X, 1 / x ^ 2 = 1 / X := by
  have hcongr : ∀ x ∈ Set.Ioi X, (1 / x ^ 2 : ℝ) = x ^ (-2 : ℝ) := by
    intro x hx
    have hx0 : 0 < x := lt_trans hX hx
    rw [Real.rpow_neg hx0.le, Real.rpow_ofNat]
    simp [one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hX]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

/-- 尾项积分 `∫_X^∞ x^(-3/2) dx = 2/√X`（论文第 606 行）。

同样用 `integral_Ioi_rpow_of_lt`（`a = -3/2 < -1`），
再用 `Real.rpow_neg`、`Real.sqrt_eq_rpow` 把 `X^(-1/2)` 写成 `1/√X`。 -/
theorem integral_Ioi_rpow_neg_three_halves (X : ℝ) (hX : 0 < X) :
    ∫ x in Set.Ioi X, x ^ (-3 / 2 : ℝ) = 2 / Real.sqrt X := by
  rw [integral_Ioi_rpow_of_lt (a := -3 / 2) (by norm_num) hX]
  rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hX.le,
    ← Real.sqrt_eq_rpow]
  have hpos : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  field_simp

/-- **`I_1` 的 `δ` 项完全抵消**（论文第 502–514 行）。

代入 `U_C(Y) = U_C(X) + δ + e_C`（`δ` 与类无关），双线性型里 `δ` 项严格抵消，
只剩 `U_C(X)` 的平方项和误差项：

```
h·Σ U_X·U_Y − (Σ U_X)(Σ U_Y)
  = h·Σ U_X² − (Σ U_X)² + (h·Σ U_X·e − (Σ U_X)(Σ e))
``` -/
theorem I1_delta_cancels {ι : Type*} (s : Finset ι) (UX UY e : ι → ℝ) (δ : ℝ)
    (hUY : ∀ C ∈ s, UY C = UX C + δ + e C) :
    (s.card : ℝ) * (∑ C ∈ s, UX C * UY C) - (∑ C ∈ s, UX C) * (∑ C ∈ s, UY C)
      = (s.card : ℝ) * (∑ C ∈ s, UX C ^ 2) - (∑ C ∈ s, UX C) ^ 2
        + ((s.card : ℝ) * (∑ C ∈ s, UX C * e C)
            - (∑ C ∈ s, UX C) * (∑ C ∈ s, e C)) := by
  have hUXUY : ∑ C ∈ s, UX C * UY C
      = (∑ C ∈ s, UX C ^ 2) + δ * (∑ C ∈ s, UX C) + ∑ C ∈ s, UX C * e C := by
    rw [show ∑ C ∈ s, UX C * UY C
        = ∑ C ∈ s, (UX C ^ 2 + UX C * δ + UX C * e C) from
      Finset.sum_congr rfl fun C hC => by rw [hUY C hC]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul]
    ring
  have hsumUY : ∑ C ∈ s, UY C
      = (∑ C ∈ s, UX C) + (s.card : ℝ) * δ + ∑ C ∈ s, e C := by
    rw [show ∑ C ∈ s, UY C = ∑ C ∈ s, (UX C + δ + e C) from Finset.sum_congr rfl hUY]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hUXUY, hsumUY]
  ring

/-- **`I_2 + I_4` 恒等式**：

```
Σ L·conj(R(X)) = Σ L·conj(L) − Σ L·conj(P(X))
```

用 `L = P(X) + R(X)` 把 `R(X)` 解出来。这条恒等式说明 `I_2` 与 `I_4`
必须一起估，单项估计会多出 `h_𝔮` 倍。 -/
theorem I2_add_I4_identity {ι : Type*} (s : Finset ι) (L PX RX : ι → ℂ)
    (h : ∀ χ ∈ s, L χ = PX χ + RX χ) :
    (∑ χ ∈ s, L χ * conj (RX χ))
      = (∑ χ ∈ s, L χ * conj (L χ)) - (∑ χ ∈ s, L χ * conj (PX χ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro χ hχ
  have hR : RX χ = L χ - PX χ := by
    have h' := h χ hχ
    linear_combination -h'
  rw [hR, map_sub, mul_sub]

/-- **`I_1 + I_3` 恒等式**：

```
Σ P(Y)·conj(P(X)) + Σ R(Y)·conj(P(X)) = Σ L·conj(P(X))
```

与 `I2_add_I4_identity` 对偶：那条用 `L = P(X) + R(X)`、保持 `conj(R(X))`；
这条用 `L = P(Y) + R(Y)`、保持 `conj(P(X))`。 -/
theorem I1_add_I3_identity {ι : Type*} (s : Finset ι) (L PX PY RY : ι → ℂ)
    (h : ∀ χ ∈ s, L χ = PY χ + RY χ) :
    (∑ χ ∈ s, PY χ * conj (PX χ)) + (∑ χ ∈ s, RY χ * conj (PX χ))
      = ∑ χ ∈ s, L χ * conj (PX χ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro χ hχ
  rw [h χ hχ, add_mul]

/-- **特征和的类 Cauchy–Schwarz 界**：

若 `‖χ C‖ ≤ 1`，则
```
‖Σ_C χ(C)·Δ_C‖ ≤ √|s| · √(Σ_C ‖Δ_C‖²)。
```
证明：三角不等式 → 对实数用 `Real.sum_mul_le_sqrt_mul_sqrt` →
`Σ‖χ C‖² ≤ |s|` → 开方单调。

它本身无误，但代入 `Σ|Δ_C|² = O(x)` 后这个界不够用，
所以模块 F 的缺口仍然存在（这里只保留这个工具）。 -/
theorem char_sum_class_cauchy_schwarz {ι : Type*} (s : Finset ι)
    (χ Δ : ι → ℂ) (hχ : ∀ C ∈ s, ‖χ C‖ ≤ 1) :
    ‖∑ C ∈ s, χ C * Δ C‖
      ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ C ∈ s, ‖Δ C‖ ^ 2) := by
  have h1 : ‖∑ C ∈ s, χ C * Δ C‖ ≤ ∑ C ∈ s, ‖χ C‖ * ‖Δ C‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    exact Finset.sum_le_sum fun C _ => by rw [norm_mul]
  have h2 : ∑ C ∈ s, ‖χ C‖ * ‖Δ C‖
      ≤ Real.sqrt (∑ C ∈ s, ‖χ C‖ ^ 2) * Real.sqrt (∑ C ∈ s, ‖Δ C‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt s (fun C => ‖χ C‖) (fun C => ‖Δ C‖)
  have h3 : ∑ C ∈ s, ‖χ C‖ ^ 2 ≤ (s.card : ℝ) := by
    calc ∑ C ∈ s, ‖χ C‖ ^ 2 ≤ ∑ C ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum fun C hC => by
            nlinarith [hχ C hC, norm_nonneg (χ C)]
      _ = (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h4 : Real.sqrt (∑ C ∈ s, ‖χ C‖ ^ 2) ≤ Real.sqrt (s.card : ℝ) :=
    Real.sqrt_le_sqrt h3
  calc ‖∑ C ∈ s, χ C * Δ C‖ ≤ ∑ C ∈ s, ‖χ C‖ * ‖Δ C‖ := h1
    _ ≤ Real.sqrt (∑ C ∈ s, ‖χ C‖ ^ 2) * Real.sqrt (∑ C ∈ s, ‖Δ C‖ ^ 2) := h2
    _ ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ C ∈ s, ‖Δ C‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)

/-! ## 三、有限交换群特征的正交性（论文第 457–463 行）

这一组结果的核心是
`Σ_χ χ(a)·conj(χ(b)) = |Ĝ|·[a = b]`（这里写成 `Fintype.card (G →* ℂˣ)`，
它是特征群的阶，不是群本身的阶——两者相等需要另证 `card_monoidHom_units_eq`，
本文件不做）。 -/

/-- `conj(χ b) = (χ b)⁻¹`。

`χ b` 是单位根：`(χ b)^|G| = χ (b^|G|) = χ 1 = 1`，且 `|G| ≠ 0`，
所以由 `conj_eq_inv_of_pow_eq_one` 得共轭等于逆。 -/
theorem conj_char_eq_inv {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (b : G) :
    conj (χ b : ℂ) = (((χ b)⁻¹ : ℂˣ) : ℂ) := by
  have hpow : ((χ b : ℂ)) ^ Fintype.card G = 1 := by
    have h1 : (χ b) ^ Fintype.card G = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    simpa using congrArg Units.val h1
  rw [conj_eq_inv_of_pow_eq_one Fintype.card_ne_zero hpow]
  rw [← Units.val_inv_eq_inv_val]

/-- **非主特征的全类和为零**（论文第 402 行）：

`χ ≠ 1` ⟹ `Σ_{g∈G} χ(g) = 0`。

证明：`χ ≠ 1` 给出某个 `g₀` 使 `χ g₀ ≠ 1`（函数外延性，不需要分离点定理）。
用 `g ↦ g₀·g` 重指标得 `S = Σ χ(g₀g) = χ(g₀)·S`，
于是 `(1 − χ(g₀))·S = 0`，而 `χ(g₀) ≠ 1`。 -/
theorem sum_char_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ∑ g : G, (χ g : ℂ) = 0 := by
  classical
  have hex : ∃ g₀ : G, χ g₀ ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hχ (MonoidHom.ext fun g => Units.ext (by simpa using hcon g))
  obtain ⟨g₀, hg₀⟩ := hex
  have hfix : ∑ g : G, (χ (g₀ * g) : ℂ) = ∑ g : G, (χ g : ℂ) :=
    Fintype.sum_equiv (Equiv.mulLeft g₀) (fun g => (χ (g₀ * g) : ℂ))
      (fun g => (χ g : ℂ)) (fun g => rfl)
  have hprod : ∑ g : G, (χ (g₀ * g) : ℂ) = (χ g₀ : ℂ) * ∑ g : G, (χ g : ℂ) := by
    rw [show ∑ g : G, (χ (g₀ * g) : ℂ) = ∑ g : G, (χ g₀ : ℂ) * (χ g : ℂ) from
      Finset.sum_congr rfl fun g _ => by simp]
    rw [Finset.mul_sum]
  have key : ∑ g : G, (χ g : ℂ) = (χ g₀ : ℂ) * ∑ g : G, (χ g : ℂ) :=
    (hprod.symm.trans hfix).symm
  have hne : (1 : ℂ) - (χ g₀ : ℂ) ≠ 0 := by
    intro hz
    have h1 : (χ g₀ : ℂ) = 1 := (sub_eq_zero.mp hz).symm
    exact hg₀ (Units.ext h1)
  have hS : ((1 : ℂ) - (χ g₀ : ℂ)) * (∑ g : G, (χ g : ℂ)) = 0 := by
    rw [sub_mul, one_mul,
      show (∑ g : G, (χ g : ℂ)) - (χ g₀ : ℂ) * (∑ g : G, (χ g : ℂ)) = 0 from by
        rw [key.symm, sub_self]]
  exact (mul_eq_zero.mp hS).resolve_left hne

/-- **非主特征共轭的全类和为零**：

`Σ_g conj(χ g) = 0`。由 `conj(χ g) = (χ g)⁻¹ = χ(g⁻¹)`，
再用 `g ↦ g⁻¹` 重指标化回上一个定理。 -/
theorem sum_conj_char_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ∑ g : G, conj (χ g : ℂ) = 0 := by
  calc ∑ g : G, conj (χ g : ℂ)
      = ∑ g : G, ((χ g⁻¹ : ℂˣ) : ℂ) := by
        refine Finset.sum_congr rfl ?_
        intro g _
        rw [conj_char_eq_inv, map_inv]
    _ = ∑ g : G, (χ g : ℂ) :=
        Fintype.sum_equiv (Equiv.inv G) (fun g => ((χ g⁻¹ : ℂˣ) : ℂ))
          (fun g => (χ g : ℂ)) (fun g => rfl)
    _ = 0 := sum_char_eq_zero_of_ne_one χ hχ

/-- **特征分离点**：`g ≠ 1` ⟹ 存在 `χ : G →* ℂˣ` 使 `χ g ≠ 1`。

借 Mathlib 的加性版 `AddChar.exists_apply_ne_zero`
（`(∃ ψ : AddChar α ℂ, ψ a ≠ 1) ↔ a ≠ 0`），取 `α = Additive G`。
再把 `ℂ` 值的 `ψ` 提升成 `ℂˣ` 值的：`ψ a ^ |G| = ψ (|G| • a) = ψ 0 = 1`，
所以 `ψ a ≠ 0`（用 `AddChar.norm_apply` 更直接：`‖ψ a‖ = 1`）。
注意 `AddChar` 的定义域是加性写法、取值是乘性写法。 -/
theorem exists_char_apply_ne_one {G : Type*} [CommGroup G] [Fintype G] {g : G}
    (hg : g ≠ 1) : ∃ χ : G →* ℂˣ, χ g ≠ 1 := by
  classical
  have hne : (Additive.ofMul g : Additive G) ≠ 0 := by simpa using hg
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (α := Additive G)).mpr hne
  have hnonzero : ∀ a : Additive G, ψ a ≠ 0 := by
    intro a ha
    have h := AddChar.norm_apply ψ a
    rw [ha, norm_zero] at h
    exact zero_ne_one h
  refine ⟨{ toFun := fun g => Units.mk0 (ψ (Additive.ofMul g)) (hnonzero _)
            map_one' := by ext; simp
            map_mul' := by
              intro a b
              ext
              simp only [Units.val_mul, Units.val_mk0]
              rw [show Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b from rfl,
                AddChar.map_add_eq_mul] }, ?_⟩
  intro h
  have hval : ψ (Additive.ofMul g) = 1 := by
    have := congrArg Units.val h
    simpa using this
  exact hψ hval

/-- **正交性第一步**：

```
Σ_χ χ(h) = if h = 1 then |Ĝ| else 0
```

`h = 1` 时每项都是 1；`h ≠ 1` 时由特征分离点取 `ψ` 使 `ψ h ≠ 1`，
用 `χ ↦ ψ·χ` 重指标（`Equiv.mulLeft`）得 `S = ψ(h)·S`，故 `S = 0`。

`if h = 1` 出现在**定理陈述**里，所以必须有 `[DecidableEq G]`；
`classical` 战术补不了陈述里的 `Decidable` 实例。 -/
theorem sum_char_apply_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (h : G) :
    ∑ χ : G →* ℂˣ, (χ h : ℂ)
      = if h = 1 then (Fintype.card (G →* ℂˣ) : ℂ) else 0 := by
  classical
  by_cases hh : h = 1
  · subst hh
    rw [if_pos rfl]
    simp [Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hh]
    obtain ⟨ψ, hψ⟩ := exists_char_apply_ne_one hh
    have hreindex : ∑ χ : G →* ℂˣ, ((ψ * χ) h : ℂ) = ∑ χ : G →* ℂˣ, (χ h : ℂ) :=
      Fintype.sum_equiv (Equiv.mulLeft ψ) (fun χ => ((ψ * χ) h : ℂ))
        (fun χ => (χ h : ℂ)) (fun χ => rfl)
    have hprod : ∑ χ : G →* ℂˣ, ((ψ * χ) h : ℂ)
        = (ψ h : ℂ) * ∑ χ : G →* ℂˣ, (χ h : ℂ) := by
      rw [show ∑ χ : G →* ℂˣ, ((ψ * χ) h : ℂ)
          = ∑ χ : G →* ℂˣ, (ψ h : ℂ) * (χ h : ℂ) from
        Finset.sum_congr rfl fun χ _ => by simp [MonoidHom.mul_apply]]
      rw [Finset.mul_sum]
    have key : ∑ χ : G →* ℂˣ, (χ h : ℂ)
        = (ψ h : ℂ) * ∑ χ : G →* ℂˣ, (χ h : ℂ) :=
      (hprod.symm.trans hreindex).symm
    have hne : (1 : ℂ) - (ψ h : ℂ) ≠ 0 := by
      intro hz
      have h1 : (ψ h : ℂ) = 1 := (sub_eq_zero.mp hz).symm
      exact hψ (Units.ext h1)
    have hS : ((1 : ℂ) - (ψ h : ℂ)) * (∑ χ : G →* ℂˣ, (χ h : ℂ)) = 0 := by
      rw [sub_mul, one_mul,
        show (∑ χ : G →* ℂˣ, (χ h : ℂ)) - (ψ h : ℂ) * (∑ χ : G →* ℂˣ, (χ h : ℂ)) = 0 from by
          rw [key.symm, sub_self]]
    exact (mul_eq_zero.mp hS).resolve_left hne

/-- **完整特征正交性**（论文第 457–463 行、模块 A 核心）：

```
Σ_χ χ(a)·conj(χ(b)) = if a = b then |Ĝ| else 0
```

由 `conj(χ b) = (χ b)⁻¹` 和 `χ a·(χ b)⁻¹ = χ(a·b⁻¹)`，化成 `Σ_χ χ(a·b⁻¹)`，
再用 `sum_char_apply_eq`；`a·b⁻¹ = 1 ↔ a = b`（`mul_inv_eq_one`）。 -/
theorem sum_char_mul_conj_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (a b : G) :
    ∑ χ : G →* ℂˣ, (χ a : ℂ) * conj (χ b : ℂ)
      = if a = b then (Fintype.card (G →* ℂˣ) : ℂ) else 0 := by
  classical
  have hterm : ∀ χ : G →* ℂˣ,
      (χ a : ℂ) * conj (χ b : ℂ) = (χ (a * b⁻¹) : ℂ) := by
    intro χ
    rw [conj_char_eq_inv, ← Units.val_mul, ← map_inv, ← map_mul]
  rw [Finset.sum_congr rfl fun χ _ => hterm χ, sum_char_apply_eq (h := a * b⁻¹)]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [if_neg hab]
    rw [if_neg (fun h => hab (mul_inv_eq_one.mp h))]

/-- **`I_1` 的无条件对角化**（论文第 474–480 行）：

```
Σ_χ (Σ_a uY_a·χ(a))·conj(Σ_b uX_b·χ(b))
  = |Ĝ|·Σ_a uY_a·conj(uX_a)
```

若在定理陈述行里直接写 `RayCharCorrect K q`，缩写展开会造成类型统一超时；
所以这里用**泛型版**（`G` 是任意有限交换群），陈述行里不展开射线类群的定义链。

证明关键是求和重排：`Finset.sum_comm` **只交换前两层**，
所以要每层 `Finset.sum_congr` 之后立刻 `sum_comm`，逐层搭到
`Σ_a Σ_b Σ_χ`，再用 `sum_char_mul_conj_eq` 消掉内层、`Finset.sum_eq_single`
收成一个和。不要指望一次 `simp only` 找模式。 -/
theorem diagonalization_generic {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)] (uX uY : G → ℂ) :
    ∑ χ : G →* ℂˣ,
        (∑ a, uY a * (χ a : ℂ)) * conj (∑ b, uX b * (χ b : ℂ))
      = (Fintype.card (G →* ℂˣ) : ℂ) * ∑ a, uY a * conj (uX a) := by
  classical
  have hexp : ∀ χ : G →* ℂˣ,
      (∑ a, uY a * (χ a : ℂ)) * conj (∑ b, uX b * (χ b : ℂ))
        = ∑ a, ∑ b, (uY a * conj (uX b)) * ((χ a : ℂ) * conj (χ b : ℂ)) := by
    intro χ
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [map_mul]
    ring
  rw [Finset.sum_congr rfl fun χ _ => hexp χ]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  have hstep : ∀ a b : G,
      ∑ χ : G →* ℂˣ, (uY a * conj (uX b)) * ((χ a : ℂ) * conj (χ b : ℂ))
        = (uY a * conj (uX b))
            * (if a = b then (Fintype.card (G →* ℂˣ) : ℂ) else 0) := by
    intro a b
    rw [show ∑ χ : G →* ℂˣ, (uY a * conj (uX b)) * ((χ a : ℂ) * conj (χ b : ℂ))
        = (uY a * conj (uX b))
            * ∑ χ : G →* ℂˣ, ((χ a : ℂ) * conj (χ b : ℂ)) from
      (Finset.mul_sum (Finset.univ) (fun χ : G →* ℂˣ => ((χ a : ℂ) * conj (χ b : ℂ)))
        (uY a * conj (uX b))).symm]
    rw [sum_char_mul_conj_eq a b]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hstep a b]
  have hinner : ∀ a : G,
      ∑ b, (uY a * conj (uX b))
            * (if a = b then (Fintype.card (G →* ℂˣ) : ℂ) else 0)
        = (uY a * conj (uX a)) * (Fintype.card (G →* ℂˣ) : ℂ) := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b _ hba
      rw [if_neg (fun h : a = b => hba h.symm)]
      ring
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [Finset.sum_congr rfl fun a _ => hinner a]
  rw [← Finset.sum_mul]
  ring

/-! ## 四、射线类群上的特化

三条特化定理：把上一节的泛型结论用到 `rayClassGroupCorrect K q` 上。
这三条定理用的是非标准的 `J / P_𝔮`（不是 `I(𝔮)/P_𝔮`）。`StdBridge.lean` 里说明，
只有这三条与 `I1_diagonalized`、`I1_reduced_to_diagonal` 依赖这个非标准群，
其余零件都是泛型的。 -/

section RayClassLayer
variable (K : Type*) [Field K] [NumberField K]

/-- **`I_1` 的对角化**（带 `horth` 假设的版本）：

```
Σ_{χ} P_χ(Y)·conj(P_χ(X)) = |G|·Σ_C uY_C·uX_C
```

与 `diagonalization_generic` 的区别：右边的系数直接写成 `Fintype.card (rayClassGroupCorrect K q)`
（群阶），而正交性作为假设 `horth` 传入。这样避免了 `RayCharCorrect` 缩写展开
造成的类型统一超时。 -/
theorem char_sum_diagonalization_correct (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)] [DecidableEq (rayClassGroupCorrect K q)]
    [Fintype (RayCharCorrect K q)]
    (uX uY : rayClassGroupCorrect K q → ℂ)
    (horth : ∀ a b : rayClassGroupCorrect K q,
      ∑ χ : RayCharCorrect K q, (χ a : ℂ) * conj (χ b : ℂ)
        = if a = b then (Fintype.card (rayClassGroupCorrect K q) : ℂ) else 0) :
    ∑ χ : RayCharCorrect K q,
        (∑ a, uY a * (χ a : ℂ)) * conj (∑ b, uX b * (χ b : ℂ))
      = (Fintype.card (rayClassGroupCorrect K q) : ℂ) * ∑ a, uY a * conj (uX a) := by
  classical
  have hexp : ∀ χ : RayCharCorrect K q,
      (∑ a, uY a * (χ a : ℂ)) * conj (∑ b, uX b * (χ b : ℂ))
        = ∑ a, ∑ b, (uY a * conj (uX b)) * ((χ a : ℂ) * conj (χ b : ℂ)) := by
    intro χ
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [map_mul]
    ring
  rw [Finset.sum_congr rfl fun χ _ => hexp χ]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  have hstep : ∀ a b : rayClassGroupCorrect K q,
      ∑ χ : RayCharCorrect K q, (uY a * conj (uX b)) * ((χ a : ℂ) * conj (χ b : ℂ))
        = (uY a * conj (uX b))
            * (if a = b then (Fintype.card (rayClassGroupCorrect K q) : ℂ) else 0) := by
    intro a b
    rw [show ∑ χ : RayCharCorrect K q, (uY a * conj (uX b)) * ((χ a : ℂ) * conj (χ b : ℂ))
        = (uY a * conj (uX b))
            * ∑ χ : RayCharCorrect K q, ((χ a : ℂ) * conj (χ b : ℂ)) from
      (Finset.mul_sum (Finset.univ)
        (fun χ : RayCharCorrect K q => ((χ a : ℂ) * conj (χ b : ℂ)))
        (uY a * conj (uX b))).symm]
    rw [horth a b]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hstep a b]
  have hinner : ∀ a : rayClassGroupCorrect K q,
      ∑ b, (uY a * conj (uX b))
            * (if a = b then (Fintype.card (rayClassGroupCorrect K q) : ℂ) else 0)
        = (uY a * conj (uX a)) * (Fintype.card (rayClassGroupCorrect K q) : ℂ) := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b _ hba
      rw [if_neg (fun h : a = b => hba h.symm)]
      ring
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [Finset.sum_congr rfl fun a _ => hinner a]
  rw [← Finset.sum_mul]
  ring

/-- **双截断恒等式**（论文式 (4.2)）：

设每个非主特征满足 `L = P(Y) + R(Y)`、`conj(L) = conj(P(X)) + conj(R(X))`，则

```
Σ ‖L‖² = (Σ P(Y)·conj P(X)).re + (Σ P(Y)·conj R(X)).re
        + (Σ R(Y)·conj P(X)).re + (Σ R(Y)·conj R(X)).re
```

即 `S_K = I_1 + I_2 + I_3 + I_4`。证明逐项展开：`‖L‖² = L·conj L`，
代入两个分解式，乘开取实部。指标集 `s` 完全抽象，不需要群结构。 -/
theorem double_truncation_correct (q : Ideal (𝓞 K))
    (s : Finset (RayCharCorrect K q))
    (L PX PY RX RY : RayCharCorrect K q → ℂ)
    (h1 : ∀ χ ∈ s, L χ = PY χ + RY χ)
    (h2 : ∀ χ ∈ s, conj (L χ) = conj (PX χ) + conj (RX χ)) :
    ∑ χ ∈ s, Complex.normSq (L χ)
      = (∑ χ ∈ s, PY χ * conj (PX χ)).re
      + (∑ χ ∈ s, PY χ * conj (RX χ)).re
      + (∑ χ ∈ s, RY χ * conj (PX χ)).re
      + (∑ χ ∈ s, RY χ * conj (RX χ)).re := by
  have hterm : ∀ χ ∈ s, Complex.normSq (L χ)
      = (PY χ * conj (PX χ) + PY χ * conj (RX χ)
          + RY χ * conj (PX χ) + RY χ * conj (RX χ)).re := by
    intro χ hχ
    have hnsq : Complex.normSq (PY χ + RY χ)
        = ((PY χ + RY χ) * conj (PY χ + RY χ)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    have hcL : conj (PY χ + RY χ) = conj (PX χ) + conj (RX χ) := by
      rw [← h1 χ hχ]
      exact h2 χ hχ
    have hexp : (PY χ + RY χ) * (conj (PX χ) + conj (RX χ))
        = PY χ * conj (PX χ) + PY χ * conj (RX χ)
          + RY χ * conj (PX χ) + RY χ * conj (RX χ) := by ring
    rw [h1 χ hχ, hnsq, hcL, hexp]
  rw [Finset.sum_congr rfl hterm, ← Complex.re_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Complex.add_re, Complex.add_re, Complex.add_re]

/-- **`S_K` 的四项分解**：把 `double_truncation_correct` 的四个实数项
识别成 `I_1`–`I_4`，用存在量词写出：

```
∃ I1 I2 I3 I4, Σ‖L‖² = I1+I2+I3+I4 ∧ I1 = … ∧ I2 = … ∧ I3 = … ∧ I4 = …
```

这是 `hest` 的第一个合取项，证明只有两行：分解由 `double_truncation_correct`
直接给，四个 `I_j` 用 `rfl` 认出。 -/
theorem SK_correct_four_terms (q : Ideal (𝓞 K))
    (s : Finset (RayCharCorrect K q))
    (L PX PY RX RY : RayCharCorrect K q → ℂ)
    (h1 : ∀ χ ∈ s, L χ = PY χ + RY χ)
    (h2 : ∀ χ ∈ s, conj (L χ) = conj (PX χ) + conj (RX χ)) :
    ∃ I1 I2 I3 I4 : ℝ,
      (∑ χ ∈ s, Complex.normSq (L χ)) = I1 + I2 + I3 + I4
      ∧ I1 = (∑ χ ∈ s, PY χ * conj (PX χ)).re
      ∧ I2 = (∑ χ ∈ s, PY χ * conj (RX χ)).re
      ∧ I3 = (∑ χ ∈ s, RY χ * conj (PX χ)).re
      ∧ I4 = (∑ χ ∈ s, RY χ * conj (RX χ)).re :=
  ⟨_, _, _, _, double_truncation_correct K q s L PX PY RX RY h1 h2, rfl, rfl, rfl, rfl⟩

end RayClassLayer

/-! ## 五、公理审计

下面抽查主要结论依赖的公理。预期输出只有 Lean 自带的
`propext`、`Classical.choice`、`Quot.sound`，没有额外的公理。 -/

#print axioms principalUnit_mem_ker
#print axioms toClassGroup_surjective
#print axioms sum_char_eq_zero_of_ne_one
#print axioms sum_char_mul_conj_eq
#print axioms diagonalization_generic
#print axioms double_truncation_correct
#print axioms char_sum_diagonalization_correct
#print axioms SK_correct_four_terms
#print axioms prod_one_sub_eq_sum_powerset
#print axioms I1_delta_cancels
#print axioms integral_Ioi_one_div_sq
#print axioms finite_quotient_of_ne_bot

end RayClassHeckeMoment

open Ideal NumberField


/-
# 标准射线类群 `Cl_𝔮 = I(𝔮)/P_𝔮`

## 为什么 `J/P_𝔮` 不能用

`rayClassGroupCorrect` 把射线类群写成

```
rayClassGroupCorrect K q = J / P_𝔮,      J = 全部分式理想
```

**这个群是无限的**。原因很直接：`P_𝔮` 的元素在 `𝔭 ∣ 𝔮` 处的赋值恒为 `0`
（因为 `α ≡ 1 (mod 𝔮)` 推出 `α` 在 `𝔭` 处是单位），所以「在固定 `𝔭 ∣ 𝔮` 处的
赋值指数」`I ↦ v_𝔭(I)` 穿过商 `J/P_𝔮`，而它在 `J` 上取遍所有整数。
于是 `J/P_𝔮` 满射到 `ℤ`，无限。

本文件把这个论证完整形式化：`infinite_rayClassGroupCorrect`。

## 正确做法

标准射线类群用 **与 `𝔮` 互素的分式理想** 作分子：

```
Cl_𝔮 = I(𝔮) / P_𝔮
```

`I(𝔮)` 由 `Ifrac K q` 定义：在每个 `𝔭 ∣ 𝔮` 处 `FractionalIdeal.count = 0`。
此时 `|I(𝔮)/P_𝔮| = h_K·φ_K(𝔮)·w_𝔮/w_K` 有限。

## 文件内容

- `IsCoprimeTo`、`Ifrac`：与 `𝔮` 互素的分式理想子群 `I(𝔮)`；
- `rayClassGroupStd`：标准射线类群 `Cl_𝔮 = I(𝔮)/P_𝔮`；
- `count_principalUnit`：`count K 𝔭 (α) = -v_𝔭(α)`，连接因子分解与赋值；
- `Pq_le_Ifrac`：`P_𝔮 ⊆ I(𝔮)`，说明这个商确实是 `I(𝔮)/P_𝔮`；
- `Ifrac_inf_principal_eq_map_KS`：`I(𝔮)` 里的主理想恰是 `K^S` 的像；
- `infinite_rayClassGroupCorrect`：`J/P_𝔮` 无限（这就是分子换成 `I(𝔮)` 的理由）；
- `finite_KS_quot`：**`K^S/U_𝔮` 有限**（约化到 `∏_{𝔭∣𝔮} 𝒪_K/𝔭^{n_𝔭}`）；
- `finite_rayClassGroupStd`：**标准射线类群有限**。

## 本文件不证基数公式

基数公式 `Nat.card (rayClassGroupStd K q) = h_K·φ_K(𝔮)·w_𝔮/w_K` 不在本文件证明。
它需要把 `KSQuotToKer` 做成同构（这里的有限性证明只用了满射），再把 `K^S/U_𝔮`
的基数算成 `φ_K(𝔮)·w_𝔮`、核的其余部分算成 `h_K`。
-/



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 与 `𝔮` 互素的分式理想 -/

/-- 分式理想 `I` 与 `𝔮` 互素：在每个整除 `𝔮` 的素理想处赋值为 `0`。

赋值用 `FractionalIdeal.count`（Mathlib 的 `v_𝔭(I)`）表达。 -/
def IsCoprimeTo (q : Ideal (𝓞 K)) (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Prop :=
  ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p.asIdeal ∣ q →
    FractionalIdeal.count K p I = 0

/-- 分式理想单位群的元素（非零分式理想）在 `FractionalIdeal` 里非零。 -/
theorem units_val_ne_zero (X : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    (X : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
  intro h
  have h2 : (X : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
      * (X⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [h, zero_mul] at h2
  exact zero_ne_one h2

/-- **与 `𝔮` 互素的分式理想构成的子群** `I(𝔮)`。

这是得到有限群的关键：分母从「全部分式理想 `J`」换成 `I(𝔮)`。 -/
noncomputable def Ifrac (q : Ideal (𝓞 K)) :
    Subgroup (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ where
  carrier := {I | IsCoprimeTo K q (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)}
  one_mem' := by
    intro p _
    exact FractionalIdeal.count_one K p
  mul_mem' := by
    intro I J hI hJ p hp
    show FractionalIdeal.count K p
      ((I * J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0
    rw [Units.val_mul, FractionalIdeal.count_mul K p (units_val_ne_zero K I)
      (units_val_ne_zero K J), hI p hp, hJ p hp, add_zero]
  inv_mem' := by
    intro I hI p hp
    show FractionalIdeal.count K p
      ((I⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hI p hp, neg_zero]

/-- **`I(𝔮)` 对更大的模数更小**：`𝔮₁ ∣ 𝔮₂` 时 `I(𝔮₂) ⊆ I(𝔮₁)`。 -/
theorem Ifrac_anti {q₁ q₂ : Ideal (𝓞 K)} (h : q₂ ∣ q₁) : Ifrac K q₁ ≤ Ifrac K q₂ := by
  intro I hI p hp
  exact hI p (dvd_trans hp h)

/-- **标准射线类群** `Cl_𝔮 = I(𝔮)/P_𝔮`。 -/
noncomputable abbrev rayClassGroupStd (q : Ideal (𝓞 K)) : Type _ :=
  ↥(Ifrac K q) ⧸ (Pq K q).subgroupOf (Ifrac K q)

/-- `rayClassGroupStd` 的群结构（商群的群结构）。 -/
noncomputable instance instCommGroupRayClassGroupStd (q : Ideal (𝓞 K)) :
    CommGroup (rayClassGroupStd K q) := by
  unfold rayClassGroupStd
  infer_instance

/-! ## `count` 与 `𝔭`-进赋值的关系 -/

open Classical in
/-- **主分式理想 `(α)` 在 `𝔭` 处的赋值指数**：`count` 等于 `-v_𝔭(α)` 的加法形式。

证明用 `𝔭`-进赋值在 `Kˣ` 上的乘法同态 `valuationOfNeZero`
（`Mathlib.RingTheory.DedekindDomain.SelmerGroup`），它把 `α` 写成
`sec α = (a, b)` 后取 `-A_a + A_b`，而 `(α)·(b) = (a)` 给出
`count (α) = A_a - A_b`，两者互为相反数。 -/
theorem count_principalUnit (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (α : Kˣ) :
    FractionalIdeal.count K p
        ((principalUnit K α : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
      = -(p.valuationOfNeZero α).toAdd := by
  classical
  set M := nonZeroDivisors (𝓞 K) with hM
  set a : 𝓞 K := (IsLocalization.sec M (α : K)).1 with ha
  set b : M := (IsLocalization.sec M (α : K)).2 with hb
  -- `α = mk' a b`
  have hab : IsLocalization.mk' K a (b : M) = (α : K) := by
    simpa [a, b] using IsLocalization.mk'_sec (M := M) (S := K) (α : K)
  have ha0 : a ≠ 0 := by
    have := IsLocalization.sec_fst_ne_zero (M := M) (S := K) α.ne_zero
    simpa [a] using this
  have hb0 : (b : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  -- 关键等式：`(α) * (b) = (a)`
  have hkey : FractionalIdeal.spanSingleton M (α : K) *
        ((Ideal.span {(b : 𝓞 K)} : Ideal (𝓞 K)) : FractionalIdeal M K)
      = ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal M K) := by
    rw [← hab, IsFractionRing.mk'_eq_div,
      FractionalIdeal.coeIdeal_span_singleton (S := M) (P := K) (b : 𝓞 K),
      FractionalIdeal.coeIdeal_span_singleton (S := M) (P := K) a,
      FractionalIdeal.spanSingleton_mul_spanSingleton (S := M)]
    congr 1
    have hmapb : algebraMap (𝓞 K) K (b : 𝓞 K) ≠ 0 := by
      intro h
      exact hb0 (IsFractionRing.injective (𝓞 K) K (by rw [h, map_zero]))
    field_simp
  -- 两边取 `count`
  have hspan_ne : FractionalIdeal.spanSingleton M (α : K) ≠ 0 := by
    rw [FractionalIdeal.spanSingleton_ne_zero_iff]
    exact α.ne_zero
  have hb_bot : (Ideal.span {(b : 𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hb0
  have ha_bot : (Ideal.span {a} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact ha0
  have hb_ne : ((Ideal.span {(b : 𝓞 K)} : Ideal (𝓞 K)) : FractionalIdeal M K) ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero]
    exact hb_bot
  have ha_ne : ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal M K) ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero]
    exact ha_bot
  have hb_nz : Ideal.span {(b : 𝓞 K)} ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hb_bot
  have ha_nz : Ideal.span {a} ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using ha_bot
  have hcount := congrArg (FractionalIdeal.count K p) hkey
  rw [FractionalIdeal.count_mul K p hspan_ne hb_ne,
    FractionalIdeal.count_coe K p hb_nz,
    FractionalIdeal.count_coe K p ha_nz] at hcount
  -- 展开 `valuationOfNeZeroToFun`
  have hval : (p.valuationOfNeZero α).toAdd
      = -((Associates.mk p.asIdeal).count
            (Associates.mk (Ideal.span {a})).factors : ℤ)
        + ((Associates.mk p.asIdeal).count
            (Associates.mk (Ideal.span {(b : 𝓞 K)})).factors : ℤ) := by
    show (Multiplicative.toAdd (p.valuationOfNeZeroToFun α)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroToFun]
    simp only [a, b, toAdd_ofAdd]
    ring
  have hcount' : FractionalIdeal.count K p (FractionalIdeal.spanSingleton M (α : K))
      = ((Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ)
        - ((Associates.mk p.asIdeal).count
            (Associates.mk (Ideal.span {(b : 𝓞 K)})).factors : ℤ) := by
    linarith
  change FractionalIdeal.count K p (FractionalIdeal.spanSingleton M (α : K))
      = -(p.valuationOfNeZero α).toAdd
  rw [hval, hcount']
  ring

/-! ## `P_𝔮 ⊆ I(𝔮)` -/

/-- **`P_𝔮` 含在 `I(𝔮)` 中**。

这是「`I(𝔮)/P_𝔮` 是正确商」的必要条件：`α ≡ 1 (mod 𝔮)` 时 `α` 在 `𝔭 ∣ 𝔮`
处是单位，所以主理想 `(α)` 与 `𝔮` 互素。 -/
theorem Pq_le_Ifrac (q : Ideal (𝓞 K)) : Pq K q ≤ Ifrac K q := by
  intro I hI
  obtain ⟨α, hαU, rfl⟩ := Subgroup.mem_map.mp hI
  intro p hp
  rw [count_principalUnit K p α]
  have hval : p.valuation K α = 1 := (hαU p hp).1
  have hcoe : (p.valuationOfNeZero α : WithZero (Multiplicative ℤ)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq, hval]
  have hone : p.valuationOfNeZero α = 1 := WithZero.coe_inj.mp hcoe
  rw [hone]
  simp

/-- `count` 在 `α` 处为零 ⟹ `α` 在 `𝔭` 处是单位。 -/
theorem valuation_eq_one_of_count_principalUnit_eq_zero
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (α : Kˣ)
    (h : FractionalIdeal.count K p
      ((principalUnit K α : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0) :
    p.valuation K α = 1 := by
  rw [count_principalUnit K p α] at h
  have h1 : (p.valuationOfNeZero α).toAdd = 0 := by linarith
  have h2 : p.valuationOfNeZero α = 1 := by
    rw [← ofAdd_toAdd (p.valuationOfNeZero α), h1, ofAdd_zero]
  calc p.valuation K α
      = (p.valuationOfNeZero α : WithZero (Multiplicative ℤ)) := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq]
    _ = 1 := by rw [h2]; rfl

/-! ## 主理想部分：`I(𝔮) ∩ P = P(K^S)` -/

/-- **`(α)` 与 `𝔮` 互素当且仅当 `α` 是 `𝔮`-单位**（`α ∈ K^S`）。

这是把有限性的「主理想部分」约化到 `K^S` 的关键一步。 -/
theorem principalUnit_mem_Ifrac_iff (q : Ideal (𝓞 K)) (α : Kˣ) :
    (principalUnit K α : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) ∈ Ifrac K q
      ↔ α ∈ KS K q := by
  constructor
  · intro h p hp
    exact valuation_eq_one_of_count_principalUnit_eq_zero K p α (h p hp)
  · intro h p hp
    rw [count_principalUnit K p α]
    have hval : p.valuation K α = 1 := h p hp
    have hcoe : (p.valuationOfNeZero α : WithZero (Multiplicative ℤ)) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq, hval]
    have hone : p.valuationOfNeZero α = 1 := WithZero.coe_inj.mp hcoe
    rw [hone]
    simp

/-- **`I(𝔮)` 里的主理想恰是 `K^S` 的像**：

```
I(𝔮) ⊓ P = P(K^S),     P = 全部分式理想里的主理想子群
```

所以 `I(𝔮)/P_𝔮` 的「主理想部分」是 `K^S/(U_𝔮·O_K^×)`，
而「类群部分」落在有限的 `Cl_K` 里。这正是有限性的整体图景。 -/
theorem Ifrac_inf_principal_eq_map_KS (q : Ideal (𝓞 K)) :
    Ifrac K q ⊓ Subgroup.map (principalUnit K) ⊤
      = Subgroup.map (principalUnit K) (KS K q) := by
  ext I
  constructor
  · rintro ⟨hIf, hP⟩
    obtain ⟨α, -, rfl⟩ := Subgroup.mem_map.mp hP
    exact Subgroup.mem_map.mpr
      ⟨α, (principalUnit_mem_Ifrac_iff K q α).mp hIf, rfl⟩
  · intro h
    obtain ⟨α, hαKS, rfl⟩ := Subgroup.mem_map.mp h
    exact ⟨(principalUnit_mem_Ifrac_iff K q α).mpr hαKS,
      Subgroup.mem_map.mpr ⟨α, Subgroup.mem_top α, rfl⟩⟩

/-! ## 商群 `J/P_𝔮` 是无限群 -/

/-- 固定素理想 `𝔭` 处的赋值指数，作为分式理想单位群的乘法同态
`J →* Multiplicative ℤ`。 -/
noncomputable def countHom (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (FractionalIdeal.count K p
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
  map_one' := by
    show Multiplicative.ofAdd
      (FractionalIdeal.count K p (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) = 1
    rw [FractionalIdeal.count_one, ofAdd_zero]
  map_mul' I J := by
    show Multiplicative.ofAdd (FractionalIdeal.count K p
      ((I * J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
      = Multiplicative.ofAdd (FractionalIdeal.count K p
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
        * Multiplicative.ofAdd (FractionalIdeal.count K p
          (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
    rw [Units.val_mul, FractionalIdeal.count_mul K p (units_val_ne_zero K I)
      (units_val_ne_zero K J), ofAdd_add]

/-- 赋值指数在 `P_𝔮` 上恒为零，所以可以下降到商 `J/P_𝔮`。 -/
noncomputable def countQuot (q : Ideal (𝓞 K))
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hp : p.asIdeal ∣ q) :
    rayClassGroupCorrect K q →* Multiplicative ℤ :=
  QuotientGroup.lift (Pq K q) (countHom K p) (by
    intro I hI
    show countHom K p I = 1
    show Multiplicative.ofAdd (FractionalIdeal.count K p
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) = 1
    rw [Pq_le_Ifrac K q hI p hp, ofAdd_zero])

/-- 非零整理想 `𝔭`（作为不可逆元的理想）在单位群里的像。 -/
noncomputable def primeUnit (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
  FractionalIdeal.mk0 K ⟨p.asIdeal, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.zero_eq_bot]
    exact p.ne_bot⟩

/-- `primeUnit p` 的赋值指数是 `1`。 -/
theorem countHom_primeUnit (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    countHom K p (primeUnit K p) = Multiplicative.ofAdd 1 := by
  show Multiplicative.ofAdd (FractionalIdeal.count K p
    ((primeUnit K p : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) = Multiplicative.ofAdd 1
  congr 1
  show FractionalIdeal.count K p
    ((FractionalIdeal.mk0 K ⟨p.asIdeal, _⟩ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 1
  rw [FractionalIdeal.coe_mk0]
  exact FractionalIdeal.count_self K p

/-- **赋值指数在旧商群上满射**，于是旧商群无限。

对任意整数 `k`，`(𝔭)^k` 的类给出赋值指数 `k`（负指数用单位群的逆）。
`K = ℚ(i)`、`𝔮 = (1+i)` 这类例子就是「密度差 2 倍」的来源。 -/
theorem countQuot_surjective (q : Ideal (𝓞 K))
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hp : p.asIdeal ∣ q) :
    Function.Surjective (countQuot K q p hp) := by
  intro m
  refine ⟨QuotientGroup.mk ((primeUnit K p) ^ (m.toAdd)), ?_⟩
  show countHom K p ((primeUnit K p) ^ (m.toAdd)) = m
  rw [map_zpow, countHom_primeUnit, ← ofAdd_zsmul]
  rw [show ((m.toAdd : ℤ) • (1 : ℤ)) = m.toAdd from by simp]
  exact ofAdd_toAdd m

/-- **`rayClassGroupCorrect K q = J/P_𝔮` 是无限群**。

只要 `𝔮` 被某个素理想 `𝔭` 整除，赋值指数 `I ↦ v_𝔭(I)` 就给出满射
`J/P_𝔮 → ℤ`，所以 `J/P_𝔮` 无限。

这就是必须把分子从 `J` 换成 `I(𝔮)` 的理由。 -/
theorem infinite_rayClassGroupCorrect (q : Ideal (𝓞 K))
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hp : p.asIdeal ∣ q) :
    Infinite (rayClassGroupCorrect K q) :=
  Infinite.of_surjective (countQuot K q p hp) (countQuot_surjective K q p hp)

/-- 非零非单位的整理想一定有素理想因子。 -/
theorem exists_prime_dvd_of_ne_bot_ne_top (q : Ideal (𝓞 K))
    (hbot : q ≠ ⊥) (htop : q ≠ ⊤) :
    ∃ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p.asIdeal ∣ q := by
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal q htop
  have hMbot : M ≠ ⊥ := by
    intro h
    exact hbot (le_bot_iff.mp (h ▸ hle))
  exact ⟨⟨M, hMmax.isPrime, hMbot⟩, Ideal.dvd_iff_le.mpr hle⟩

/-- **`J/P_𝔮` 对任意非零非单位的 `𝔮` 都是无限的**。

这说明 `J/P_𝔮` 不能当射线类群用：它对每个真非零模数都无限，
而标准射线类群 `I(𝔮)/P_𝔮` 才是有限群。 -/
theorem infinite_rayClassGroupCorrect_of_ne (q : Ideal (𝓞 K))
    (hbot : q ≠ ⊥) (htop : q ≠ ⊤) :
    Infinite (rayClassGroupCorrect K q) := by
  obtain ⟨p, hp⟩ := exists_prime_dvd_of_ne_bot_ne_top K q hbot htop
  exact infinite_rayClassGroupCorrect K q p hp

/-! ## 有限性的整体图景

下面的证明分四步，完全绕开了「把 `α ∈ K^×` 约化到 `𝒪_K/𝔮`」这个 Mathlib 缺口：

1. **单素理想逼近**（`exists_intValuation_sub_le_of_valuation_eq_one`）：
   `α` 在 `𝔭` 处是单位时，对任意 `n ≥ 1` 有 `a ∈ 𝒪_K` 使 `α ≡ a (mod 𝔭^n)`；
2. **约化映射**（`redMap`）：`K^S → ∏_{𝔭∣𝔮} 𝒪_K/𝔭^{n_𝔭}`。
   它不必是群同态；纤维性质就够了：约化相同 ⟹ `α/β ≡ 1 (mod 𝔮)`；
3. 于是 `K^S/U_𝔮` 注入有限乘积，**`K^S/U_𝔮` 有限**（`finite_KS_quot`）；
4. **射线类群有限**：`toClassGroupStd : I(𝔮)/P_𝔮 → Cl_K` 的核是 `K^S/U_𝔮`
   的商（`KSQuotToKer_surjective`），`Cl_K` 已由 Mathlib 证明有限，
   于是 `Finite (rayClassGroupStd)`（`finite_rayClassGroupStd`）。
-/

/-! ## 单素理想逼近（有限性的核心工具） -/

open Classical in
/-- **单素理想逼近**：`α` 在 `𝔭` 处是单位（`v_𝔭(α) = 1`）时，对 `n ≥ 1`
存在 `a ∈ 𝒪_K` 使 `v_𝔭(α - a) ≤ exp(-n)`，即 `α ≡ a (mod 𝔭^n)`。

证明：写 `α·d = a₀`（`d ∉ 𝔭`），在 `𝒪_K/𝔭^n` 里把 `d` 取逆得 `e`，
则 `a = a₀·e` 就是逼近元。 -/
theorem exists_intValuation_sub_le_of_valuation_eq_one
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (α : K) (hα : p.valuation K α = 1) :
    ∃ a : 𝓞 K, p.valuation K (α - algebraMap (𝓞 K) K a)
      ≤ WithZero.exp (-(n : ℤ)) := by
  classical
  -- `α = n₀ / d`，`d ∉ 𝔭`
  obtain ⟨n₀, d, hd⟩ := p.exists_primeCompl_mul_eq_of_integer α (le_of_eq hα)
  -- `d` 在 `𝒪_K/𝔭^n` 中可逆
  have hunit : IsUnit (Ideal.Quotient.mk (p.asIdeal ^ n) (d : 𝓞 K)) :=
    Ideal.Quotient.isUnit_mk_pow_of_notMem (n := n) (x := (d : 𝓞 K)) p.asIdeal d.2
  -- 取逆元的代表 `e`
  let u : (𝓞 K ⧸ (p.asIdeal ^ n))ˣ := hunit.unit
  have hu : ((u : (𝓞 K ⧸ (p.asIdeal ^ n))ˣ) : 𝓞 K ⧸ (p.asIdeal ^ n))
      = Ideal.Quotient.mk (p.asIdeal ^ n) (d : 𝓞 K) := IsUnit.unit_spec hunit
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective
    (((u)⁻¹ : (𝓞 K ⧸ (p.asIdeal ^ n))ˣ) : 𝓞 K ⧸ (p.asIdeal ^ n))
  have hmul : Ideal.Quotient.mk (p.asIdeal ^ n) (e * (d : 𝓞 K)) = 1 := by
    rw [map_mul, he, ← hu]
    simp
  -- `e·d ≡ 1 (mod 𝔭^n)`
  have hmem : e * (d : 𝓞 K) - 1 ∈ p.asIdeal ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [map_sub, map_one, hmul, sub_self]
  have hdvd : p.asIdeal ^ n ∣ Ideal.span {e * (d : 𝓞 K) - 1} :=
    Ideal.dvd_span_singleton.mpr hmem
  have hint : p.intValuation (e * (d : 𝓞 K) - 1) ≤ WithZero.exp (-(n : ℤ)) :=
    (p.intValuation_le_pow_iff_dvd (e * (d : 𝓞 K) - 1) n).mpr hdvd
  -- `α - n₀·e = -α·(e·d - 1)`
  refine ⟨n₀ * e, ?_⟩
  have hkey : α - algebraMap (𝓞 K) K (n₀ * e)
      = -(α * algebraMap (𝓞 K) K (e * (d : 𝓞 K) - 1)) := by
    have hd' : algebraMap (𝓞 K) K n₀ = α * algebraMap (𝓞 K) K (d : 𝓞 K) := hd.symm
    simp only [map_mul, map_sub, map_one]
    rw [hd']
    ring
  rw [hkey, Valuation.map_neg, Valuation.map_mul, hα, one_mul,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact hint

/-- `𝔭 ∣ 𝔮` 时 `multIn 𝔮 𝔭 > 0`（重数非零）。 -/
theorem multIn_ne_zero_of_dvd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hp : p.asIdeal ∣ q) :
    multIn K q p.asIdeal ≠ 0 := by
  have hqne : q ≠ 0 := by simpa [Ideal.zero_eq_bot] using hq
  obtain ⟨q₀, hq₀mem, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hqne p.irreducible hp
  have heq : q₀ = p.asIdeal := (associated_iff_eq.mp hassoc).symm
  show (UniqueFactorizationMonoid.factors q).count p.asIdeal ≠ 0
  rw [← heq]
  exact Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr hq₀mem)

/-! ## 约化映射与 `K^S/U_𝔮` 的有限性 -/

open Classical in
/-- 每个 `α ∈ K^S` 在每个 `𝔭^{n_𝔭}` 处的逼近元（任取）。 -/
noncomputable def approxAt (q : Ideal (𝓞 K)) (α : ↥(KS K q))
    (p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q}) : 𝓞 K :=
  Classical.choose (exists_intValuation_sub_le_of_valuation_eq_one K p.1
    (multIn K q p.1.asIdeal) ((α : Kˣ) : K) (α.2 p.1 p.2))

/-- 逼近元的逼近性质。 -/
theorem approxAt_spec (q : Ideal (𝓞 K)) (α : ↥(KS K q))
    (p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q}) :
    p.1.valuation K (((α : Kˣ) : K) - algebraMap (𝓞 K) K (approxAt K q α p))
      ≤ WithZero.exp (-(multIn K q p.1.asIdeal : ℤ)) :=
  Classical.choose_spec (exists_intValuation_sub_le_of_valuation_eq_one K p.1
    (multIn K q p.1.asIdeal) ((α : Kˣ) : K) (α.2 p.1 p.2))

/-- 模 `𝔭^{n_𝔭}` 的约化（只作为函数使用，不需要是群同态）。 -/
noncomputable def redAt (q : Ideal (𝓞 K)) (α : ↥(KS K q))
    (p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q}) :
    𝓞 K ⧸ (p.1.asIdeal ^ multIn K q p.1.asIdeal) :=
  Ideal.Quotient.mk _ (approxAt K q α p)

/-- 约化映射 `K^S → ∏_{𝔭∣𝔮} 𝒪_K/𝔭^{n_𝔭}`。 -/
noncomputable def redMap (q : Ideal (𝓞 K)) (α : ↥(KS K q)) :
    ∀ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q},
      𝓞 K ⧸ (p.1.asIdeal ^ multIn K q p.1.asIdeal) :=
  fun p => redAt K q α p

open Classical in
/-- **约化的纤维性质**：`α, β ∈ K^S` 在每个 `𝔭^{n_𝔭}` 处约化相同，
则 `α/β ≡ 1 (mod 𝔮)`，即 `α/β ∈ U_𝔮`。

这是有限性的实质：`K^S/U_𝔮` 因此注入到有限乘积 `∏_{𝔭∣𝔮} 𝒪_K/𝔭^{n_𝔭}` 里。 -/
theorem redMap_eq_imp_div_mem_Uq (q : Ideal (𝓞 K)) (α β : ↥(KS K q))
    (h : redMap K q α = redMap K q β) :
    ((α : Kˣ) / (β : Kˣ)) ∈ Uq K q := by
  intro p hp
  -- 约化相同 ⟹ `A ≡ B (mod 𝔭^{n_𝔭})`
  have hred : (Ideal.Quotient.mk (p.asIdeal ^ multIn K q p.asIdeal))
        (approxAt K q α ⟨p, hp⟩)
      = (Ideal.Quotient.mk (p.asIdeal ^ multIn K q p.asIdeal))
        (approxAt K q β ⟨p, hp⟩) :=
    congrFun h ⟨p, hp⟩
  have hmem : approxAt K q α ⟨p, hp⟩ - approxAt K q β ⟨p, hp⟩
      ∈ p.asIdeal ^ multIn K q p.asIdeal := Ideal.Quotient.eq.mp hred
  -- 三个逼近误差的估值界
  have hAA := approxAt_spec K q α ⟨p, hp⟩
  have hBB := approxAt_spec K q β ⟨p, hp⟩
  have hAB : p.valuation K (algebraMap (𝓞 K) K (approxAt K q α ⟨p, hp⟩)
        - algebraMap (𝓞 K) K (approxAt K q β ⟨p, hp⟩))
      ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := by
    have hdvd : p.asIdeal ^ multIn K q p.asIdeal
        ∣ Ideal.span {approxAt K q α ⟨p, hp⟩ - approxAt K q β ⟨p, hp⟩} :=
      Ideal.dvd_span_singleton.mpr hmem
    have h2 := (p.intValuation_le_pow_iff_dvd
      (approxAt K q α ⟨p, hp⟩ - approxAt K q β ⟨p, hp⟩)
      (multIn K q p.asIdeal)).mpr hdvd
    rw [← map_sub (algebraMap (𝓞 K) K),
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact h2
  have hBB' : p.valuation K (algebraMap (𝓞 K) K (approxAt K q β ⟨p, hp⟩) - ((β : Kˣ) : K))
      ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := by
    rw [show algebraMap (𝓞 K) K (approxAt K q β ⟨p, hp⟩) - ((β : Kˣ) : K)
        = -(((β : Kˣ) : K) - algebraMap (𝓞 K) K (approxAt K q β ⟨p, hp⟩)) by ring,
      Valuation.map_neg]
    exact hBB
  -- 三角不等式：`α - β` 也是 `𝔭^{n_𝔭}` 的倍数（在 `K` 里）
  have htri : p.valuation K (((α : Kˣ) : K) - ((β : Kˣ) : K))
      ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := by
    have hkey : ((α : Kˣ) : K) - ((β : Kˣ) : K)
        = (((α : Kˣ) : K) - algebraMap (𝓞 K) K (approxAt K q α ⟨p, hp⟩))
          + (algebraMap (𝓞 K) K (approxAt K q α ⟨p, hp⟩)
              - algebraMap (𝓞 K) K (approxAt K q β ⟨p, hp⟩))
          + (algebraMap (𝓞 K) K (approxAt K q β ⟨p, hp⟩) - ((β : Kˣ) : K)) := by ring
    rw [hkey]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hBB')
    exact le_trans (Valuation.map_add _ _ _) (max_le hAA hAB)
  constructor
  · -- `v_𝔭(α/β) = 1`
    rw [Units.val_div_eq_div_val, Valuation.map_div, α.2 p hp, β.2 p hp]
    simp
  · -- `v_𝔭(α/β - 1) ≤ exp(-n)`
    rw [Units.val_div_eq_div_val]
    have hkey : ((α : Kˣ) : K) / ((β : Kˣ) : K) - 1 = (((α : Kˣ) : K) - ((β : Kˣ) : K)) / ((β : Kˣ) : K) := by
      field_simp
    rw [hkey, Valuation.map_div, β.2 p hp]
    calc p.valuation K ((((α : Kˣ) : K) - ((β : Kˣ) : K))) / 1
        = p.valuation K ((((α : Kˣ) : K) - ((β : Kˣ) : K))) := div_one _
      _ ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := htri

/-- **`K^S/U_𝔮` 有限**。

因为约化映射的纤维落在 `U_𝔮` 的陪集里，`K^S/U_𝔮` 注入到有限乘积
`∏_{𝔭∣𝔮} 𝒪_K/𝔭^{n_𝔭}` 中。 -/
theorem finite_KS_quot (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finite (↥(KS K q) ⧸ (Uq K q).subgroupOf (KS K q)) := by
  classical
  have hq0 : q ≠ 0 := by simpa [Ideal.zero_eq_bot] using hq
  -- 指标集：`𝔭 ∣ 𝔮` 的素理想，有限
  haveI hfin : Fintype {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q} :=
    (Ideal.finite_factors (R := 𝓞 K) (I := q) hq0).fintype
  -- 每个因子 `𝒪_K/𝔭^{n_𝔭}` 有限
  haveI hfac : ∀ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q},
      Finite (𝓞 K ⧸ (p.1.asIdeal ^ multIn K q p.1.asIdeal)) := by
    intro p
    apply finite_quotient_of_ne_bot K
    exact pow_ne_zero _ (by simpa [Ideal.zero_eq_bot] using p.1.ne_bot)
  haveI hpi : Finite (∀ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q},
      𝓞 K ⧸ (p.1.asIdeal ^ multIn K q p.1.asIdeal)) := inferInstance
  refine Finite.of_injective
    (fun x : ↥(KS K q) ⧸ (Uq K q).subgroupOf (KS K q) => redMap K q (Quotient.out x)) ?_
  intro x y hxy
  rw [← Quotient.out_eq x, ← Quotient.out_eq y, QuotientGroup.eq]
  have hdiv := redMap_eq_imp_div_mem_Uq K q (Quotient.out y) (Quotient.out x) hxy.symm
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

/-! ## 从 `K^S/U_𝔮` 到射线类群的有限性 -/

/-- `K^S → I(𝔮)`：`α ↦ (α)`。 -/
noncomputable def KSToIfrac (q : Ideal (𝓞 K)) : ↥(KS K q) →* ↥(Ifrac K q) where
  toFun α := ⟨principalUnit K (α : Kˣ),
    (principalUnit_mem_Ifrac_iff K q (α : Kˣ)).mpr α.2⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' α β := by
    apply Subtype.ext
    exact map_mul (principalUnit K) (α : Kˣ) (β : Kˣ)

/-- `K^S → I(𝔮)/P_𝔮`：`α ↦ (α)` 的类。 -/
noncomputable def KSToStd (q : Ideal (𝓞 K)) :
    ↥(KS K q) →* rayClassGroupStd K q :=
  (QuotientGroup.mk' ((Pq K q).subgroupOf (Ifrac K q))).comp (KSToIfrac K q)

/-- `I(𝔮)/P_𝔮` 到普通理想类群的同态。 -/
noncomputable def toClassGroupStd (q : Ideal (𝓞 K)) :
    rayClassGroupStd K q →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift ((Pq K q).subgroupOf (Ifrac K q))
    ((ClassGroup.mk K).comp (Ifrac K q).subtype)
    (by
      intro x hx
      exact MonoidHom.mem_ker.mp (Pq_le_ker K q hx))

/-- `K^S` 到 `toClassGroupStd` 的核的映射（类群部分是平凡的）。 -/
noncomputable def KSToKer (q : Ideal (𝓞 K)) :
    ↥(KS K q) →* ↥(toClassGroupStd K q).ker :=
  MonoidHom.codRestrict (KSToStd K q) (toClassGroupStd K q).ker
    (by
      intro α
      rw [MonoidHom.mem_ker]
      show toClassGroupStd K q (KSToStd K q α) = 1
      simp only [KSToStd, toClassGroupStd, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.lift_mk]
      exact MonoidHom.mem_ker.mp (principalUnit_mem_ker K (α : Kˣ)))

/-- **`K^S/U_𝔮 → ker(toClassGroupStd)`**。 -/
noncomputable def KSQuotToKer (q : Ideal (𝓞 K)) :
    (↥(KS K q) ⧸ (Uq K q).subgroupOf (KS K q)) →*
      ↥(toClassGroupStd K q).ker :=
  QuotientGroup.lift ((Uq K q).subgroupOf (KS K q)) (KSToKer K q)
    (by
      intro u hu
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      show KSToStd K q u = 1
      simp only [KSToStd, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff (KSToIfrac K q u)).mpr
        (Subgroup.mem_map.mpr ⟨(u : Kˣ), hu, rfl⟩))

/-- **`ker(toClassGroupStd)` 是 `K^S/U_𝔮` 的商**：每个核元素都是某个
`α ∈ K^S` 的主理想 `(α)` 的类。 -/
theorem KSQuotToKer_surjective (q : Ideal (𝓞 K)) :
    Function.Surjective (KSQuotToKer K q) := by
  intro y
  -- 把 `y` 提升到 `I(𝔮)`
  obtain ⟨x, hx⟩ :=
    QuotientGroup.mk_surjective (s := (Pq K q).subgroupOf (Ifrac K q)) y.1
  -- 核条件 ⟹ `x` 是主理想
  have hpk : ClassGroup.mk K (x : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) = 1 := by
    have h2 : toClassGroupStd K q (QuotientGroup.mk x) = 1 := by
      rw [show QuotientGroup.mk x = y.1 from hx]
      exact y.2
    simpa only [toClassGroupStd, QuotientGroup.lift_mk] using h2
  have hprin := ClassGroup.mk_eq_one_iff.mp hpk
  obtain ⟨a, ha⟩ :=
    (FractionalIdeal.isPrincipal_iff ((x : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K)).mp hprin
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, FractionalIdeal.spanSingleton_zero] at ha
    exact units_val_ne_zero K x ha
  let u : Kˣ := Units.mk0 a ha0
  have hx_eq : (x : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) = principalUnit K u := by
    apply Units.ext
    rw [ha]
    rfl
  have huKS : u ∈ KS K q := by
    have hxIf : (x : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) ∈ Ifrac K q := x.2
    rw [hx_eq] at hxIf
    exact (principalUnit_mem_Ifrac_iff K q u).mp hxIf
  refine ⟨QuotientGroup.mk (⟨u, huKS⟩ : ↥(KS K q)), ?_⟩
  -- 归约到 `KSToStd` 上的等式
  have hif : KSToIfrac K q ⟨u, huKS⟩ = x := by
    apply Subtype.ext
    exact hx_eq.symm
  have hKSStd : KSToStd K q ⟨u, huKS⟩ = y.1 := by
    unfold KSToStd
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, hif]
    exact hx
  apply Subtype.ext
  show ((KSQuotToKer K q (QuotientGroup.mk (⟨u, huKS⟩ : ↥(KS K q)))) :
    rayClassGroupStd K q) = y.1
  unfold KSQuotToKer
  rw [QuotientGroup.lift_mk]
  show ((KSToKer K q ⟨u, huKS⟩ : ↥(toClassGroupStd K q).ker) : rayClassGroupStd K q) = y.1
  unfold KSToKer
  rw [MonoidHom.codRestrict_apply]
  exact hKSStd

/-- **`toClassGroupStd` 的核有限**（由 `K^S/U_𝔮` 有限）。 -/
theorem finite_ker_toClassGroupStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finite ↥(toClassGroupStd K q).ker := by
  haveI : Finite (↥(KS K q) ⧸ (Uq K q).subgroupOf (KS K q)) := finite_KS_quot K q hq
  exact Finite.of_surjective (KSQuotToKer K q) (KSQuotToKer_surjective K q)

/-- **标准射线类群有限**。

证明：`rayClassGroupStd` 的类群部分落在有限的 `Cl_K` 里，
主理想部分由 `K^S/U_𝔮` 控制（`finite_KS_quot`）。

不需要 `IsTotallyComplex` 或 `finrank = 2`——它对任意数域、任意 `𝔮 ≠ 0` 都成立。 -/
theorem finite_rayClassGroupStd_of_ne_bot (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finite (rayClassGroupStd K q) := by
  rw [MonoidHom.finite_iff_finite_ker_range (toClassGroupStd K q)]
  constructor
  · exact finite_ker_toClassGroupStd K q hq
  · haveI : Fintype (ClassGroup (𝓞 K)) := inferInstance
    exact Finite.of_injective (fun x : ↥(toClassGroupStd K q).range =>
      (x : ClassGroup (𝓞 K))) Subtype.val_injective

/-- **`IsTotallyComplex`、`finrank = 2` 时标准射线类群 `I(𝔮)/P_𝔮` 有限**。

前提 `IsTotallyComplex` 与 `finrank = 2` 在本证明中没有用到（结论对任意数域成立），
保留它们是为了与定理 1.1 的假设一致。 -/
theorem finite_rayClassGroupStd [IsTotallyComplex K] (_hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : Finite (rayClassGroupStd K q) :=
  finite_rayClassGroupStd_of_ne_bot K q hq

end RayClassHeckeMoment
