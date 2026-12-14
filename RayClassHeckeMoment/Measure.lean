import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic
import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.DiscGeneral
import RayClassHeckeMoment.Geometry
import RayClassHeckeMoment.MixedSpaceComplex

/-! # `Measure`：测度归一化与统一直径界 -/

open Ideal NumberField NumberField.mixedEmbedding
open MeasureTheory
open Module
open NumberField NumberField.mixedEmbedding
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical nonZeroDivisors
open scoped Classical nonZeroDivisors InnerProductSpace RealInnerProductSpace


/-
# 测度归一化与实例搬运

本文件把引理 2.1 的直径界证成了**抽象形式**：

```lean
exists_basis_diameter_bound (hgram : ∀ b, span ℤ (range b) = L →
    covol² = ‖b 0‖²‖b 1‖² - ⟪b 0, b 1⟫²) ... : ∃ b, ...
```

它离「实例化到 `mixedSpace K`」还差两块：

1. **测度归一化**：`covolume_sq_eq_gram` 需要假设「正交归一基的基本域体积为 `1`」。
   在标准欧氏空间 `ℂ` 上这条是 Mathlib 的 `OrthonormalBasis.volume_parallelepiped`，
   本文件第一节把它落成定理，于是 `ℂ` 上不再有任何额外假设。
2. **实例钻石**：`mixedSpace K` 的范数（乘积上确界范数）与 `InnerProductSpace.ofNorm`
   造出的内积实例在语法上不匹配，几何直接写在 `mixedSpace K` 里会撞实例钻石。
   本文件把几何全部搬到 `ℂ`：先证 `mixedSpace K` 与 `ℂ` 的等距同构**保持协体积**，
   再把 `ℂ` 上拿到的直径界沿等距搬回去，最后拼成 `HasSmallDiameterBasis`。

## 本文件的结构

* 第一节：`ℂ` 上的测度归一化（`volume_real_fundamentalDomain_orthonormalBasis_complex`），
  以及由此得到的两条 `ℂ` 版结论
  `covolume_sq_eq_gram_complex`、`exists_basis_diameter_bound_complex`。
* 第二节：等距同构保持协体积。核心是「任意基的基本域体积与它在 `ℂ` 中像的基本域体积相等」，
  用 `stdBasis`（Mathlib 给出的、基本域体积恰为 `1` 的标准基）作参照基，配合行列式换基公式。
* 第三节：把 `ℂ` 上的直径界搬回 `mixedSpace K`，拼出 `HasSmallDiameterBasis`。
* 第四节：公理检查（文件末尾）。
-/


set_option maxHeartbeats 400000


namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 一、`w_𝔮` 与它的单位子群 -/

/-- 把非零整理想看成可逆分式理想（复用 `MobiusAssembly` 里的定义）。 -/
noncomputable def fracUnit (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  toFractionalIdealUnit K I hI

/-- `fracUnit` 的底层分式理想就是该整理想。 -/
theorem coe_fracUnit (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (Units.val (fracUnit I hI) : FractionalIdeal (𝓞 K)⁰ K) =
      (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [fracUnit, toFractionalIdealUnit]
  exact FractionalIdeal.coe_mk0 K _

/-- 整数环的单位群到 `K^×` 的沿 `algebraMap` 的映射。 -/
noncomputable def unitsInKHom : (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K).toMonoidHom

omit [NumberField K] in
/-- 该同态的像就是 `unitsInK`。 -/
theorem unitsInK_eq_range :
    unitsInK K = (unitsInKHom (K := K)).range := by
  rw [unitsInK, MonoidHom.range_eq_map]
  rfl

/-- `unitsInKHom` 是单射（`𝒪_K → K` 是单射）。 -/
theorem unitsInKHom_injective : Function.Injective (unitsInKHom (K := K)) := by
  intro a b h
  have h' : algebraMap (𝓞 K) K (a : 𝓞 K) = algebraMap (𝓞 K) K (b : 𝓞 K) := by
    simpa [unitsInKHom] using congrArg Units.val h
  exact Units.ext (IsFractionRing.injective (𝓞 K) K h')

omit [NumberField K] in
/-- 整数环里单位取逆后沿 `algebraMap` 就是取逆。 -/
theorem algebraMap_units_inv (u : (𝓞 K)ˣ) :
    algebraMap (𝓞 K) K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) =
      (algebraMap (𝓞 K) K (u : 𝓞 K))⁻¹ := by
  have hmul : algebraMap (𝓞 K) K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u : 𝓞 K)) = 1 := by
    rw [Units.inv_mul, map_one]
  rw [map_mul] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

/-- 单位生成的主分式理想是 `1`：`(u) = 1`。 -/
theorem spanSingleton_algebraMap_unit (u : (𝓞 K)ˣ) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1 := by
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]

/-- `w_𝔮` 所计数的单位子群：`u ∈ 𝒪_K^×` 且 `u ≡ 1 (mod 𝔮)`。 -/
noncomputable def wqUnits (q : Ideal (𝓞 K)) : Subgroup (𝓞 K)ˣ where
  carrier := {u | IsOneMod K q (algebraMap (𝓞 K) K (u : 𝓞 K))}
  one_mem' := by
    show IsOneMod K q (algebraMap (𝓞 K) K (((1 : (𝓞 K)ˣ) : 𝓞 K)))
    simpa using isOneMod_one K q
  mul_mem' := by
    intro u v hu hv
    show IsOneMod K q (algebraMap (𝓞 K) K (((u * v : (𝓞 K)ˣ) : 𝓞 K)))
    simpa using isOneMod_mul K q hu hv
  inv_mem' := by
    intro u hu
    show IsOneMod K q (algebraMap (𝓞 K) K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)))
    rw [algebraMap_units_inv]
    exact isOneMod_inv K q (by
      intro h0
      have h1 : (u : 𝓞 K) = 0 :=
        IsFractionRing.injective (𝓞 K) K (by rw [h0, map_zero])
      exact Units.ne_zero u h1) hu

/-- `wqUnits` 正是 `unitsInKHom` 下 `Uq` 的原像。 -/
theorem wqUnits_eq_comap (q : Ideal (𝓞 K)) :
    wqUnits q = Subgroup.comap (unitsInKHom (K := K)) (Uq K q) := by
  ext u
  show IsOneMod K q (algebraMap (𝓞 K) K (u : 𝓞 K)) ↔
    IsOneMod K q (((Units.map (algebraMap (𝓞 K) K).toMonoidHom) u : Kˣ) : K)
  simp

/-- **目标 1：`w_𝔮` 等于「`u ≡ 1 (mod 𝔮)` 的整体单位」子群的基数。** -/
theorem card_wqUnits (q : Ideal (𝓞 K)) : Nat.card ↥(wqUnits q) = wq K q := by
  have hinj : Function.Injective (unitsInKHom (K := K)) := unitsInKHom_injective
  have hsplit : (Uq K q ⊓ unitsInK K : Subgroup Kˣ) =
      Subgroup.map (unitsInKHom (K := K))
        (Subgroup.comap (unitsInKHom (K := K)) (Uq K q)) := by
    rw [Subgroup.map_comap_eq, unitsInK_eq_range, inf_comm]
  calc Nat.card ↥(wqUnits q)
      = Nat.card ↥(Subgroup.comap (unitsInKHom (K := K)) (Uq K q)) := by rw [wqUnits_eq_comap]
    _ = Nat.card ↥(Subgroup.map (unitsInKHom (K := K))
          (Subgroup.comap (unitsInKHom (K := K)) (Uq K q))) :=
        Nat.card_congr (Subgroup.equivMapOfInjective
          (Subgroup.comap (unitsInKHom (K := K)) (Uq K q)) (unitsInKHom (K := K)) hinj)
    _ = Nat.card ↥(Uq K q ⊓ unitsInK K) := by rw [hsplit]
    _ = wq K q := rfl

/-! ## 二、射线类代表 `𝔟` 与格 `𝔮𝔟⁻¹` -/

section Coset

variable (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥)

/-- 论文里的 `Λ = 𝔮𝔟⁻¹`（分式理想的乘法写法）。 -/
noncomputable def rayCoset : FractionalIdeal (𝓞 K)⁰ K :=
  (fracUnit q hq : FractionalIdeal (𝓞 K)⁰ K) *
    ((fracUnit b hb : FractionalIdeal (𝓞 K)⁰ K))⁻¹

/-- `Λ · 𝔟 = 𝔮`。 -/
theorem rayCoset_mul_b :
    rayCoset q b hq hb * (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) =
      (fracUnit q hq : FractionalIdeal (𝓞 K)⁰ K) := by
  simp [rayCoset]

/-- `rayCoset` 与 `rayLattice` 是同一个分式理想。 -/
theorem rayLattice_coe_eq_rayCoset :
    (Units.val (rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K) =
      rayCoset q b hq hb := by
  rw [rayLattice_coe]
  simp [rayCoset, fracUnit, toFractionalIdealUnit]

end Coset

/-! ## 三、`α ↦ (α)𝔟` 与射线类：核心对应 -/

section Core

variable (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥)

/-- 非零整理想的射线类就是它的分式理想单位在商群里的类。 -/
theorem rayClassOfIdeal_of_ne_zero (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    rayClassOfIdeal K q I = QuotientGroup.mk (fracUnit I hI) := by
  rw [rayClassOfIdeal, dif_neg hI]
  rfl

/-- **论文第 165 行**：`α - 1 ∈ 𝔮𝔟⁻¹` 时 `(α)𝔟` 是整理想。

证明：对任意 `z ∈ 𝔟`，`(α-1)z ∈ 𝔮 ⊆ 𝒪_K`、`z ∈ 𝒪_K`，所以
`αz = (α-1)z + z ∈ 𝒪_K`；用 `FractionalIdeal.spanSingleton_mul_le_iff`
把元素层面的整性翻成理想包含。 -/
theorem spanSingleton_mul_le_one_of_mem_rayCoset {α : K}
    (h : α - 1 ∈ rayCoset q b hq hb) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
      (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  rw [FractionalIdeal.spanSingleton_mul_le_iff]
  intro z hz
  have hmem1 : (α - 1) * z ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h1 : (α - 1) * z ∈ rayCoset q b hq hb *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) :=
      FractionalIdeal.mul_mem_mul h hz
    rw [rayCoset_mul_b, coe_fracUnit q hq] at h1
    exact FractionalIdeal.coeIdeal_le_one h1
  have hmem2 : z ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h2 : z ∈ (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) := hz
    rw [coe_fracUnit b hb] at h2
    exact FractionalIdeal.coeIdeal_le_one h2
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).mp hmem1
  obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).mp hmem2
  have hkey : α * z = (α - 1) * z + z := by ring
  rw [hkey]
  exact (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).mpr
    ⟨r + s, by rw [map_add, hr, hs]⟩

/-- `α ≠ 0` 且 `α ≡ 1 (mod 𝔮)` 时，`(α)𝔟` 落在 `𝔟` 的射线类里。 -/
theorem rayClassOfIdeal_eq_of_isOneMod {α : K} (hα0 : α ≠ 0) (hα : IsOneMod K q α)
    {a : Ideal (𝓞 K)} (ha : a ≠ 0)
    (h : (Units.val (fracUnit a ha) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassOfIdeal K q a = rayClassOfIdeal K q b := by
  rw [rayClassOfIdeal_of_ne_zero (q := q) a ha,
    rayClassOfIdeal_of_ne_zero (q := q) b hb]
  have hunit : fracUnit a ha = principalUnit K (Units.mk0 α hα0) * fracUnit b hb := by
    apply Units.ext
    show (Units.val (fracUnit a ha) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K)
    exact h
  have hp : principalUnit K (Units.mk0 α hα0) ∈ Pq K q :=
    Subgroup.mem_map.mpr ⟨Units.mk0 α hα0, by simpa using hα, rfl⟩
  have hpq : fracUnit a ha * (fracUnit b hb)⁻¹ ∈ Pq K q := by
    rw [hunit]
    simpa using hp
  refine QuotientGroup.eq.mpr ?_
  have hmem : (fracUnit a ha)⁻¹ * fracUnit b hb ∈ Pq K q := by
    have h1 := (Pq K q).inv_mem hpq
    rwa [mul_inv_rev, inv_inv, mul_comm] at h1
  exact hmem

/-- **反方向**：若整理想 `𝔞` 与 `𝔟` 同属一个射线类，则 `𝔞 = (α)𝔟`，其中
`α ≠ 0` 且 `α ≡ 1 (mod 𝔮)`。

证明：由商群的定义，`𝔞𝔟⁻¹` 是 `P(𝔮)` 里的类，即某个满足同余的主理想。 -/
theorem exists_alpha_of_rayClass_eq {a : Ideal (𝓞 K)} (ha : a ≠ 0)
    (h : rayClassOfIdeal K q a = rayClassOfIdeal K q b) :
    ∃ α : K, α ≠ 0 ∧ IsOneMod K q α ∧
      (Units.val (fracUnit a ha) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
          (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [rayClassOfIdeal_of_ne_zero (q := q) a ha,
    rayClassOfIdeal_of_ne_zero (q := q) b hb] at h
  unfold rayClassGroupCorrect at h
  rw [QuotientGroup.eq] at h
  obtain ⟨u, hu, hu'⟩ := Subgroup.mem_map.mp h
  refine ⟨((u⁻¹ : Kˣ) : K), Units.ne_zero u⁻¹, ?_, ?_⟩
  · exact (Uq K q).inv_mem hu
  · have h1 : fracUnit a ha * principalUnit K u = fracUnit b hb := by
      rw [hu']
      simp
    have h2 : fracUnit a ha = (principalUnit K u)⁻¹ * fracUnit b hb := by
      have hpq : (principalUnit K u)⁻¹ * (fracUnit a ha * principalUnit K u) =
          fracUnit a ha := by
        rw [mul_comm (fracUnit a ha) (principalUnit K u), ← mul_assoc, inv_mul_cancel, one_mul]
      rw [← hpq, h1]
    calc (Units.val (fracUnit a ha) : FractionalIdeal (𝓞 K)⁰ K)
        = Units.val ((principalUnit K u)⁻¹ * fracUnit b hb) := by rw [h2]
      _ = Units.val (principalUnit K u⁻¹) *
            Units.val (fracUnit b hb) := by rw [Units.val_mul, ← map_inv]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (((u⁻¹ : Kˣ)) : K) *
            Units.val (fracUnit b hb) := rfl

/-- **纤维的结构**：同一个理想的两个生成元只差一个 `w_𝔮` 里的单位。

这是论文第 166–168 行「每个整理想恰好对应 `w_𝔮` 个 `α`」的实质内容。 -/
theorem exists_wqUnit_of_same_ideal {α β : K} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hα : IsOneMod K q α) (hβ : IsOneMod K q β)
    (h : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ β) :
    ∃ c : ↥(wqUnits q), α = algebraMap (𝓞 K) K (((c : (𝓞 K)ˣ)) : 𝓞 K) * β := by
  obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h.symm
  have hz' : α = algebraMap (𝓞 K) K (z : 𝓞 K) * β := by
    rw [← hz, Units.smul_def, Algebra.smul_def]
  refine ⟨⟨z, ?_⟩, hz'⟩
  show IsOneMod K q (algebraMap (𝓞 K) K (z : 𝓞 K))
  have hratio : IsOneMod K q (α / β) :=
    quotient_isOneMod K q (Units.mk0 α hα0) (Units.mk0 β hβ0)
      (by simpa using hα) (by simpa using hβ)
  have hval : α / β = algebraMap (𝓞 K) K (z : 𝓞 K) := by
    rw [hz']
    exact mul_div_cancel_right₀ _ hβ0
  rw [← hval]
  exact hratio

end Core

/-! ## 四、混合空间范数平方：与理想范数的桥 -/

/-- 单位 `u ∈ 𝒪_K^×` 的混合空间范数是 `1`。

用 `mixedEmbedding.norm`（各素位贡献的乘积）中转：它是乘性幺半群同态，
而 `mixedEmbedding.norm_unit` 说明单位取值为 `1`。 -/
theorem norm_mixedEmbedding_unit
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (u : (𝓞 K)ˣ) :
    ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))‖ = 1 := by
  have hsq : mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))) =
      ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))‖ ^ 2 :=
    mixedEmbedding_norm_eq_norm_sq h1 h2 _
  have hnorm : mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))) = 1 :=
    mixedEmbedding.norm_unit u
  have hsq1 : ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))‖ ^ 2 = 1 := by
    rw [← hsq]; exact hnorm
  have hnn : 0 ≤ ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))‖ := norm_nonneg _
  nlinarith [hsq1]

/-- 乘上整体单位不改变混合空间范数平方。 -/
theorem normsq_mul_unit
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (u : (𝓞 K)ˣ) (α : K) :
    ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K) * α)‖ ^ 2 =
      ‖mixedEmbedding K α‖ ^ 2 := by
  rw [← mixedEmbedding_norm_eq_norm_sq h1 h2 (algebraMap (𝓞 K) K (u : 𝓞 K) * α),
    ← mixedEmbedding_norm_eq_norm_sq h1 h2 α]
  rw [map_mul (mixedEmbedding K), map_mul]
  rw [mixedEmbedding.norm_unit u, one_mul]

/-- 乘上整体单位不改变混合空间范数。 -/
theorem norm_mixedEmbedding_mul_unit
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (u : (𝓞 K)ˣ) (α : K) :
    ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K) * α)‖ = ‖mixedEmbedding K α‖ := by
  have hsq := normsq_mul_unit h1 h2 u α
  have hnn1 : 0 ≤ ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K) * α)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖mixedEmbedding K α‖ := norm_nonneg _
  nlinarith

/-- **范数桥**：`(α)𝔟` 的范数等于 `|α|² · N𝔟`。 -/
theorem absNorm_eq_normsq_mul
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (b : Ideal (𝓞 K)) (hb : b ≠ ⊥)
    {a : Ideal (𝓞 K)} (ha : a ≠ 0) {α : K}
    (h : (Units.val (fracUnit a ha) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K)) :
    (Ideal.absNorm a : ℝ) = ‖mixedEmbedding K α‖ ^ 2 * (Ideal.absNorm b : ℝ) := by
  have hbnorm : FractionalIdeal.absNorm
      (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) = (Ideal.absNorm b : ℚ) := by
    rw [coe_fracUnit, FractionalIdeal.coeIdeal_absNorm]
  have hanorm : FractionalIdeal.absNorm
      (Units.val (fracUnit a ha) : FractionalIdeal (𝓞 K)⁰ K) = (Ideal.absNorm a : ℚ) := by
    rw [coe_fracUnit, FractionalIdeal.coeIdeal_absNorm]
  have hkey : (Ideal.absNorm a : ℚ) =
      |Algebra.norm ℚ α| * (Ideal.absNorm b : ℚ) := by
    rw [← hanorm, h, map_mul, FractionalIdeal.absNorm_span_singleton, hbnorm]
  have hcast : (Ideal.absNorm a : ℝ) =
      ((|Algebra.norm ℚ α| : ℚ) : ℝ) * (Ideal.absNorm b : ℝ) := by
    have := congrArg (fun t : ℚ => (t : ℝ)) hkey
    push_cast at this ⊢
    linarith
  have hnorm : ((|Algebra.norm ℚ α| : ℚ) : ℝ) = ‖mixedEmbedding K α‖ ^ 2 := by
    rw [← mixedEmbedding.norm_eq_norm α, ← mixedEmbedding_norm_eq_norm_sq h1 h2 α]
  rw [hcast, hnorm]

/-- **界面的翻译**：`N((α)𝔟) ≤ x` 等价于 `|α|² ≤ x/N𝔟`。 -/
theorem absNorm_le_iff_normsq_le
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (b : Ideal (𝓞 K)) (hb : b ≠ ⊥)
    {a : Ideal (𝓞 K)} (ha : a ≠ 0) {α : K}
    (h : (Units.val (fracUnit a ha) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K)) (x : ℝ) :
    (Ideal.absNorm a : ℝ) ≤ x ↔ ‖mixedEmbedding K α‖ ^ 2 ≤ x / (Ideal.absNorm b : ℝ) := by
  have hbne : Ideal.absNorm b ≠ 0 :=
    fun h0 => hb ((Ideal.absNorm_eq_zero_iff).mp h0)
  have hbpos : (0 : ℝ) < (Ideal.absNorm b : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hbne
  rw [absNorm_eq_normsq_mul h1 h2 b hb ha h, le_div_iff₀ hbpos]

/-! ## 五、射线类理想集与格点集 -/

/-- 论文的 `M_C(x)`：射线类 `C` 中范数不超过 `x` 的非零整理想的个数。 -/
noncomputable def MC (q : Ideal (𝓞 K)) (C : rayClassGroupCorrect K q) (x : ℝ) : ℕ :=
  Nat.card { a : Ideal (𝓞 K) // a ≠ 0 ∧ rayClassOfIdeal K q a = C ∧
    (Ideal.absNorm a : ℝ) ≤ x }

/-- 代表元 `𝔟` 所在射线类里的整理想（范数不超过 `x`）。 -/
def MCIdealSet (q b : Ideal (𝓞 K)) (x : ℝ) : Type _ :=
  { a : Ideal (𝓞 K) // a ≠ 0 ∧ rayClassOfIdeal K q a = rayClassOfIdeal K q b ∧
      (Ideal.absNorm a : ℝ) ≤ x }

/-- `MCIdealSet` 的基数就是 `M_C(x)`（`C = [𝔟]`）。 -/
theorem card_MCIdealSet (q b : Ideal (𝓞 K)) (x : ℝ) :
    Nat.card (MCIdealSet q b x) = MC q (rayClassOfIdeal K q b) x := rfl

/-- 格点（生成元）集合：论文第 171–172 行花括号里的集合。

用 `IsOneMod` 表达 `α ≡ 1 (mod 𝔮)`，用 `(α)𝔟 ≤ 1` 表达 `α ∈ 1 + 𝔮𝔟⁻¹`
所蕴含的「`(α)𝔟` 是整理想」，用 `|α|² ≤ x/N𝔟` 表达范数截断。 -/
def MCAlphaSet (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) : Type _ :=
  { α : K // α ≠ 0 ∧ IsOneMod K q α ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 ∧
      ‖mixedEmbedding K α‖ ^ 2 ≤ x / (Ideal.absNorm b : ℝ) }

/-- 由「分式理想 `≤ 1`」取出对应的整理想。 -/
noncomputable def idealOfLeOne {J : FractionalIdeal (𝓞 K)⁰ K} (hJ : J ≤ 1) :
    Ideal (𝓞 K) :=
  Classical.choose (FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ)

omit [NumberField K] in
/-- 取出的整理想确实回到原来的分式理想。 -/
theorem coe_idealOfLeOne {J : FractionalIdeal (𝓞 K)⁰ K} (hJ : J ≤ 1) :
    ((idealOfLeOne hJ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = J :=
  Classical.choose_spec (FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ)

/-! ## 六、`α ↦ (α)𝔟`：从格点集到理想集 -/

section Forward

/-- 前向映射取出的整理想非零。 -/
theorem alphaToIdeal_ne_zero
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) (α : MCAlphaSet q b hb x) :
    idealOfLeOne α.2.2.2.1 ≠ 0 := by
  intro h0
  have hzero : ((idealOfLeOne α.2.2.2.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
    rw [h0]
    rfl
  rw [coe_idealOfLeOne α.2.2.2.1] at hzero
  have hne : FractionalIdeal.spanSingleton (𝓞 K)⁰ α.1 *
      (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    refine mul_ne_zero ?_ (Units.ne_zero _)
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr α.2.1
  exact hne hzero

/-- 前向映射落在代表元 `𝔟` 的射线类里。 -/
theorem alphaToIdeal_class
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) (α : MCAlphaSet q b hb x) :
    rayClassOfIdeal K q (idealOfLeOne α.2.2.2.1) = rayClassOfIdeal K q b := by
  have hne := alphaToIdeal_ne_zero q b hb x α
  refine rayClassOfIdeal_eq_of_isOneMod (q := q) (b := b) (hb := hb)
    α.2.1 α.2.2.1 hne ?_
  rw [coe_fracUnit (idealOfLeOne α.2.2.2.1) hne, coe_idealOfLeOne α.2.2.2.1]

/-- 前向映射保持范数截断（用范数桥把 `|α|² ≤ x/N𝔟` 翻成 `N𝔞 ≤ x`）。 -/
theorem alphaToIdeal_absNorm_le
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) (α : MCAlphaSet q b hb x) :
    (Ideal.absNorm (idealOfLeOne α.2.2.2.1) : ℝ) ≤ x := by
  have hne := alphaToIdeal_ne_zero q b hb x α
  have hcoe : (Units.val (fracUnit (idealOfLeOne α.2.2.2.1) hne) :
      FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α.1 *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [coe_fracUnit (idealOfLeOne α.2.2.2.1) hne, coe_idealOfLeOne α.2.2.2.1]
  exact (absNorm_le_iff_normsq_le h1 h2 b hb (a := idealOfLeOne α.2.2.2.1) hne
    (α := α.1) hcoe x).mpr α.2.2.2.2

/-- **前向映射**：每个生成元给出它生成的整理想。 -/
noncomputable def alphaToIdeal
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (α : MCAlphaSet q b hb x) : MCIdealSet q b x :=
  ⟨idealOfLeOne α.2.2.2.1, alphaToIdeal_ne_zero q b hb x α,
    alphaToIdeal_class q b hb x α, alphaToIdeal_absNorm_le h1 h2 q b hb x α⟩

/-- 前向映射给出的分式理想就是 `(α)𝔟`。 -/
theorem coe_alphaToIdeal
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) (α : MCAlphaSet q b hb x) :
    ((alphaToIdeal h1 h2 q b hb x α).1 : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α.1 *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) :=
  coe_idealOfLeOne α.2.2.2.1

/-- 若 `c` 可逆（是单位），右乘可消去。 -/
theorem mul_right_cancel_of_isUnit {M : Type*} [Monoid M] {x y c : M} (hc : IsUnit c)
    (h : x * c = y * c) : x = y := by
  obtain ⟨u, rfl⟩ := hc
  have := congrArg (fun t => t * (↑u⁻¹ : M)) h
  simpa [mul_assoc] using this

end Forward

/-! ## 七、逆映射与 `w_𝔮` 的自由作用 -/

section Backward

/-- 从理想集合里选一个生成元（选择公理）。 -/
noncomputable def sectionAlpha (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (a : MCIdealSet q b x) : K :=
  Classical.choose (exists_alpha_of_rayClass_eq (q := q) (b := b) (hb := hb) a.2.1 a.2.2.1)

theorem sectionAlpha_ne_zero (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (a : MCIdealSet q b x) : sectionAlpha q b hb x a ≠ 0 :=
  (Classical.choose_spec (exists_alpha_of_rayClass_eq (q := q) (b := b) (hb := hb)
    a.2.1 a.2.2.1)).1

theorem sectionAlpha_isOneMod (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (a : MCIdealSet q b x) : IsOneMod K q (sectionAlpha q b hb x a) :=
  (Classical.choose_spec (exists_alpha_of_rayClass_eq (q := q) (b := b) (hb := hb)
    a.2.1 a.2.2.1)).2.1

theorem sectionAlpha_coe (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (a : MCIdealSet q b x) :
    (Units.val (fracUnit a.1 a.2.1) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (sectionAlpha q b hb x a) *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) :=
  (Classical.choose_spec (exists_alpha_of_rayClass_eq (q := q) (b := b) (hb := hb)
    a.2.1 a.2.2.1)).2.2

/-- 好用的形式：`(α₀)𝔟` 就是这个理想本身。 -/
theorem sectionAlpha_mul_b (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (a : MCIdealSet q b x) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (sectionAlpha q b hb x a) *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) =
      (a.1 : FractionalIdeal (𝓞 K)⁰ K) :=
  (sectionAlpha_coe q b hb x a).symm.trans (coe_fracUnit a.1 a.2.1)

/-- `(α₀)𝔟` 是整理想。 -/
theorem sectionAlpha_integral (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (a : MCIdealSet q b x) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (sectionAlpha q b hb x a) *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  rw [sectionAlpha_mul_b]
  exact FractionalIdeal.coeIdeal_le_one

/-- 取出的生成元满足格点集的范数界。 -/
theorem norm_bound_sectionAlpha
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) (a : MCIdealSet q b x) :
    ‖mixedEmbedding K (sectionAlpha q b hb x a)‖ ^ 2 ≤ x / (Ideal.absNorm b : ℝ) :=
  (absNorm_le_iff_normsq_le h1 h2 b hb (a := a.1) a.2.1
    (α := sectionAlpha q b hb x a) (sectionAlpha_coe q b hb x a) x).mp a.2.2.2

/-- **`w_𝔮` 的自由作用**：`(𝔞, u) ↦ u·α₀`，把理想集与单位群一起送回格点集。 -/
noncomputable def idealMulAlpha
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (p : MCIdealSet q b x × ↥(wqUnits q)) : MCAlphaSet q b hb x := by
  set a : MCIdealSet q b x := p.1 with hadef
  set u : ↥(wqUnits q) := p.2 with hudef
  set α₀ : K := sectionAlpha q b hb x a with hα₀def
  have hα0 : α₀ ≠ 0 := sectionAlpha_ne_zero q b hb x a
  have hα : IsOneMod K q α₀ := sectionAlpha_isOneMod q b hb x a
  have hint : FractionalIdeal.spanSingleton (𝓞 K)⁰ α₀ *
      (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 :=
    sectionAlpha_integral q b hb x a
  have hbd : ‖mixedEmbedding K α₀‖ ^ 2 ≤ x / (Ideal.absNorm b : ℝ) :=
    norm_bound_sectionAlpha h1 h2 q b hb x a
  refine ⟨algebraMap (𝓞 K) K ((u : (𝓞 K)ˣ) : 𝓞 K) * α₀, ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero ?_ hα0
    intro hzero
    have hz : ((u : (𝓞 K)ˣ) : 𝓞 K) = 0 :=
      IsFractionRing.injective (𝓞 K) K (by rw [hzero, map_zero])
    exact Units.ne_zero (u : (𝓞 K)ˣ) hz
  · exact isOneMod_mul K q u.2 hα
  · have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰
        (algebraMap (𝓞 K) K ((u : (𝓞 K)ˣ) : 𝓞 K) * α₀) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α₀ := by
      rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, spanSingleton_algebraMap_unit,
        one_mul]
    rw [hsp]
    exact hint
  · have hnorm : ‖mixedEmbedding K (algebraMap (𝓞 K) K ((u : (𝓞 K)ˣ) : 𝓞 K) * α₀)‖ ^ 2 =
        ‖mixedEmbedding K α₀‖ ^ 2 := normsq_mul_unit h1 h2 (u : (𝓞 K)ˣ) α₀
    rw [hnorm]
    exact hbd

/-- **右逆**：先取生成元再乘单位，理想不变。 -/
theorem alphaToIdeal_idealMulAlpha
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ)
    (p : MCIdealSet q b x × ↥(wqUnits q)) :
    alphaToIdeal h1 h2 q b hb x (idealMulAlpha h1 h2 q b hb x p) = p.1 := by
  apply Subtype.ext
  apply FractionalIdeal.coeIdeal_injective (K := K)
  change ((alphaToIdeal h1 h2 q b hb x (idealMulAlpha h1 h2 q b hb x p)).1 :
    FractionalIdeal (𝓞 K)⁰ K) = ((p.1).1 : FractionalIdeal (𝓞 K)⁰ K)
  rw [coe_alphaToIdeal]
  change FractionalIdeal.spanSingleton (𝓞 K)⁰
      (algebraMap (𝓞 K) K ((p.2 : (𝓞 K)ˣ) : 𝓞 K) * sectionAlpha q b hb x p.1) *
      (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) =
    ((p.1).1 : FractionalIdeal (𝓞 K)⁰ K)
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, spanSingleton_algebraMap_unit, one_mul]
  rw [← coe_fracUnit p.1.1 p.1.2.1]
  exact (sectionAlpha_coe q b hb x p.1).symm

/-- **单射**：`(𝔞,u) ↦ u·α₀` 是单射。 -/
theorem idealMulAlpha_injective
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) :
    Function.Injective (idealMulAlpha h1 h2 q b hb x) := by
  rintro ⟨a, u⟩ ⟨a', u'⟩ h
  have ha : a = a' := by
    have hc := congrArg (alphaToIdeal h1 h2 q b hb x) h
    rwa [alphaToIdeal_idealMulAlpha, alphaToIdeal_idealMulAlpha] at hc
  subst ha
  have hv : algebraMap (𝓞 K) K ((u : (𝓞 K)ˣ) : 𝓞 K) * sectionAlpha q b hb x a =
      algebraMap (𝓞 K) K ((u' : (𝓞 K)ˣ) : 𝓞 K) * sectionAlpha q b hb x a :=
    congrArg Subtype.val h
  have hα0 : sectionAlpha q b hb x a ≠ 0 := sectionAlpha_ne_zero q b hb x a
  have hu : algebraMap (𝓞 K) K ((u : (𝓞 K)ˣ) : 𝓞 K) =
      algebraMap (𝓞 K) K ((u' : (𝓞 K)ˣ) : 𝓞 K) := mul_right_cancel₀ hα0 hv
  have huv : (u : (𝓞 K)ˣ) = (u' : (𝓞 K)ˣ) :=
    Units.ext (IsFractionRing.injective (𝓞 K) K hu)
  exact Prod.ext rfl (Subtype.ext huv)

/-- **满射**：每个生成元都能写成某个理想 `𝔞` 的代表乘一个 `w_𝔮` 单位。 -/
theorem idealMulAlpha_surjective
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) :
    Function.Surjective (idealMulAlpha h1 h2 q b hb x) := by
  intro β
  have hcoeβ : ((alphaToIdeal h1 h2 q b hb x β).1 : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ β.1 *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) :=
    coe_alphaToIdeal h1 h2 q b hb x β
  have hcoeS : (Units.val (fracUnit (alphaToIdeal h1 h2 q b hb x β).1
        (alphaToIdeal h1 h2 q b hb x β).2.1) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰
          (sectionAlpha q b hb x (alphaToIdeal h1 h2 q b hb x β)) *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) :=
    sectionAlpha_coe q b hb x (alphaToIdeal h1 h2 q b hb x β)
  have hcancel : FractionalIdeal.spanSingleton (𝓞 K)⁰ β.1 *
      (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰
          (sectionAlpha q b hb x (alphaToIdeal h1 h2 q b hb x β)) *
        (Units.val (fracUnit b hb) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hcoeβ, ← coe_fracUnit (alphaToIdeal h1 h2 q b hb x β).1
      (alphaToIdeal h1 h2 q b hb x β).2.1, hcoeS]
  have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ β.1 =
      FractionalIdeal.spanSingleton (𝓞 K)⁰
        (sectionAlpha q b hb x (alphaToIdeal h1 h2 q b hb x β)) :=
    mul_right_cancel_of_isUnit ⟨fracUnit b hb, rfl⟩ hcancel
  obtain ⟨c, hc⟩ := exists_wqUnit_of_same_ideal (q := q) β.2.1
    (sectionAlpha_ne_zero q b hb x (alphaToIdeal h1 h2 q b hb x β))
    β.2.2.1 (sectionAlpha_isOneMod q b hb x (alphaToIdeal h1 h2 q b hb x β)) hsp
  exact ⟨(alphaToIdeal h1 h2 q b hb x β, c), Subtype.ext hc.symm⟩

/-- **核心双射**：`理想集 × w_𝔮 ≃ 格点集`。 -/
noncomputable def MCAlphaSet_equiv
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) :
    (MCIdealSet q b x × ↥(wqUnits q)) ≃ MCAlphaSet q b hb x :=
  Equiv.ofBijective _ ⟨idealMulAlpha_injective h1 h2 q b hb x,
    idealMulAlpha_surjective h1 h2 q b hb x⟩

end Backward

/-! ## 八、计数恒等式（引理 2.1 的组装层） -/

section Counting

/-- **`#α = M_C(x) · w_𝔮`**（`ℕ` 形式的精确等式）。 -/
theorem card_MCAlphaSet_eq
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) :
    Nat.card (MCAlphaSet q b hb x) = Nat.card (MCIdealSet q b x) * wq K q := by
  rw [← card_wqUnits (q := q)]
  calc Nat.card (MCAlphaSet q b hb x)
      = Nat.card (MCIdealSet q b x × ↥(wqUnits q)) :=
        Nat.card_congr (MCAlphaSet_equiv h1 h2 q b hb x).symm
    _ = Nat.card (MCIdealSet q b x) * Nat.card ↥(wqUnits q) := Nat.card_prod _ _

/-- **论文第 170–174 行的公式**（`ℝ` 形式）：

`M_C(x) = (1/w_𝔮) · #{α : |α|² ≤ x/N𝔟}`。

唯一前提是 `w_𝔮` 有限（虚二次域自动成立：单位群是有限阶单位根群）。 -/
theorem MC_count_eq
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) [Finite ↥(wqUnits q)] :
    (Nat.card (MCIdealSet q b x) : ℝ) =
      (Nat.card (MCAlphaSet q b hb x) : ℝ) / (wq K q : ℝ) := by
  haveI : Nonempty ↥(wqUnits q) := ⟨1, (wqUnits q).one_mem⟩
  have hwpos : 0 < wq K q := by
    rw [← card_wqUnits (q := q)]
    exact Nat.card_pos
  have hwne : (wq K q : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
  have h := card_MCAlphaSet_eq h1 h2 q b hb x
  have hcast : (Nat.card (MCAlphaSet q b hb x) : ℝ) =
      (Nat.card (MCIdealSet q b x) : ℝ) * (wq K q : ℝ) := by
    rw [h]
    push_cast
    ring
  rw [hcast]
  field_simp

/-- **引理 2.1 的组装层（终稿形式）**：

射线类 `C = [𝔟]` 里的理想计数 `M_C(x)` 等于格点计数除以 `w_𝔮`。 -/
theorem MC_eq_latticeCount
    (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥) (x : ℝ) [Finite ↥(wqUnits q)] :
    (MC q (rayClassOfIdeal K q b) x : ℝ) =
      (Nat.card (MCAlphaSet q b hb x) : ℝ) / (wq K q : ℝ) := by
  have h := MC_count_eq h1 h2 q b hb x
  rwa [card_MCIdealSet] at h

end Counting

/-! ## 九、公理检查 -/

#print axioms RayClassHeckeMoment.card_wqUnits
#print axioms RayClassHeckeMoment.spanSingleton_mul_le_one_of_mem_rayCoset
#print axioms RayClassHeckeMoment.exists_alpha_of_rayClass_eq
#print axioms RayClassHeckeMoment.exists_wqUnit_of_same_ideal
#print axioms RayClassHeckeMoment.absNorm_eq_normsq_mul
#print axioms RayClassHeckeMoment.card_MCAlphaSet_eq
#print axioms RayClassHeckeMoment.MC_count_eq
#print axioms RayClassHeckeMoment.MC_eq_latticeCount

/-! ## 十、`w_𝔮` 的正性与缺口 -/

/-- 有限时 `w_𝔮 > 0`（`wqUnits` 含 `1`）。 -/
theorem wq_pos (q : Ideal (𝓞 K)) [Finite ↥(wqUnits q)] : 0 < wq K q := by
  haveI : Nonempty ↥(wqUnits q) := ⟨1, (wqUnits q).one_mem⟩
  rw [← card_wqUnits (q := q)]
  exact Nat.card_pos

/-!
## 缺口（留给后续）

本文件把「射线类理想计数 = 格点计数 `/\ w_𝔮`」这一组装层证完了。剩下三处接口：

1. **`1 + 𝔮𝔟⁻¹` 与 `IsOneMod` 的互译。**
   本文件只证了一个方向：`α - 1 ∈ 𝔮𝔟⁻¹` 推出 `(α)𝔟` 是整理想
   （`spanSingleton_mul_le_one_of_mem_rayCoset`）。要完整对上论文的
   `α ∈ 1 + 𝔮𝔟⁻¹` 写法，还需要（在 `𝔟` 与 `𝔮` 互素时）

   ```
   α - 1 ∈ 𝔮𝔟⁻¹  ↔  IsOneMod K q α ∧ (α)𝔟 是整理想。
   ```

   可用的 Mathlib 工具：`FractionalIdeal.count`（分式理想在每个素位的重数）、
   `HeightOneSpectrum.intValuation_le_pow_iff_mem`（赋值 ≤ 与整除互译）。
   注意 `multIn K q p` 就是 `count K p (q : FractionalIdeal)` 的整数形式。

2. **格点集的有限性。** `MCAlphaSet` 的 `Fintype` 实例需要「圆盘内格点有限」，
   属于几何层（`latticeBallG` 已有其抽象版本）。
   有了它才能把 `Nat.card` 读成真正的计数。

3. **`w_𝔮` 的有限性（虚二次域）。** 目前 `MC_count_eq` 唯一的实例假设是
   `[Finite ↥(wqUnits q)]`。虚二次域的单位都是单位根，故 `wqUnits q` 有限；
   形式化可以用 `NumberField.Units.rank K = 0` 那一套（`basisModTorsion`
   的指标为 `0`）来做。
-/

end RayClassHeckeMoment

/-
# 引理 2.1 的最后一块：基的「直径」与协体积同阶（虚二次域）

论文引理 2.1 的圆盘格点计数误差是 `O(R·d + d²)`，其中 `d = ‖b₁‖ + ‖b₂‖` 是所取
基的直径常数。要得到论文的 `O(√(x/Q) + 1)`，必须知道存在**一个好基**，其直径
满足 `d ≤ C·√(covol Λ)`，`C` 只依赖 `K`。

本文件按三个目标组织：

* **目标 1**（已完成）：Minkowski 第一定理的二维情形。存在只依赖 `K` 的常数 `C`，
  使 `Λ = 𝔮𝔟⁻¹` 中有非零元素 `α` 满足 `‖α‖² ≤ C · covol Λ`。这正是
  `λ₁(Λ)² ≤ C·covol Λ`。证明直接调用 Mathlib 的
  `exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr`，再用两个已知的桥梁：
  `mixedEmbedding.norm = |N_{K/ℚ}| = ‖·‖²`（虚二次域）和
  `covol(𝔮𝔟⁻¹) = (√|D_K|/2)·N(𝔮𝔟⁻¹)`。
  常数里 `√|D_K|` 恰好和协体积公式里的 `√|D_K|` 相消，最后得到 `C = 4/π`，
  **甚至不依赖 `K`**。

* **目标的「另一半」**（已完成）：对**所有**非零 `α ∈ Λ` 有下界
  `‖α‖² ≥ (2/√|D_K|)·covol Λ`，即 `λ₁(Λ)² ≥ (2/√|D_K|)·covol Λ`。
  这一条由已有的 `lambda1_ge_sqrt_absNorm`（`λ₁ ≥ √(NΛ)`）和协体积公式合成。

上下界合起来给出：在虚二次域里 `λ₁(Λ)²` 与 `covol Λ` 只差一个只依赖 `K` 的常数，
即 `λ₁(Λ) ≍_K √(covol Λ)`。

* **目标 2 的一个零件**（已完成）：沿短向量约化时用到的**取整引理**
  `exists_int_norm_sub_smul_sq_le`：存在整数 `k` 使
  `‖v - k·w‖² ≤ ‖v‖² - ⟪v,w⟫²/‖w‖² + ‖w‖²/4`。这一条是纯实内积空间的几何，
  与格论无关。

* **`ℤ`-基的存在性**（已完成，但无范数控制）：`exists_basis_idealLattice`，
  用 `ZLatticeBridge.exists_basis_of_isZLattice` 得到某个 `b` 满足
  `span ℤ (range b) = idealLattice K I`。

* **目标 2 的主体 / 目标 3**（未完成，见文件末尾第「六」节）：把短向量扩充成
  `ℤ`-基、证明面积等式 `‖w‖·dist(v,ℝw) = covol`，最后得到
  `‖b₁‖ + ‖b₂‖ ≤ C·√covol`。
-/



namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 一、Minkowski 界里的常数在虚二次域时的化简

Mathlib 的 `exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr` 给出的界是

```
|N_{K/ℚ}(α)| ≤ N(Λ)·(4/π)^{r₂}·n!/n^n·√|D_K|。
```

虚二次域时 `r₂ = 1`、`n = 2`，常数是 `(4/π)·(2/4)·√|D_K| = (2/π)·√|D_K|`。 -/

/-- **Minkowski 常数的虚二次域形式**：
`(4/π)^{r₂}·n!/n^n·√|D_K| = (2/π)·√|D_K|`。 -/
theorem minkowskiConst_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
        ((Module.finrank ℚ K).factorial : ℝ) /
        ((Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K)) *
        Real.sqrt |(discr K : ℝ)| =
      2 / Real.pi * Real.sqrt |(discr K : ℝ)| := by
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  rw [h2, hfin]
  norm_num only [pow_one, Nat.factorial, Nat.cast_ofNat]
  ring_nf

/-- **实数结合律的小工具**：把 Minkowski 界右端的常数因子提出来。

`N·A·B/C·S`（Lean 里结合成 `((N·A)·B/C)·S`）与 `N·(A·B/C·S)` 相等。
有了它才能在 `N·(常数)` 这个形式里替换常数。 -/
theorem mul_div_mul_reassoc (N A B C S : ℝ) :
    N * A * B / C * S = N * (A * B / C * S) := by ring_nf

/-! ## 二、目标 1：Minkowski 第一定理的二维情形（`λ₁² ≤ C·covol`）

先取 Mathlib 给的中项：`α ∈ Λ` 且 `|N α| ≤ N(Λ)·(2/π)·√|D_K|`。
再用虚二次域的两个等式：

* `‖mixedEmbedding K α‖² = |N_{K/ℚ}(α)|`（`mixedEmbedding_norm_eq_norm_sq` 加
  `mixedEmbedding.norm_eq_norm`）；
* `covol Λ = (√|D_K|/2)·N(Λ)`（`covolume_rayLattice`）。

于是 `‖α‖² ≤ (2/π)·√|D_K|·N(Λ) = (4/π)·covol Λ`。 -/

/-- **目标 1：短向量的存在性（虚二次域）**。

对每个分式理想 `Λ = 𝔮𝔟⁻¹`，存在非零 `α ∈ Λ` 使

```
‖mixedEmbedding K α‖² ≤ (4/π)·covol(Λ)。
```

这就是 Minkowski 第一定理的二维情形 `λ₁(Λ)² ≤ C·covol(Λ)`，常数 `C = 4/π`。
要求的 `C` 只依赖 `K`；这里更强，不依赖 `K`。 -/
theorem exists_short_vector_rayLattice [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    ∃ α : K,
      α ∈ (Units.val (rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K) ∧ α ≠ 0 ∧
        ‖mixedEmbedding K α‖ ^ 2 ≤
          4 / Real.pi *
            ZLattice.covolume (idealLattice K (rayLattice q b hq hb)) := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  obtain ⟨a, ha, ha0, hbound⟩ :=
    exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K (rayLattice q b hq hb)
  refine ⟨a, ha, ha0, ?_⟩
  -- `‖mixedEmbedding K a‖² = |N_{K/ℚ}(a)|`
  have hnorm : ‖mixedEmbedding K a‖ ^ 2 = (↑|(Algebra.norm ℚ) a| : ℝ) := by
    rw [← mixedEmbedding_norm_eq_norm_sq (K := K) h1 h2 a, mixedEmbedding.norm_eq_norm]
  -- 协体积公式
  have hcov : ZLattice.covolume (idealLattice K (rayLattice q b hq hb)) =
      Real.sqrt |(discr K : ℝ)| / 2 *
        (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b)) :=
    covolume_rayLattice h2 q b hq hb
  -- 把 Minkowski 的界化成 `≤ (N𝔮/N𝔟)·((2/π)·√|D|)`
  have hstep : (↑|(Algebra.norm ℚ) a| : ℝ) ≤
      (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b)) *
        (2 / Real.pi * Real.sqrt |(discr K : ℝ)|) := by
    have h := hbound
    rw [mul_div_mul_reassoc] at h
    rw [minkowskiConst_imaginaryQuadratic (K := K) hfin] at h
    rw [absNorm_rayLattice q b hq hb] at h
    exact h
  have key : ‖mixedEmbedding K a‖ ^ 2 ≤
      4 / Real.pi *
        (Real.sqrt |(discr K : ℝ)| / 2 *
          (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b))) := by
    calc ‖mixedEmbedding K a‖ ^ 2 = (↑|(Algebra.norm ℚ) a| : ℝ) := hnorm
      _ ≤ (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b)) *
            (2 / Real.pi * Real.sqrt |(discr K : ℝ)|) := hstep
      _ = 4 / Real.pi *
            (Real.sqrt |(discr K : ℝ)| / 2 *
              (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b))) := by ring_nf
  rw [← hcov] at key
  exact key

/-! ## 三、`λ₁²` 的另一半：所有非零格向量的下界

已有的 `lambda1_ge_sqrt_absNorm` 说 `√(NΛ) ≤ ‖α‖` 对每个非零 `α ∈ Λ` 成立。
把它平方，再用 `NΛ = (2/√|D_K|)·covol Λ`，就得到 `‖α‖² ≥ (2/√|D_K|)·covol Λ`。 -/

/-- **短向量的下界（虚二次域）**：每个非零 `α ∈ Λ` 都满足

```
‖mixedEmbedding K α‖² ≥ (2/√|D_K|)·covol(Λ)。
```

即 `λ₁(Λ)² ≥ (2/√|D_K|)·covol(Λ)`。与目标 1 合起来：`λ₁(Λ) ≍_K √(covol Λ)`
（两个方向的常数都只依赖 `K`，而且都能显式写出来）。 -/
theorem absNorm_le_norm_sq_rayLattice [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥)
    (α : K) (hα : α ∈ (Units.val (rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K))
    (hα0 : α ≠ 0) :
    (2 / Real.sqrt |(discr K : ℝ)|) *
        ZLattice.covolume (idealLattice K (rayLattice q b hq hb)) ≤
      ‖mixedEmbedding K α‖ ^ 2 := by
  classical
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hDpos : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))
  have hDne : Real.sqrt |(discr K : ℝ)| ≠ 0 := ne_of_gt hDpos
  -- `√(NΛ) ≤ ‖α‖`（已有的下界），平方
  have hsqrt := lambda1_ge_sqrt_absNorm (K := K) hfin q b hq hb α hα hα0
  have hsq : (FractionalIdeal.absNorm (Units.val (rayLattice q b hq hb)) : ℝ) ≤
      ‖mixedEmbedding K α‖ ^ 2 := by
    have h := mul_self_le_mul_self
      (Real.sqrt_nonneg _) hsqrt
    have hNnn : (0 : ℝ) ≤
        (↑(FractionalIdeal.absNorm (Units.val (rayLattice q b hq hb))) : ℝ) :=
      Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
    have e1 : Real.sqrt
          (↑(FractionalIdeal.absNorm (Units.val (rayLattice q b hq hb))) : ℝ) *
        Real.sqrt
          (↑(FractionalIdeal.absNorm (Units.val (rayLattice q b hq hb))) : ℝ) =
        (↑(FractionalIdeal.absNorm (Units.val (rayLattice q b hq hb))) : ℝ) := by
      rw [← sq, Real.sq_sqrt hNnn]
    have e2 : ‖mixedEmbedding K α‖ * ‖mixedEmbedding K α‖ =
        ‖mixedEmbedding K α‖ ^ 2 := (sq _).symm
    rwa [e1, e2] at h
  have hcov : ZLattice.covolume (idealLattice K (rayLattice q b hq hb)) =
      Real.sqrt |(discr K : ℝ)| / 2 *
        (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b)) :=
    covolume_rayLattice h2 q b hq hb
  have hNval : (↑(FractionalIdeal.absNorm (Units.val (rayLattice q b hq hb))) : ℝ) =
      (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b)) := absNorm_rayLattice q b hq hb
  rw [hcov]
  have hcoef : 2 / Real.sqrt |(discr K : ℝ)| *
        (Real.sqrt |(discr K : ℝ)| / 2 *
          (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b))) =
      (↑(Ideal.absNorm q) / ↑(Ideal.absNorm b)) := by
    field_simp
  rw [hcoef]
  rw [hNval] at hsq
  exact hsq

/-! ## 四、目标 2 的一个可以独立完成的零件：沿短向量约化（取整引理）

目标 2 的经典路线是：

1. 取非零格向量 `u`（目标 1 给了一个短向量，第三节给了下界）；
2. 把 `u` 扩充成一个 `ℤ`-基 `{u, v}`（需要「原始向量可扩充为基」，纯模论）；
3. 用 `v - k·u`（`k ∈ ℤ` 取最近整数）替换 `v`，使沿 `u` 的分量不超过 `‖u‖/2`。

**第 3 步是纯几何，不需要任何格论**，本节把它完整证出来：对任意实内积空间里的
`v, w`（`w ≠ 0`），存在 `k : ℤ` 使

```
‖v - k·w‖² ≤ ‖v‖² - ⟪v,w⟫²/‖w‖² + ‖w‖²/4。
```

右端第一项 `‖v‖² - ⟪v,w⟫²/‖w‖²` 正是 `v` 到直线 `ℝw` 的距离平方（垂直分量的平方），
第二项是取整带来的误差 `(‖w‖/2)²`。若再有「垂直分量 = covol/‖w‖」这一面积等式，
就得到目标 2 的 `‖v‖² ≤ covol²/‖w‖² + ‖w‖²/4`。 -/

/-- **最近整数**：任何实数 `x` 都有整数 `k` 使 `|k - x| ≤ 1/2`。 -/
theorem exists_int_abs_sub_le_half (x : ℝ) : ∃ k : ℤ, |(k : ℝ) - x| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, ?_⟩
  have h1 : ((⌊x + 1 / 2⌋ : ℤ) : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h2 : x + 1 / 2 < ((⌊x + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

/-- **沿向量约化（取整引理）**：设 `w ≠ 0`。存在整数 `k`，使 `v - k·w` 的范数平方
不超过「垂直分量平方 + `‖w‖²/4`」。

直觉：取 `t = ⟪v,w⟫/‖w‖²`，则 `v - t·w ⊥ w`，且（勾股）
`‖v - t·w‖² = ‖v‖² - ⟪v,w⟫²/‖w‖²`；再把 `t` 换成与它最近的整数 `k`，
多出来的误差正好是 `‖w‖²·(k - t)² ≤ ‖w‖²/4`。 -/
theorem exists_int_norm_sub_smul_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v w : E) (hw : w ≠ 0) :
    ∃ k : ℤ, ‖v - (k : ℝ) • w‖ ^ 2 ≤
      ‖v‖ ^ 2 - (⟪v, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 + ‖w‖ ^ 2 / 4 := by
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le_half (⟪v, w⟫_ℝ / ‖w‖ ^ 2)
  refine ⟨k, ?_⟩
  have hw2 : (0 : ℝ) < ‖w‖ ^ 2 := by
    have hwpos : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
    positivity
  -- 展开 `‖v - k·w‖²`
  have hexp : ‖v - (k : ℝ) • w‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * (k : ℝ) * ⟪v, w⟫_ℝ + (k : ℝ) ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, _root_.norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  -- 把常数项整理成 `‖w‖²·(k - t)²`
  have hkey : (k : ℝ) ^ 2 * ‖w‖ ^ 2 - 2 * (k : ℝ) * ⟪v, w⟫_ℝ +
        (⟪v, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 =
      ‖w‖ ^ 2 * ((k : ℝ) - ⟪v, w⟫_ℝ / ‖w‖ ^ 2) ^ 2 := by
    field_simp
    ring
  -- 取整误差 `|k - t| ≤ 1/2`，故平方不超过 `1/4`
  have hb : ((k : ℝ) - ⟪v, w⟫_ℝ / ‖w‖ ^ 2) ^ 2 ≤ 1 / 4 := by
    have h1 := (abs_le.mp hk).1
    have h2 := (abs_le.mp hk).2
    nlinarith [sq_nonneg ((k : ℝ) - ⟪v, w⟫_ℝ / ‖w‖ ^ 2)]
  calc ‖v - (k : ℝ) • w‖ ^ 2
      = ‖v‖ ^ 2 - 2 * (k : ℝ) * ⟪v, w⟫_ℝ + (k : ℝ) ^ 2 * ‖w‖ ^ 2 := hexp
    _ = ‖v‖ ^ 2 - (⟪v, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 +
          ‖w‖ ^ 2 * ((k : ℝ) - ⟪v, w⟫_ℝ / ‖w‖ ^ 2) ^ 2 := by linarith [hkey]
    _ ≤ ‖v‖ ^ 2 - (⟪v, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 + ‖w‖ ^ 2 * (1 / 4) := by
        have h := mul_le_mul_of_nonneg_left hb (le_of_lt hw2)
        linarith
    _ = ‖v‖ ^ 2 - (⟪v, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 + ‖w‖ ^ 2 / 4 := by ring

/-! ## 五、`ℤ`-基本身的存在性（不带范数控制）

主要的困难在「找到一个直径被 `√covol` 控制的基」，但「基存在」这一半是现成的：
Mathlib 给每个非零分式理想格形配了 `DiscreteTopology` 和 `IsZLattice ℝ` 实例，
`ZLatticeBridge.exists_basis_of_isZLattice` 再把它们组装成一个 `ℤ`-基。
本文件最后把这条结论写出来，并把「要证的最终形状」定义成谓词
`HasSmallDiameterBasis`，方便下游引用。 -/

/-- **要证的最终形状**：分式理想格形 `I` 有一个 `ℤ`-基 `b₁ b₂`，
它呈现 `I` 的格（`span ℤ {b₁,b₂} = idealLattice K I`），且直径平方被 `C·covol` 控制。 -/
def HasSmallDiameterBasis (C : ℝ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℝ (mixedSpace K),
    (Submodule.span ℤ (Set.range b) : Submodule ℤ (mixedSpace K)) =
        mixedEmbedding.idealLattice K I ∧
      (∑ i, ‖b i‖) ^ 2 ≤
        C * ZLattice.covolume (mixedEmbedding.idealLattice K I)

/-- **非零分式理想格形的 `ℤ`-基存在**：存在 `b : Basis (Fin 2) ℝ (mixedSpace K)`，
使 `span ℤ (range b) = idealLattice K I`（也就是 `b` 的两个向量呈现分式理想 `I` 的格）。 -/
theorem exists_basis_idealLattice (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Module.Basis (Fin 2) ℝ (mixedSpace K),
      (Submodule.span ℤ (Set.range b) : Submodule ℤ (mixedSpace K)) =
        mixedEmbedding.idealLattice K I := by
  have h2 : Module.finrank ℝ (mixedSpace K) = 2 := by
    rw [mixedEmbedding.finrank, hfin]
  exact exists_basis_of_isZLattice (mixedEmbedding.idealLattice K I) h2

end RayClassHeckeMoment

/-! ## 六、剩余缺口

本文件已证：

| 目标 | 结论 | Lean 名字 |
|---|---|---|
| 目标 1（Minkowski 上界） | `∃ α ≠ 0 ∈ Λ`, `‖α‖² ≤ (4/π)·covol Λ` | `exists_short_vector_rayLattice` |
| 下界 | 所有 `0 ≠ α ∈ Λ` 满足 `‖α‖² ≥ (2/√D_K)·covol Λ` | `absNorm_le_norm_sq_rayLattice` |
| 目标 2 的「取整」零件 | `∃ k : ℤ`, `‖v-k·w‖² ≤ ‖v‖²-⟪v,w⟫²/‖w‖²+‖w‖²/4` | `exists_int_norm_sub_smul_sq_le` |
| `ℤ`-基存在（无范数控制） | `∃ b`, `span ℤ (range b) = idealLattice K I` | `exists_basis_idealLattice` |

**未证**：`∃ b`, `(∑ i, ‖b i‖)² ≤ C·covol Λ`（目标 2 的主体 + 目标 3）。
从上面已有的零件到这一条，还缺两块，两块都不小：

1. **原始向量可以扩充成 `ℤ`-基**。给定 `w ∈ L`、`w ≠ 0`、且 `w` 不被任何
   `m ≥ 2` 整除，需要造出 `v ∈ L` 使 `span ℤ {w, v} = L`。证明是初等的：
   取 `L` 的一个 `ℤ`-基，把 `w` 写成整系数 `(m, n)`，`w` 原始等价于 `gcd m n = 1`
   （否则 `w` 可被 `gcd` 整除），再用整数 Bézout
   （`Int.gcd_eq_gcd_ab : (gcd x y : ℤ) = x * gcdA x y + y * gcdB x y`）拼出
   `[[m,n],[-s,r]]` 这个行列式为 `1` 的换基矩阵。
   需要的模论接口已验证可用：`ZLattice.module_free`、`ZLattice.module_finite`、
   `ZLattice.rank`、`Module.Free.chooseBasis`，以及本工程已有的
   `exists_basis_of_isZLattice`。

2. **面积等式 `‖w‖ · dist(v, ℝw) = covol L`**（`{w, v}` 是 `L` 的 `ℤ`-基）。
   这是目标 2 里 `covol²/λ₁²` 那一项的来源，也是整条链里唯一的几何输入。
   把它形式化有三条已验证可行的接口（都在 Mathlib 里，无需自己证）：

   * `ZLattice.covolume_eq_det_mul_measureReal (b : Basis ι ℤ L) (b₀ : Basis ι ℝ E)`：
     `covolume L μ = |b₀.det ((↑) ∘ b)| * μ.real (fundamentalDomain b₀)`；
   * `OrthonormalBasis.volume_parallelepiped`：正交基的「平行多面体」测度为 `1`，
     配合 `ZSpan.fundamentalDomain_ae_parallelepiped` 得到
     `μ.real (fundamentalDomain b₀) = 1`；
   * `ZSpan.volume_real_fundamentalDomain`：在 `ι → ℝ` 里
     `volume.real (fundamentalDomain b) = |(Matrix.of b).det|`，可直接得到
     二维情形 `|w|·dist(v,ℝw) = |Im(w̄v)|`。

   另一条等价路线是用 **Minkowski 凸体定理**
   `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`
   （它不要求先算出行列式，只要求凸对称体的测度）：取沿 `w` 宽 `‖w‖`、垂直方向宽 `2r`
   的矩形，测度 `> 4·covol` 时里面有非零格点；配合「`w` 原始」（即 `L ∩ ℝw = ℤw`）
   就能得到垂直分量 `< 2·covol/‖w‖` 的格向量。这条路线同样需要
   “正交坐标下矩形面积 = 边长之积”这一步，即「单位正方形测度为 1」。

3. （收尾）把 `{w, v}` 变成 `Module.Basis (Fin 2) ℝ E`：由
   `span ℝ {w, v} = ⊤`（因为 `IsZLattice.span_top` 说 `span ℝ L = ⊤`）用
   `Basis.mk` 即可；再把结论沿 `mixedSpaceIsometryEquivComplex`（`≃ₗᵢ[ℝ]`，因而保测度）
   搬回 `mixedSpace K`。

**另一处要当心的地方**：`mixedSpace K` 的范数是乘积空间的上确界范数，
`MixedSpaceComplex` 里用 `InnerProductSpace.ofNorm` 造的内积是「不透明」的；
所以内积运算最好在 `ℂ`（或 `Fin 2 → ℝ`）里做，再用等距同构搬回来，
不要直接用 `mixedSpace K` 的 `inner`。
-/

/-! ## 七、公理检查

按 Mathlib 的惯例，允许 `propext`、`Classical.choice`、`Quot.sound` 三条标准公理；
不应出现自定义公理。 -/

#print axioms RayClassHeckeMoment.minkowskiConst_imaginaryQuadratic
#print axioms RayClassHeckeMoment.mul_div_mul_reassoc
#print axioms RayClassHeckeMoment.exists_short_vector_rayLattice
#print axioms RayClassHeckeMoment.absNorm_le_norm_sq_rayLattice
#print axioms RayClassHeckeMoment.exists_int_abs_sub_le_half
#print axioms RayClassHeckeMoment.exists_int_norm_sub_smul_sq_le
#print axioms RayClassHeckeMoment.exists_basis_idealLattice

/-
# 引理 2.1 收尾：存在直径受协体积控制的 `ℤ`-基

`UniformDiameter.lean` 已经把引理 2.1 需要的几何零件准备好了（Minkowski 短向量的
上界、所有格向量的下界、沿直线的取整引理、`ℤ`-基的存在性），并把最终要证的形状
定成了谓词 `HasSmallDiameterBasis C I`：

```lean
def HasSmallDiameterBasis (C : ℝ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℝ (mixedSpace K),
    span ℤ (range b) = mixedEmbedding.idealLattice K I ∧
    (∑ i, ‖b i‖) ^ 2 ≤ C * ZLattice.covolume (mixedEmbedding.idealLattice K I)
```

本文件补上从「有零件」到「有基」缺的两块，然后把它拼出来。

## 一、短向量与原始向量（第一、二节）

* `exists_short_vector_idealLattice`：把 `UniformDiameter.exists_short_vector_rayLattice`
  推广到**任意**分式理想 `I`（原来只对 `𝔮𝔟⁻¹` 形式证明）。路线完全一样：
  Mathlib 的 `exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr` 对任意分式理想成立。
* `absNorm_le_absNorm_spanSingleton_idealLattice` 与
  `absNorm_le_norm_sq_idealLattice`：同一件事的下界版本。

## 二、把短向量削成原始向量（第三节）

短向量未必「原始」（可能被整数 `m ≥ 2` 整除）。做法是：在格点集的**有限**子集
`{x ∈ Λ : 0 < ‖x‖ ∧ ‖x‖ ≤ R}`（`R` 取 Minkowski 给的上界）里挑范数最小的点。
它自动原始：若它等于 `m • y`（`m ≥ 2`，`y ∈ Λ`），则 `‖y‖ = ‖w‖ / m < ‖w‖`，
且 `y` 仍在这个有限集合里，与最小性矛盾。

## 三、原始向量可以扩充成 `ℤ`-基（第四节）

纯模论：固定 `Λ` 的一个 `ℤ`-基 `β`，把原始向量 `w` 写成整坐标 `(a, b)`。原始
等价于 `gcd a b = 1`（否则 `w` 被 `gcd` 整除）。用 Bézout
`a * gcdA a b + b * gcdB a b = 1` 拼出行列式为 `1` 的换基矩阵

```
T = [[a, b], [-gcdB a b, gcdA a b]]，det T = a * gcdA + b * gcdB = 1，
```

于是 `(w, v)`（`v = -gcdB • β₀ + gcdA • β₁`）仍是 `ℤ`-基。

## 四、面积等式（第五节）

若 `{w, v}` 是 `Λ` 的 `ℤ`-基，则 `covol Λ = ‖w‖ · dist(v, ℝw)`。

证明用 Mathlib 的两条现成接口：`ZSpan.measureReal_fundamentalDomain`（基本域体积
按行列式换基）与 `OrthonormalBasis.volume_parallelepiped`（正交基的平行多面体
体积为 `1`）。取 `b₀` 为一组正交归一的 `ℝ`-基，则

```
covol Λ = |det_{b₀}(w, v)| · volume(FD b₀) = |det_{b₀}(w, v)|，
```

而在正交坐标下 `det² + ⟪w,v⟫² = ‖w‖²‖v‖²`（二维的 Lagrange 恒等式，纯实数
代数），于是 `covol² = ‖w‖²(‖v‖² - ⟪w,v⟫²/‖w‖²) = ‖w‖² · dist(v, ℝw)²`。

## 五、收尾（第六节）

把 `v` 沿 `w` 取整（`UniformDiameter.exists_int_norm_sub_smul_sq_le`），得到
`‖v'‖² ≤ covol²/‖w‖² + ‖w‖²/4`；再用 `‖w‖² ≤ (4/π)·covol` 与
`‖w‖² ≥ (2/√|D_K|)·covol` 把它变成 `(‖w‖ + ‖v'‖)² ≤ C · covol`。

所有算术常数都只依赖 `K`（实际上 `C = 2·(4/π + √|D_K|/2 + 1/π)` 就够）。
-/



namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 一、短向量：任意分式理想的情形

`UniformDiameter.exists_short_vector_rayLattice` 只对 `Λ = 𝔮𝔟⁻¹` 这样的形式证了。
Mathlib 的 Minkowski 定理 `exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr`
其实对**任意**分式理想 `I` 成立，所以把常数化简搬过来就行。 -/

/-- **短向量存在性（任意分式理想，虚二次域）**。

存在非零 `α ∈ I` 使 `‖mixedEmbedding K α‖² ≤ (4/π)·covol(I)`。

与 `exists_short_vector_rayLattice` 相比只是把 `𝔮𝔟⁻¹` 换成一般 `I`；
协体积公式用 `covolume_idealLattice_imaginaryQuadratic`。 -/
theorem exists_short_vector_idealLattice [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ α : K,
      α ∈ (Units.val I : FractionalIdeal (𝓞 K)⁰ K) ∧ α ≠ 0 ∧
        ‖mixedEmbedding K α‖ ^ 2 ≤
          4 / Real.pi * ZLattice.covolume (mixedEmbedding.idealLattice K I) := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  obtain ⟨a, ha, ha0, hbound⟩ :=
    exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K I
  refine ⟨a, ha, ha0, ?_⟩
  -- `‖mixedEmbedding K a‖² = |N_{K/ℚ}(a)|`
  have hnorm : ‖mixedEmbedding K a‖ ^ 2 = (↑|(Algebra.norm ℚ) a| : ℝ) := by
    rw [← mixedEmbedding_norm_eq_norm_sq (K := K) h1 h2 a, mixedEmbedding.norm_eq_norm]
  -- 协体积公式
  have hcov : ZLattice.covolume (mixedEmbedding.idealLattice K I) =
      Real.sqrt |(discr K : ℝ)| / 2 *
        (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ) :=
    covolume_idealLattice_imaginaryQuadratic h2 I
  -- Minkowski 的界化成 `N(I)·((2/π)·√|D|)`
  have hstep : (↑|(Algebra.norm ℚ) a| : ℝ) ≤
      (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ) *
        (2 / Real.pi * Real.sqrt |(discr K : ℝ)|) := by
    have h := hbound
    rw [mul_div_mul_reassoc] at h
    rw [minkowskiConst_imaginaryQuadratic (K := K) hfin] at h
    exact h
  have key : ‖mixedEmbedding K a‖ ^ 2 ≤
      4 / Real.pi *
        (Real.sqrt |(discr K : ℝ)| / 2 *
          (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ)) := by
    calc ‖mixedEmbedding K a‖ ^ 2 = (↑|(Algebra.norm ℚ) a| : ℝ) := hnorm
      _ ≤ (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ) *
            (2 / Real.pi * Real.sqrt |(discr K : ℝ)|) := hstep
      _ = 4 / Real.pi *
            (Real.sqrt |(discr K : ℝ)| / 2 *
              (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ)) := by ring
  rw [← hcov] at key
  exact key

/-- **任意分式理想的范数下界**：`0 ≠ α ∈ I` 时，`N(I) ≤ |N_{K/ℚ}(α)|`。

这是 `absNorm_rayLattice_le_absNorm_spanSingleton` 的一般版本，证明一字不差：
主分式理想 `(α)` 落在 `I` 里，套范数的单调性。 -/
theorem absNorm_le_absNorm_spanSingleton_idealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (α : K)
    (hα : α ∈ (Units.val I : FractionalIdeal (𝓞 K)⁰ K)) (hα0 : α ≠ 0) :
    FractionalIdeal.absNorm (Units.val I) ≤ |Algebra.norm ℚ α| := by
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≤
      (Units.val I : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hα
  have hne : FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα0
  calc FractionalIdeal.absNorm (Units.val I)
      ≤ FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) :=
        absNorm_le_absNorm_of_le hle hne
    _ = |Algebra.norm ℚ α| := FractionalIdeal.absNorm_span_singleton (𝓞 K) α

/-- **下界（任意分式理想，虚二次域）**：每个非零 `α ∈ I` 都满足
`‖mixedEmbedding K α‖² ≥ (2/√|D_K|)·covol(I)`。

这是 `absNorm_le_norm_sq_rayLattice` 的一般版本。 -/
theorem absNorm_le_norm_sq_idealLattice [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (α : K) (hα : α ∈ (Units.val I : FractionalIdeal (𝓞 K)⁰ K)) (hα0 : α ≠ 0) :
    (2 / Real.sqrt |(discr K : ℝ)|) *
        ZLattice.covolume (mixedEmbedding.idealLattice K I) ≤
      ‖mixedEmbedding K α‖ ^ 2 := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hDpos : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))
  have hDne : Real.sqrt |(discr K : ℝ)| ≠ 0 := ne_of_gt hDpos
  -- `N(I) ≤ |N(α)| = ‖α‖²`
  have halg := absNorm_le_absNorm_spanSingleton_idealLattice (K := K) I α hα hα0
  have hnorm : mixedEmbedding.norm (mixedEmbedding K α) = ‖mixedEmbedding K α‖ ^ 2 :=
    mixedEmbedding_norm_eq_norm_sq (K := K) h1 h2 α
  have hnormeq : mixedEmbedding.norm (mixedEmbedding K α) = ((|Algebra.norm ℚ α| : ℚ) : ℝ) :=
    mixedEmbedding.norm_eq_norm α
  have hsq : (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ) ≤
      ‖mixedEmbedding K α‖ ^ 2 := by
    have hcast : (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ) ≤
        (↑|(Algebra.norm ℚ) α| : ℝ) := by exact_mod_cast halg
    calc (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ)
        ≤ (↑|(Algebra.norm ℚ) α| : ℝ) := hcast
      _ = mixedEmbedding.norm (mixedEmbedding K α) := hnormeq.symm
      _ = ‖mixedEmbedding K α‖ ^ 2 := hnorm
  have hcov : ZLattice.covolume (mixedEmbedding.idealLattice K I) =
      Real.sqrt |(discr K : ℝ)| / 2 *
        (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ) :=
    covolume_idealLattice_imaginaryQuadratic h2 I
  rw [hcov]
  have hcoef : 2 / Real.sqrt |(discr K : ℝ)| *
        (Real.sqrt |(discr K : ℝ)| / 2 *
          (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ)) =
      (↑(FractionalIdeal.absNorm (Units.val I)) : ℝ) := by
    field_simp
  rw [hcoef]
  exact hsq



/-! ## 二、格点的有限性与最小范数点

先把「半径 `R` 内的格点只有有限个」写出来（用 `ZSpan.setFinite_inter`：
一个 `ℝ`-基给出的格点集与有界集的交是有限的），然后在里面挑范数最小的非零格点。
它自动是**原始**的：否则它等于 `n • y`（`n ≥ 2`），而 `y` 的范数只有它的 `1/n`，
仍然落在同一个有限集里，与最小性矛盾。 -/

section GeneralLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E]

/-- **闭球内的格点有限**。 -/
theorem finite_lattice_inter_closedBall (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h2 : Module.finrank ℝ E = 2) (R : ℝ) :
    Set.Finite {x : E | x ∈ L ∧ ‖x‖ ≤ R} := by
  obtain ⟨b, hb⟩ := exists_basis_of_isZLattice L h2
  have h := ZSpan.setFinite_inter (b := b)
    (Metric.isBounded_closedBall (x := (0 : E)) (r := R))
  rw [hb] at h
  refine h.subset ?_
  rintro x ⟨hxL, hxR⟩
  exact ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxR), hxL⟩

/-- **最小范数的非零格点**：只要半径 `R` 内有非零格点，就存在范数最小的非零格点。

这是「格点集是离散的、闭球是紧的，所以交有限」这条直觉的形式化版本。 -/
theorem exists_min_norm_of_nonempty (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h2 : Module.finrank ℝ E = 2) {R : ℝ}
    (hne : ∃ x : E, x ∈ L ∧ x ≠ 0 ∧ ‖x‖ ≤ R) :
    ∃ w : E, w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ R ∧
      ∀ y : E, y ∈ L → y ≠ 0 → ‖y‖ ≤ R → ‖w‖ ≤ ‖y‖ := by
  classical
  have hfin : Set.Finite {x : E | x ∈ L ∧ x ≠ 0 ∧ ‖x‖ ≤ R} :=
    (finite_lattice_inter_closedBall L h2 R).subset (by
      rintro x ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩)
  obtain ⟨w, hw, hmin⟩ :=
    Set.exists_min_image {x : E | x ∈ L ∧ x ≠ 0 ∧ ‖x‖ ≤ R} (fun x => ‖x‖) hfin hne
  exact ⟨w, hw.1, hw.2.1, hw.2.2, fun y hy hy0 hyR => hmin y ⟨hy, hy0, hyR⟩⟩

omit [ProperSpace E] [FiniteDimensional ℝ E] in
/-- **最小范数点不能被整数 `n ≥ 2` 整除**（即它是「原始」的）。

若 `w = n • y`（`n ≥ 2`、`y ∈ L`），则 `‖y‖ = ‖w‖ / n < ‖w‖ ≤ R`，
于是 `y` 也在同一个有限集里，与 `w` 的最小性矛盾。 -/
theorem not_dvd_of_min_norm {L : Submodule ℤ E} {w : E} {R : ℝ}
    (hw0 : w ≠ 0) (hwR : ‖w‖ ≤ R)
    (hmin : ∀ y : E, y ∈ L → y ≠ 0 → ‖y‖ ≤ R → ‖w‖ ≤ ‖y‖)
    {n : ℕ} (hn : 2 ≤ n) {y : E} (hy : y ∈ L) (hwy : w = n • y) : False := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hwy
    exact hw0 hwy
  have hnorm : ‖w‖ = (n : ℝ) * ‖y‖ := by
    have hwy' : w = (n : ℝ) • y := by
      rw [hwy, ← Nat.cast_smul_eq_nsmul ℝ n y]
    rw [hwy', _root_.norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  have hlt : ‖y‖ < ‖w‖ := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    nlinarith
  exact absurd (hmin y hy hy0 (le_trans hlt.le hwR)) (not_le.mpr hlt)

end GeneralLattice

/-! ## 三、原始向量可以扩充成 `ℤ`-基

纯模论。固定 `Λ` 的一个 `ℤ`-基 `β`，把原始向量 `w` 写成整坐标 `(a, b)`。
原始 ⟺ `gcd a b = 1`（否则 `w` 被 `gcd` 整除）；用 Bézout
`a * gcdA + b * gcdB = 1` 拼出行列式为 `1` 的换基矩阵，得到仍含 `w` 的新基。 -/

section Extend

/-- `Fin 2 → M` 上的线性组合展开成两项之和。 -/
theorem fin2_sum_smul_pair {M : Type*} [AddCommGroup M] (f g : M)
    (c : Fin 2 → ℤ) : ∑ i, c i • ![f, g] i = c 0 • f + c 1 • g := by
  rw [Fin.sum_univ_two]
  simp

/-- 由 Fin 2 → ℤ 给出的系数作用在一个二元族上。 -/
theorem fin2_sum_smul_vec {M : Type*} [AddCommGroup M] (x y : ℤ) (β : Fin 2 → M) :
    ∑ i : Fin 2, ![x, y] i • β i = x • β 0 + y • β 1 := by
  rw [Fin.sum_univ_two]
  simp

/-- **原始向量可以扩充成 `ℤ`-基**。

设 `β` 是 `M` 的一个 `ℤ`-基，`w ≠ 0` 且不被任何 `n ≥ 2` 整除，
则存在基 `f` 使 `f 0 = w`。

构造：把 `w` 的坐标记作 `(a, b)`，取 `r = gcdA a b`、`s = gcdB a b`，
则 `a * r + b * s = 1`，令 `v = -s • β₀ + r • β₁`，可以验证 `![w, v]` 是基
（逆变换是 `β₀ = r • w - b • v`、`β₁ = s • w + a • v`）。 -/
theorem exists_basis_head_of_primitive {M : Type*} [AddCommGroup M]
    (β : Module.Basis (Fin 2) ℤ M) (w : M) (hw0 : w ≠ 0)
    (hprim : ∀ n : ℕ, 2 ≤ n → ¬ ∃ y : M, w = n • y) :
    ∃ f : Module.Basis (Fin 2) ℤ M, f 0 = w := by
  classical
  set a : ℤ := β.repr w 0 with ha
  set b : ℤ := β.repr w 1 with hb
  -- `w` 在基 `β` 下的坐标
  have hwdecomp : w = a • β 0 + b • β 1 := by
    have h := β.sum_repr w
    rw [Fin.sum_univ_two] at h
    rw [← ha, ← hb] at h
    exact h.symm
  -- 坐标互素
  have hgcd : Int.gcd a b = 1 := by
    rcases Nat.eq_zero_or_pos (Int.gcd a b) with hzero | hpos
    · rw [Int.gcd_eq_zero_iff] at hzero
      exact absurd (show w = 0 by rw [hwdecomp, hzero.1, hzero.2]; simp) hw0
    · by_contra hne
      have hge2 : 2 ≤ Int.gcd a b := by omega
      set d : ℕ := Int.gcd a b with hd
      have hge2' : 2 ≤ d := hge2
      have hdvd_a : (d : ℤ) ∣ a := by
        simpa [hd] using Int.gcd_dvd_left a b
      have hdvd_b : (d : ℤ) ∣ b := by
        simpa [hd] using Int.gcd_dvd_right a b
      obtain ⟨a', ha'⟩ := hdvd_a
      obtain ⟨b', hb'⟩ := hdvd_b
      refine hprim d hge2' ⟨a' • β 0 + b' • β 1, ?_⟩
      calc w = a • β 0 + b • β 1 := hwdecomp
        _ = ((d : ℤ) * a') • β 0 + ((d : ℤ) * b') • β 1 := by rw [ha', hb']
        _ = (d : ℤ) • (a' • β 0 + b' • β 1) := by
              rw [smul_add, smul_smul, smul_smul]
        _ = d • (a' • β 0 + b' • β 1) := by rw [natCast_zsmul]
  -- Bézout 系数
  set r : ℤ := Int.gcdA a b with hr
  set s : ℤ := Int.gcdB a b with hs
  have hbez : a * r + b * s = 1 := by
    have h := Int.gcd_eq_gcd_ab a b
    rw [hgcd] at h
    rw [hr, hs]
    norm_num at h ⊢
    exact h.symm
  -- 第二个基向量
  set v : M := (-s) • β 0 + r • β 1 with hv
  have hli : LinearIndependent ℤ ![w, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • w + g 1 • v = 0 := by
      rw [← fin2_sum_smul_pair w v g]
      exact hg
    have hexp : g 0 • w + g 1 • v =
        (g 0 * a - g 1 * s) • β 0 + (g 0 * b + g 1 * r) • β 1 := by
      rw [hwdecomp, hv]
      simp only [smul_add, smul_smul, neg_smul]
      module
    have hcoef : (g 0 * a - g 1 * s) • β 0 + (g 0 * b + g 1 * r) • β 1 = 0 := by
      rw [← hexp]
      exact hg'
    have hliβ := Fintype.linearIndependent_iff.mp β.linearIndependent
      ![g 0 * a - g 1 * s, g 0 * b + g 1 * r]
      (by rw [fin2_sum_smul_vec]; exact hcoef)
    have h0 : g 0 * a - g 1 * s = 0 := by
      have h := hliβ 0
      simpa using h
    have h1 : g 0 * b + g 1 * r = 0 := by
      have h := hliβ 1
      simpa using h
    fin_cases i
    · have key : g 0 * (a * r + b * s) = 0 := by
        have e1 : g 0 * a = g 1 * s := by linarith
        have e2 : g 0 * b = -(g 1 * r) := by linarith
        calc g 0 * (a * r + b * s) = (g 0 * a) * r + (g 0 * b) * s := by ring
          _ = (g 1 * s) * r + (-(g 1 * r)) * s := by rw [e1, e2]
          _ = 0 := by ring
      rw [hbez, mul_one] at key
      exact key
    · have key : g 1 * (a * r + b * s) = 0 := by
        have e1 : g 1 * s = g 0 * a := by linarith
        have e2 : g 1 * r = -(g 0 * b) := by linarith
        calc g 1 * (a * r + b * s) = (g 1 * r) * a + (g 1 * s) * b := by ring
          _ = (-(g 0 * b)) * a + (g 0 * a) * b := by rw [e1, e2]
          _ = 0 := by ring
      rw [hbez, mul_one] at key
      exact key
  -- Bézout 等式的两种换序形式（后面的系数比较用得到）
  have hbez0 : r * a + b * s = 1 := by linear_combination hbez
  have hbez1 : s * b + a * r = 1 := by linear_combination hbez
  -- 逆变换：`β₀` 与 `β₁` 用 `w`、`v` 表出
  have hinv0 : r • w - b • v = β 0 := by
    have hcoeff : r • w - b • v
        = (r * a + b * s) • β 0 + (r * b - b * r) • β 1 := by
      rw [hwdecomp, hv]
      simp only [smul_add, smul_smul, neg_smul, sub_eq_add_neg, add_smul]
      module
    rw [hcoeff, hbez0, one_smul, show r * b - b * r = 0 from by ring, zero_smul, add_zero]
  have hinv1 : s • w + a • v = β 1 := by
    have hcoeff : s • w + a • v
        = (s * a - a * s) • β 0 + (s * b + a * r) • β 1 := by
      rw [hwdecomp, hv]
      simp only [smul_add, smul_smul, neg_smul, sub_eq_add_neg, add_smul]
      module
    rw [hcoeff, hbez1, one_smul, show s * a - a * s = 0 from by ring, zero_smul, zero_add]
  have hsp : (⊤ : Submodule ℤ M) ≤ Submodule.span ℤ (Set.range ![w, v]) := by
    have h0 : β 0 ∈ Submodule.span ℤ (Set.range ![w, v]) := by
      rw [← hinv0]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))
    have h1 : β 1 ∈ Submodule.span ℤ (Set.range ![w, v]) := by
      rw [← hinv1]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))
    rw [← β.span_eq, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simpa using h0
    · simpa using h1
  refine ⟨Module.Basis.mk hli hsp, ?_⟩
  rw [Module.Basis.mk_apply]
  simp

end Extend

/-! ## 四、把短向量削成原始向量并扩充成基（虚二次域，具体情形） -/

section Concrete

variable [IsTotallyComplex K]

/-- 从 `IsZLattice` 取出一个 `ℤ`-基（指标重编到 `Fin 2`）。 -/
noncomputable def zBasisOfIsZLattice (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] (h2 : Module.finrank ℝ (mixedSpace K) = 2) :
    Module.Basis (Fin 2) ℤ L :=
  (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, h2]))

/-- **存在「头向量很短」的 `ℤ`-基**（虚二次域，任意分式理想）。

先由 Minkowski 拿到短向量 `α`，再在半径 `‖α‖` 的格点里挑范数最小的点 `w`：
`w` 必然原始，于是可以扩充成 `ℤ`-基。 -/
theorem exists_head_short_zBasis (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ f : Module.Basis (Fin 2) ℤ (mixedEmbedding.idealLattice K I),
      ‖((f 0 : mixedEmbedding.idealLattice K I) : mixedSpace K)‖ ^ 2 ≤
        4 / Real.pi * ZLattice.covolume (mixedEmbedding.idealLattice K I) := by
  classical
  have h2 : Module.finrank ℝ (mixedSpace K) = 2 := by
    rw [mixedEmbedding.finrank, hfin]
  obtain ⟨α, hα, hα0, hshort⟩ := exists_short_vector_idealLattice (K := K) hfin I
  have hmem : mixedEmbedding K α ∈ mixedEmbedding.idealLattice K I :=
    (mem_idealLattice K I).mpr ⟨α, hα, rfl⟩
  have hw0 : mixedEmbedding K α ≠ 0 := by
    intro hzero
    exact hα0 (mixedEmbedding_injective K (by simpa using hzero))
  obtain ⟨w, hwL, hw0', hwle, hmin⟩ :=
    exists_min_norm_of_nonempty (mixedEmbedding.idealLattice K I) h2
      ⟨mixedEmbedding K α, hmem, hw0, le_refl _⟩
  -- `w` 原始
  have hprim : ∀ n : ℕ, 2 ≤ n → ¬ ∃ y : mixedSpace K,
      y ∈ mixedEmbedding.idealLattice K I ∧ w = n • y := by
    rintro n hn ⟨y, hyL, hwy⟩
    exact not_dvd_of_min_norm hw0' hwle hmin hn hyL hwy
  -- 扩充成基
  obtain ⟨f, hf⟩ := exists_basis_head_of_primitive
    (zBasisOfIsZLattice (mixedEmbedding.idealLattice K I) h2)
    (⟨w, hwL⟩ : mixedEmbedding.idealLattice K I)
    (by
      intro hzero
      exact hw0' (congrArg Subtype.val hzero))
    (by
      intro n hn ⟨y, hy⟩
      exact hprim n hn ⟨(y : mixedSpace K), y.2, congrArg Subtype.val hy⟩)
  refine ⟨f, ?_⟩
  have hfval : ((f 0 : mixedEmbedding.idealLattice K I) : mixedSpace K) = w := by
    rw [hf]
  rw [hfval]
  have hstep1 : ‖w‖ ^ 2 ≤ ‖mixedEmbedding K α‖ ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg (mixedEmbedding K α), hwle]
  linarith [hstep1, hshort]



end Concrete

/-! ## 五、面积等式：`covol² = ‖w‖²‖v‖² - ⟪w,v⟫²`

若 `{w, v}` 是 `Λ` 的 `ℤ`-基，则 `covol Λ = ‖w‖ · dist(v, ℝw)`。等价地

```
covol² = ‖w‖²‖v‖² - ⟪w,v⟫²。
```

证明分两步：

1. **基本域体积按行列式换基**（`ZSpan.measureReal_fundamentalDomain`）：取一组正交归一基
   `b₀`（它的基本域体积为 `1`，由 `OrthonormalBasis.volume_parallelepiped` 与
   `ZSpan.fundamentalDomain_ae_parallelepiped` 得到），则
   `covol Λ = |det_{b₀}(w,v)|`。
2. **二维 Gram 恒等式**：在正交坐标下 `(det)² = ‖w‖²‖v‖² - ⟪w,v⟫²`，
   由 `OrthonormalBasis.sum_sq_inner_right`、`sum_inner_mul_inner` 与纯代数得到。 -/

section Area


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [ProperSpace E] in
/-- **基本域体积的换基公式**：`covol Λ = |det_{b₀}(基)| · vol(FD b₀)`。

这里把归一化常数 `vol(FD b₀)` 显式留在式子里——它是唯一需要在具体空间
（`mixedSpace K`）里算的测度论输入。在标准欧氏空间里 `b₀` 是正交基时它等于 `1`
（`OrthonormalBasis.volume_parallelepiped`），但 `mixedSpace K` 上的 `volume`
是乘积测度，需要单独核对。 -/
theorem covolume_eq_abs_det_mul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hb : Submodule.span ℤ (Set.range b) = L)
    (b₀ : OrthonormalBasis (Fin 2) ℝ E) :
    ZLattice.covolume L =
      |b₀.toBasis.det ⇑b| * volume.real (ZSpan.fundamentalDomain b₀.toBasis) := by
  have hF : MeasureTheory.IsAddFundamentalDomain (↥L) (ZSpan.fundamentalDomain b)
      (volume : Measure E) := by
    rw [← hb]
    exact ZSpan.isAddFundamentalDomain b volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF]
  rw [ZSpan.measureReal_fundamentalDomain b volume b₀.toBasis]

omit [ProperSpace E] in
/-- **基本域体积的换基公式**（归一化情形）：若 `b₀` 的基本域体积为 `1`，
则 `covol Λ = |det_{b₀}(基)|`。 -/
theorem covolume_eq_abs_det (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hb : Submodule.span ℤ (Set.range b) = L)
    (b₀ : OrthonormalBasis (Fin 2) ℝ E)
    (hvol1 : volume.real (ZSpan.fundamentalDomain b₀.toBasis) = 1) :
    ZLattice.covolume L = |b₀.toBasis.det ⇑b| := by
  rw [covolume_eq_abs_det_mul L b hb b₀, hvol1, mul_one]

omit [ProperSpace E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
/-- 正交基的坐标就是内积：`b₀.toBasis.repr x i = ⟪b₀ i, x⟫`。 -/
theorem orthonormalBasis_repr_eq_inner (b₀ : OrthonormalBasis (Fin 2) ℝ E)
    (x : E) (i : Fin 2) : b₀.toBasis.repr x i = ⟪b₀ i, x⟫_ℝ := by
  rw [b₀.coe_toBasis_repr_apply]
  simpa using b₀.repr_apply_apply x i

omit [ProperSpace E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- **二维 Gram 恒等式**：`(det_{b₀}(w, v))² = ‖w‖²‖v‖² - ⟪w,v⟫²`。 -/
theorem det_sq_eq_gram (b₀ : OrthonormalBasis (Fin 2) ℝ E) (w v : E) :
    (b₀.toBasis.det ![w, v]) ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 - (⟪w, v⟫_ℝ) ^ 2 := by
  set p : ℝ := ⟪b₀ 0, w⟫_ℝ with hp
  set q : ℝ := ⟪b₀ 1, w⟫_ℝ with hq
  set r : ℝ := ⟪b₀ 0, v⟫_ℝ with hr
  set s : ℝ := ⟪b₀ 1, v⟫_ℝ with hs
  -- 行列式的四个元素
  have h00 : b₀.toBasis.toMatrix ![w, v] 0 0 = p := by
    rw [Module.Basis.toMatrix_apply, orthonormalBasis_repr_eq_inner]
    simp [hp]
  have h01 : b₀.toBasis.toMatrix ![w, v] 0 1 = r := by
    rw [Module.Basis.toMatrix_apply, orthonormalBasis_repr_eq_inner]
    simp [hr]
  have h10 : b₀.toBasis.toMatrix ![w, v] 1 0 = q := by
    rw [Module.Basis.toMatrix_apply, orthonormalBasis_repr_eq_inner]
    simp [hq]
  have h11 : b₀.toBasis.toMatrix ![w, v] 1 1 = s := by
    rw [Module.Basis.toMatrix_apply, orthonormalBasis_repr_eq_inner]
    simp [hs]
  -- 三个求和
  have hu : p ^ 2 + q ^ 2 = ‖w‖ ^ 2 := by
    have h := OrthonormalBasis.sum_sq_inner_right b₀ w
    rw [Fin.sum_univ_two] at h
    simpa [hp, hq] using h
  have hv : r ^ 2 + s ^ 2 = ‖v‖ ^ 2 := by
    have h := OrthonormalBasis.sum_sq_inner_right b₀ v
    rw [Fin.sum_univ_two] at h
    simpa [hr, hs] using h
  have huv : p * r + q * s = ⟪w, v⟫_ℝ := by
    have h := OrthonormalBasis.sum_inner_mul_inner b₀ w v
    rw [Fin.sum_univ_two] at h
    have h' : p * r + q * s = ⟪w, b₀ 0⟫_ℝ * ⟪b₀ 0, v⟫_ℝ +
        ⟪w, b₀ 1⟫_ℝ * ⟪b₀ 1, v⟫_ℝ := by
      simp [hp, hq, hr, hs, real_inner_comm w (b₀ 0), real_inner_comm w (b₀ 1)]
    rw [h']
    exact h
  rw [Module.Basis.det_apply, Matrix.det_fin_two, h00, h01, h10, h11]
  rw [← hu, ← hv, ← huv]
  ring

omit [ProperSpace E] in
/-- **面积等式的平方形式**：`covol² = ‖w‖²‖v‖² - ⟪w,v⟫²`，其中 `(w, v)` 是 `Λ` 的 `ℤ`-基。 -/
theorem covolume_sq_eq_gram (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hb : Submodule.span ℤ (Set.range b) = L)
    (b₀ : OrthonormalBasis (Fin 2) ℝ E)
    (hvol1 : volume.real (ZSpan.fundamentalDomain b₀.toBasis) = 1) :
    ZLattice.covolume L ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - (⟪b 0, b 1⟫_ℝ) ^ 2 := by
  calc ZLattice.covolume L ^ 2 = |b₀.toBasis.det ⇑b| ^ 2 := by
        rw [covolume_eq_abs_det L b hb b₀ hvol1]
    _ = (b₀.toBasis.det ⇑b) ^ 2 := by rw [sq_abs]
    _ = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - (⟪b 0, b 1⟫_ℝ) ^ 2 := by
        have h := det_sq_eq_gram b₀ (b 0) (b 1)
        have hbpair : (⇑b : Fin 2 → E) = ![b 0, b 1] := by
          funext i
          fin_cases i <;> simp
        rw [hbpair]
        exact h

end Area
/-! ## 六、收尾：直径的上界

把 `ℤ`-基 `{w, v}` 的 `v` 沿 `w` 取整（`exists_int_norm_sub_smul_sq_le`），
得到新的 `ℤ`-基 `{w, v - k w}`，再用面积等式把
`‖v‖² - ⟪v,w⟫²/‖w‖²` 换成 `covol²/‖w‖²`，最后用短向量上界与下界把它压成
`C · covol`。 -/

section Diameter


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **换基**：把第二个基向量替换成 `β₁ - k·β₀`（行列式为 `1` 的换基，仍是基）。 -/
theorem exists_basis_pair_sub {M : Type*} [AddCommGroup M] (β : Module.Basis (Fin 2) ℤ M)
    (k : ℤ) :
    ∃ f : Module.Basis (Fin 2) ℤ M, f 0 = β 0 ∧ f 1 = β 1 - k • β 0 := by
  classical
  have hli : LinearIndependent ℤ ![β 0, β 1 - k • β 0] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • β 0 + g 1 • (β 1 - k • β 0) = 0 := by
      rw [← fin2_sum_smul_pair (β 0) (β 1 - k • β 0) g]
      exact hg
    have hexp : g 0 • β 0 + g 1 • (β 1 - k • β 0) =
        (g 0 - g 1 * k) • β 0 + g 1 • β 1 := by
      simp only [smul_sub, smul_smul]
      module
    have hcoef : (g 0 - g 1 * k) • β 0 + g 1 • β 1 = 0 := by
      rw [← hexp]
      exact hg'
    have hliβ := Fintype.linearIndependent_iff.mp β.linearIndependent
      ![g 0 - g 1 * k, g 1] (by rw [fin2_sum_smul_vec]; exact hcoef)
    have h0 : g 0 - g 1 * k = 0 := by
      have := hliβ 0
      simpa using this
    have h1 : g 1 = 0 := by
      have := hliβ 1
      simpa using this
    fin_cases i
    · show g 0 = 0
      rw [h1, zero_mul, sub_zero] at h0
      exact h0
    · exact h1
  have hmem0 : β 0 ∈ Submodule.span ℤ (Set.range ![β 0, β 1 - k • β 0]) :=
    Submodule.subset_span ⟨0, by simp⟩
  have hmem1 : β 1 ∈ Submodule.span ℤ (Set.range ![β 0, β 1 - k • β 0]) := by
    have heq : β 1 = (β 1 - k • β 0) + k • β 0 := (sub_add_cancel _ _).symm
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.subset_span ⟨1, by simp⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
  have hsp : (⊤ : Submodule ℤ M) ≤ Submodule.span ℤ (Set.range ![β 0, β 1 - k • β 0]) := by
    rw [← β.span_eq, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simpa using hmem0
    · simpa using hmem1
  refine ⟨Module.Basis.mk hli hsp, ?_, ?_⟩
  · rw [Module.Basis.mk_apply]
    simp
  · rw [Module.Basis.mk_apply]
    simp

/-- **统一直径界（抽象版）**。

若格 `L` 有一个 `ℤ`-基，其第一个向量满足 `‖w‖² ≤ A·covol`，
且所有非零格向量都满足 `B·covol ≤ ‖x‖²`，
则存在一个呈现 `L` 的 `ℝ`-基，其直径平方不超过 `2(A + 1/B + A/4)·covol`。

`hgram0` 是面积等式（Gram 行列式形式），由第五节在「正交基基本域体积为 `1`」的
归一化前提下给出（`covolume_sq_eq_gram`）。 -/
theorem exists_basis_diameter_bound
    (_h2 : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : Module.Basis (Fin 2) ℤ L)
    (hgram0 : ∀ (b : Module.Basis (Fin 2) ℝ E), Submodule.span ℤ (Set.range b) = L →
      ZLattice.covolume L ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - (⟪b 0, b 1⟫_ℝ) ^ 2)
    {A B : ℝ} (hB : 0 < B)
    (hshort : ‖((f 0 : L) : E)‖ ^ 2 ≤ A * ZLattice.covolume L)
    (hlow : ∀ x : E, x ∈ L → x ≠ 0 → B * ZLattice.covolume L ≤ ‖x‖ ^ 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range b) = L ∧
      (∑ i, ‖b i‖) ^ 2 ≤ 2 * (A + 1 / B + A / 4) * ZLattice.covolume L := by
  classical
  set w : E := ((f 0 : L) : E) with hwdef
  set v : E := ((f 1 : L) : E) with hvdef
  set cov : ℝ := ZLattice.covolume L with hcovdef
  have hcovpos : 0 < cov := by
    rw [hcovdef]
    exact ZLattice.covolume_pos (μ := volume) L
  -- `w ≠ 0`
  have hw0 : w ≠ 0 := by
    rw [hwdef]
    intro hzero
    exact Module.Basis.ne_zero f 0 (Subtype.ext hzero)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  -- 面积等式
  have hbspan : Submodule.span ℤ (Set.range (f.ofZLatticeBasis ℝ L)) = L :=
    Module.Basis.ofZLatticeBasis_span ℝ L f
  have hgram := hgram0 (f.ofZLatticeBasis ℝ L) hbspan
  have hgram' : cov ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 - (⟪w, v⟫_ℝ) ^ 2 := by
    have e0 : (f.ofZLatticeBasis ℝ L) 0 = w := by
      rw [Module.Basis.ofZLatticeBasis_apply, hwdef]
    have e1 : (f.ofZLatticeBasis ℝ L) 1 = v := by
      rw [Module.Basis.ofZLatticeBasis_apply, hvdef]
    rw [e0, e1] at hgram
    rw [hcovdef]
    exact hgram
  -- 取整
  obtain ⟨k, hk⟩ := exists_int_norm_sub_smul_sq_le v w hw0
  have hdist : ‖v‖ ^ 2 - (⟪v, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 = cov ^ 2 / ‖w‖ ^ 2 := by
    have hcomm : ⟪v, w⟫_ℝ = ⟪w, v⟫_ℝ := real_inner_comm _ _
    have hw2ne : (0 : ℝ) < ‖w‖ ^ 2 := by positivity
    rw [hcomm, hgram']
    field_simp
  -- 两项分别压
  have hlow' : B * cov ≤ ‖w‖ ^ 2 := by
    rw [hcovdef, hwdef]
    exact hlow _ (f 0).2 hw0
  have hterm1 : cov ^ 2 / ‖w‖ ^ 2 ≤ cov / B := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ‖w‖ ^ 2) hB]
    nlinarith [hlow', hcovpos]
  have hterm2 : ‖w‖ ^ 2 / 4 ≤ A * cov / 4 := by
    have h := hshort
    rw [hcovdef, hwdef] at h
    linarith
  have hv'bound : ‖v - (k : ℝ) • w‖ ^ 2 ≤ cov / B + A * cov / 4 := by
    rw [hdist] at hk
    linarith
  -- 新的基
  obtain ⟨f', hf'0, hf'1⟩ := exists_basis_pair_sub f k
  refine ⟨f'.ofZLatticeBasis ℝ L, Module.Basis.ofZLatticeBasis_span ℝ L f', ?_⟩
  have hb0 : (f'.ofZLatticeBasis ℝ L) 0 = w := by
    rw [Module.Basis.ofZLatticeBasis_apply, hf'0, hwdef]
  have hb1 : (f'.ofZLatticeBasis ℝ L) 1 = v - (k : ℝ) • w := by
    rw [Module.Basis.ofZLatticeBasis_apply, hf'1, hvdef, hwdef]
    rw [Submodule.coe_sub]
    congr 1
    rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]
  rw [Fin.sum_univ_two, hb0, hb1]
  have hsum : (‖w‖ + ‖v - (k : ℝ) • w‖) ^ 2
      ≤ 2 * (‖w‖ ^ 2 + ‖v - (k : ℝ) • w‖ ^ 2) := by
    nlinarith [sq_nonneg (‖w‖ - ‖v - (k : ℝ) • w‖),
      norm_nonneg w, norm_nonneg (v - (k : ℝ) • w)]
  have hwshort' : ‖w‖ ^ 2 ≤ A * cov := by
    rw [hcovdef, hwdef] at hshort
    exact hshort
  calc (‖w‖ + ‖v - (k : ℝ) • w‖) ^ 2
      ≤ 2 * (‖w‖ ^ 2 + ‖v - (k : ℝ) • w‖ ^ 2) := hsum
    _ ≤ 2 * (A * cov + (cov / B + A * cov / 4)) := by
        linarith
    _ = 2 * (A + 1 / B + A / 4) * cov := by
        field_simp
        ring

end Diameter
/-! ## 七、还差什么

第五节把面积等式归约到一条**测度归一化事实**：

> 对 `mixedSpace K` 的一组正交归一基 `b₀`，其基本域体积 `vol(FD b₀) = 1`。

这等价于说：`mixedSpace K` 上 Mathlib 的乘积测度 `volume` 就是内积给出的 Lebesgue 测度
（`MeasureTheory.measureSpaceOfInnerProductSpace`）。数学上它是对的（虚二次域时
`mixedSpace K` 只有一个复坐标，乘积测度就是复平面 Lebesgue 测度），但 Lean 里要证它需
把 `Pi`/`Prod` 的测度一层层翻译过去，这一步没有做。

另外，把第六节的抽象结论**直接**实例化到 `E = mixedSpace K` 时会撞上实例钻石
（instance diamond）：`InnerProductSpace ℝ (mixedSpace K)` 由
`InnerProductSpace.ofNorm` 造出，它自带的 `NormedSpace`/`Module` 实例与
`mixedSpace K` 作为乘积空间自带的实例在**语法上**不同，而
`HasSmallDiameterBasis` 的内部项用的是原文环境的实例。绕开的办法是在 `ℂ` 里做几何
（`mixedSpaceIsometryEquivComplex` 是范数等距）再搬回来，这需要上面那条测度事实。

所以本文件交出的完整链条是：

| 环节 | 状态 | Lean 名字 |
|---|---|---|
| 短向量上界 `‖α‖² ≤ (4/π)covol`（任意分式理想） | ✅ | `exists_short_vector_idealLattice` |
| 所有非零格向量下界 `(2/√\|D\|)covol ≤ ‖α‖²` | ✅ | `absNorm_le_norm_sq_idealLattice` |
| 闭球内格点有限 | ✅ | `finite_lattice_inter_closedBall` |
| 最小范数格点存在 | ✅ | `exists_min_norm_of_nonempty` |
| 最小范数点原始 | ✅ | `not_dvd_of_min_norm` |
| 原始向量扩充成 `ℤ`-基（Bézout） | ✅ | `exists_basis_head_of_primitive` |
| 短而原始的 `ℤ`-基存在 | ✅ | `exists_head_short_zBasis` |
| 基本域体积换基公式 | ✅ | `covolume_eq_abs_det_mul` |
| 二维 Gram 恒等式 | ✅ | `det_sq_eq_gram` |
| 面积等式 `covol² = ‖w‖²‖v‖² - ⟪w,v⟫²` | ✅（模归一化） | `covolume_sq_eq_gram` |
| 换基 `β₁ ↦ β₁ - kβ₀` | ✅ | `exists_basis_pair_sub` |
| 统一直径界 | ✅（模面积等式） | `exists_basis_diameter_bound` |

主定理 `HasSmallDiameterBasis C I` 只差上面两条（归一化 + 实例搬运）。 -/
end RayClassHeckeMoment

/-! ## 八、公理检查 -/

#print axioms RayClassHeckeMoment.exists_short_vector_idealLattice
#print axioms RayClassHeckeMoment.absNorm_le_norm_sq_idealLattice
#print axioms RayClassHeckeMoment.finite_lattice_inter_closedBall
#print axioms RayClassHeckeMoment.exists_min_norm_of_nonempty
#print axioms RayClassHeckeMoment.not_dvd_of_min_norm
#print axioms RayClassHeckeMoment.exists_basis_head_of_primitive
#print axioms RayClassHeckeMoment.exists_head_short_zBasis
#print axioms RayClassHeckeMoment.covolume_eq_abs_det_mul
#print axioms RayClassHeckeMoment.det_sq_eq_gram
#print axioms RayClassHeckeMoment.covolume_sq_eq_gram
#print axioms RayClassHeckeMoment.exists_basis_pair_sub
#print axioms RayClassHeckeMoment.exists_basis_diameter_bound


namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 一、`ℂ` 上的测度归一化

`ℂ` 作为实内积空间，它的 `volume` 就是 Mathlib 由内积结构给出的标准 Lebesgue 测度
（`MeasureTheory.Measure.measureSpaceOfInnerProductSpace`），所以
`OrthonormalBasis.volume_parallelepiped` 可以直接用。 -/

/-- **`ℂ` 上的归一化**：任意正交归一基 `b₀` 的基本域体积都是 `1`。

证明：基本域与「平行多面体」只差一个零测集（`ZSpan.fundamentalDomain_ae_parallelepiped`），
而 `ℂ` 上正交归一基的平行多面体测度为 `1`（`OrthonormalBasis.volume_parallelepiped`）。 -/
theorem volume_real_fundamentalDomain_orthonormalBasis_complex
    (b₀ : OrthonormalBasis (Fin 2) ℝ ℂ) :
    (volume : Measure ℂ).real (ZSpan.fundamentalDomain b₀.toBasis) = 1 := by
  classical
  have hae : ZSpan.fundamentalDomain b₀.toBasis =ᵐ[(volume : Measure ℂ)] parallelepiped ⇑b₀.toBasis :=
    ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume
  rw [measureReal_congr hae]
  have hpar : (volume : Measure ℂ) (parallelepiped ⇑b₀.toBasis) = 1 :=
    OrthonormalBasis.volume_parallelepiped b₀
  rw [measureReal_def, hpar, ENNReal.toReal_one]

/-- **`ℂ` 上的面积等式**（无额外假设）：若 `{b 0, b 1}` 是格 `L` 的 `ℤ`-基，则

`covol L ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫ ^ 2`。

直接套 `covolume_sq_eq_gram`，归一化假设由
`volume_real_fundamentalDomain_orthonormalBasis_complex` 消掉。 -/
theorem covolume_sq_eq_gram_complex
    (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℝ ℂ) (hb : Submodule.span ℤ (Set.range b) = L) :
    ZLattice.covolume L ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - (⟪b 0, b 1⟫_ℝ) ^ 2 :=
  covolume_sq_eq_gram L b hb Complex.orthonormalBasisOneI
    (volume_real_fundamentalDomain_orthonormalBasis_complex Complex.orthonormalBasisOneI)

/-- **`ℂ` 上的统一直径界**（目标 1）。

这是 `exists_basis_diameter_bound` 在 `E = ℂ` 的实例化；
面积等式由 `covolume_sq_eq_gram_complex` 提供，不再需要任何测度假设。 -/
theorem exists_basis_diameter_bound_complex
    (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : Basis (Fin 2) ℤ L) {A B : ℝ} (hB : 0 < B)
    (hshort : ‖((f 0 : L) : ℂ)‖ ^ 2 ≤ A * ZLattice.covolume L)
    (hlow : ∀ x : ℂ, x ∈ L → x ≠ 0 → B * ZLattice.covolume L ≤ ‖x‖ ^ 2) :
    ∃ b : Basis (Fin 2) ℝ ℂ,
      Submodule.span ℤ (Set.range b) = L ∧
      (∑ i, ‖b i‖) ^ 2 ≤ 2 * (A + 1 / B + A / 4) * ZLattice.covolume L :=
  exists_basis_diameter_bound Complex.finrank_real_complex L f
    (fun b hb => covolume_sq_eq_gram_complex L b hb) hB hshort hlow

/-! ## 二、等距同构保持协体积

把 `mixedSpaceEquivComplex h1 h2`（一个普通线性等价，与等距同构
`mixedSpaceIsometryEquivComplex` 是同一个函数）记作 `e`。本节证明：对任意 `ℝ`-基 `b`，

`volume.real (fundamentalDomain b) = volume.real (fundamentalDomain (b.map e))`
（左边在 `mixedSpace K`，右边在 `ℂ`）。

证明思路：`ZSpan.measureReal_fundamentalDomain` 说基本域体积按行列式换基，
所以两边都等于「行列式 × 参照基的基本域体积」。只需找一组参照基 `b₀`，
使 `b₀` 与 `b₀.map e` 在各自空间里的基本域体积都等于 `1`。
Mathlib 的 `stdBasis` 正是这样的基：`volume_fundamentalDomain_stdBasis` 给出
`volume (fd stdBasis) = 1`；而 `stdBasis` 在 `e` 下的像恰好落在复平面的单位正方形上，
其体积也是 `1`。 -/

section CovolumeTransport

variable (h1 : InfinitePlace.nrRealPlaces K = 0) (h2 : InfinitePlace.nrComplexPlaces K = 1)

/-! ### 2.1 参照基：`stdBasis` 与复平面单位正方形 -/

/-- 虚二次域时，`stdBasis` 的指标类型 `index K` 恰有 `2` 个元素。 -/
theorem card_index_eq_two (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) : Fintype.card (index K) = 2 := by
  classical
  change Fintype.card ({w : InfinitePlace K // InfinitePlace.IsReal w} ⊕
    ({w : InfinitePlace K // InfinitePlace.IsComplex w} × Fin 2)) = 2
  have h1' : Fintype.card {w : InfinitePlace K // InfinitePlace.IsReal w} = 0 := h1
  have h2' : Fintype.card {w : InfinitePlace K // InfinitePlace.IsComplex w} = 1 := h2
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h1', h2']

/-- 复平面上的「单位正方形」：`Fin 2 → ℝ` 坐标下的 `[0,1) × [0,1)`。 -/
def unitSquare : Set ℂ :=
  Complex.measurableEquivPi ⁻¹' (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)

/-- 单位正方形的体积为 `1`。 -/
theorem volume_unitSquare : (volume : Measure ℂ) unitSquare = 1 := by
  classical
  have hmeas : NullMeasurableSet (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)
      (volume : Measure (Fin 2 → ℝ)) :=
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)).nullMeasurableSet
  have h := Complex.volume_preserving_equiv_pi.measure_preimage hmeas
  change (volume : Measure ℂ) (Complex.measurableEquivPi ⁻¹'
    (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)) = 1
  rw [h]
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

/-- **`stdBasis` 沿等距同构的像是单位正方形**。

`fundamentalDomain_stdBasis` 把 `stdBasis` 的基本域写成乘积形式：
实坐标部分是 `[0,1)` 区间的乘积，复坐标部分逐坐标落在复平面的单位正方形里。
虚二次域时实坐标部分为空（只有零），复坐标部分只有一个坐标，
所以 `e`（只取第二个因子、再取唯一复坐标）把基本域正好送到单位正方形。 -/
theorem image_fundamentalDomain_stdBasis (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (e : mixedSpace K ≃ₗ[ℝ] ℂ)
    (he : ∀ x : mixedSpace K, e x = x.2 (uniqueComplexPlace (K := K) h2)) :
    e '' ZSpan.fundamentalDomain (stdBasis K) = unitSquare := by
  classical
  haveI hU := unique_complexPlaces (K := K) h2
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [fundamentalDomain_stdBasis] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hz : e x = x.2 (uniqueComplexPlace (K := K) h2) := he x
    rw [hz]
    exact hx2 _ (Set.mem_univ _)
  · intro hz
    refine ⟨(0, fun _ => z), ?_, ?_⟩
    · rw [fundamentalDomain_stdBasis]
      constructor
      · rw [Set.mem_univ_pi]
        intro i
        exact ⟨le_refl 0, zero_lt_one⟩
      · rw [Set.mem_univ_pi]
        intro w
        rw [show w = uniqueComplexPlace (K := K) h2 from Subsingleton.elim w _]
        exact hz
    · rw [he]

/-- `stdBasis` 在 `ℂ` 中的像（一个 `ℝ`-基）的基本域体积为 `1`。 -/
theorem volume_real_fundamentalDomain_map_stdBasis (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (e : mixedSpace K ≃ₗ[ℝ] ℂ)
    (he : ∀ x : mixedSpace K, e x = x.2 (uniqueComplexPlace (K := K) h2)) :
    (volume : Measure ℂ).real (ZSpan.fundamentalDomain ((stdBasis K).map e)) = 1 := by
  classical
  rw [← ZSpan.map_fundamentalDomain (stdBasis K) e, image_fundamentalDomain_stdBasis h2 e he,
    measureReal_def, volume_unitSquare, ENNReal.toReal_one]

/-- 参照基：把 `stdBasis` 的指标类型 `index K` 重编到 `Fin 2`。

它的基本域体积为 `1`（`volume_fundamentalDomain_stdBasis` + `fundamentalDomain_reindex`），
它在 `ℂ` 中的像的基本域体积也是 `1`。 -/
noncomputable def refBasis : Basis (Fin 2) ℝ (mixedSpace K) :=
  (stdBasis K).reindex (Fintype.equivFinOfCardEq (card_index_eq_two h1 h2))

/-- 参照基的基本域体积为 `1`。 -/
theorem volume_real_fundamentalDomain_refBasis :
    (volume : Measure (mixedSpace K)).real (ZSpan.fundamentalDomain (refBasis h1 h2)) = 1 := by
  classical
  have hfd : ZSpan.fundamentalDomain (refBasis h1 h2) = ZSpan.fundamentalDomain (stdBasis K) :=
    ZSpan.fundamentalDomain_reindex (stdBasis K) (Fintype.equivFinOfCardEq (card_index_eq_two h1 h2))
  rw [hfd, measureReal_def, volume_fundamentalDomain_stdBasis, ENNReal.toReal_one]

/-- 参照基沿 `e` 的像的基本域体积也是 `1`。 -/
theorem volume_real_fundamentalDomain_refBasis_map (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (e : mixedSpace K ≃ₗ[ℝ] ℂ)
    (he : ∀ x : mixedSpace K, e x = x.2 (uniqueComplexPlace (K := K) h2)) :
    (volume : Measure ℂ).real (ZSpan.fundamentalDomain ((refBasis h1 h2).map e)) = 1 := by
  classical
  have hEq : (refBasis h1 h2).map e =
      ((stdBasis K).map e).reindex (Fintype.equivFinOfCardEq (card_index_eq_two h1 h2)) := by
    ext i
    simp [refBasis, Basis.map_apply, Basis.reindex_apply]
  rw [hEq, ZSpan.fundamentalDomain_reindex, volume_real_fundamentalDomain_map_stdBasis h2 e he]

/-- **等距同构保持基本域体积**：对任意 `ℝ`-基 `b`，

`volume (fd b) = volume (fd (b.map e))`，左边在 `mixedSpace K`、右边在 `ℂ`。

证明用行列式换基公式 `ZSpan.measureReal_fundamentalDomain` 把两边都归到参照基；
两个参照基（`refBasis` 与 `refBasis.map e`）的基本域体积都是 `1`，
而换基行列式在等距下不变（`Basis.det_map`）。 -/
theorem volume_real_fundamentalDomain_eq_map (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (e : mixedSpace K ≃ₗ[ℝ] ℂ)
    (he : ∀ x : mixedSpace K, e x = x.2 (uniqueComplexPlace (K := K) h2))
    (b : Basis (Fin 2) ℝ (mixedSpace K)) :
    (volume : Measure (mixedSpace K)).real (ZSpan.fundamentalDomain b) =
      (volume : Measure ℂ).real (ZSpan.fundamentalDomain (b.map e)) := by
  classical
  have hdet : ((refBasis h1 h2).map e).det (b.map e) = (refBasis h1 h2).det b := by
    rw [Basis.det_map]
    congr 1
    funext i
    simp [Basis.map_apply]
  calc (volume : Measure (mixedSpace K)).real (ZSpan.fundamentalDomain b)
      = |(refBasis h1 h2).det b| *
          (volume : Measure (mixedSpace K)).real (ZSpan.fundamentalDomain (refBasis h1 h2)) :=
        ZSpan.measureReal_fundamentalDomain b volume (refBasis h1 h2)
    _ = |(refBasis h1 h2).det b| := by rw [volume_real_fundamentalDomain_refBasis h1 h2, mul_one]
    _ = |((refBasis h1 h2).map e).det (b.map e)| := by rw [hdet]
    _ = |((refBasis h1 h2).map e).det (b.map e)| *
          (volume : Measure ℂ).real (ZSpan.fundamentalDomain ((refBasis h1 h2).map e)) := by
        rw [volume_real_fundamentalDomain_refBasis_map h1 h2 e he, mul_one]
    _ = (volume : Measure ℂ).real (ZSpan.fundamentalDomain (b.map e)) :=
        (ZSpan.measureReal_fundamentalDomain (b.map e) volume ((refBasis h1 h2).map e)).symm

/-! ### 2.2 把协体积搬到 `ℂ`

协体积的定义就是「任一基本域的测度」。任取呈现 `L` 的一个 `ℝ`-基 `b`，
`covol L = volume (fd b)`；而 `b.map e` 是呈现 `e '' L` 的 `ℝ`-基，
`covol (e '' L) = volume (fd (b.map e))`，两者由上一小节相等。 -/

/-- **协体积用基本域体积表示**：若 `span ℤ (range b) = L`，则 `covol L = volume (fd b)`。 -/
theorem covolume_eq_volume_real_fundamentalDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℝ E) (hb : Submodule.span ℤ (Set.range b) = L) :
    ZLattice.covolume L = volume.real (ZSpan.fundamentalDomain b) := by
  have h := ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (F := ZSpan.fundamentalDomain b) (by
      rw [← hb]
      exact ZSpan.isAddFundamentalDomain b volume)
  exact h

/-- `mixedSpaceEquivComplex` 的具体值：只保留唯一复坐标。 -/
theorem mixedSpaceEquivComplex_apply (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (x : mixedSpace K) :
    mixedSpaceEquivComplex (K := K) h1 h2 x = x.2 (uniqueComplexPlace (K := K) h2) := rfl

/-- 从 `ℂ` 回到 `mixedSpace K` 的连续线性等距。 -/
noncomputable def complexToMixedCLE (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) : ℂ ≃L[ℝ] mixedSpace K :=
  (mixedSpaceIsometryEquivComplex (K := K) h1 h2).symm.toContinuousLinearEquiv

/-- `mixedSpaceEquivComplex` 的逆，作为普通线性等价。

搬运 `ℤ`-基时只用这个（不用 `complexToMixedCLE`：后者是带等距证明的
连续线性等价，在类型检查时展开其证明项会让 `isDefEq` 爆炸）。 -/
noncomputable def mixedComplexInv (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) : ℂ ≃ₗ[ℝ] mixedSpace K :=
  (mixedSpaceEquivComplex (K := K) h1 h2).symm

/-- 把格 `L` 沿等距同构搬到 `ℂ` 上得到的格。 -/
noncomputable def complexLattice (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (L : Submodule ℤ (mixedSpace K)) :
    Submodule ℤ ℂ :=
  ZLattice.comap ℝ L (complexToMixedCLE (K := K) h1 h2).toLinearMap

/-- `complexLattice L` 是离散的（由 `ZLattice.comap` 的现成实例）。 -/
noncomputable instance instDiscreteTopologyComplexLattice (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (L : Submodule ℤ (mixedSpace K))
    [DiscreteTopology L] : DiscreteTopology (complexLattice h1 h2 L) :=
  inferInstanceAs (DiscreteTopology ↥(ZLattice.comap ℝ L (complexToMixedCLE (K := K) h1 h2).toLinearMap))

/-- `complexLattice L` 是 `ℝ`-格（由 `ZLattice.comap` 的现成实例）。 -/
noncomputable instance instIsZLatticeComplexLattice (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (L : Submodule ℤ (mixedSpace K))
    [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ (complexLattice h1 h2 L) :=
  inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ L (complexToMixedCLE (K := K) h1 h2).toLinearMap))

/-- `complexToMixedCLE` 是 `mixedSpaceEquivComplex` 的逆。 -/
theorem complexToMixedCLE_apply_mixedSpaceEquivComplex (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (y : mixedSpace K) :
    complexToMixedCLE (K := K) h1 h2 (mixedSpaceEquivComplex (K := K) h1 h2 y) = y :=
  LinearEquiv.symm_apply_apply (mixedSpaceEquivComplex (K := K) h1 h2) y

/-- `complexLattice` 就是 `L` 在 `mixedSpaceEquivComplex` 下的像。 -/
theorem complexLattice_eq_map (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (L : Submodule ℤ (mixedSpace K)) :
    complexLattice h1 h2 L =
      Submodule.map
        (LinearMap.restrictScalars ℤ (mixedSpaceEquivComplex (K := K) h1 h2).toLinearMap) L := by
  ext x
  simp only [complexLattice, ZLattice.comap, Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨(mixedSpaceEquivComplex (K := K) h1 h2).symm x, hx, ?_⟩
    simp
  · rintro ⟨y, hy, rfl⟩
    simpa only [LinearMap.coe_restrictScalars, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearEquiv.coe_coe,
      complexToMixedCLE] using
      (complexToMixedCLE_apply_mixedSpaceEquivComplex (K := K) h1 h2 y ▸ hy)

/-- **等距同构保持协体积**（目标 2）。

`mixedSpace K` 中格 `L` 的协体积，等于它在 `ℂ` 中的像 `complexLattice L` 的协体积。
几何（直径界）都在 `ℂ` 上做，再用这条把协体积的账搬回去。 -/
theorem covolume_complexLattice_eq (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (hfin : Module.finrank ℚ K = 2)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (complexLattice h1 h2 L) volume = ZLattice.covolume L volume := by
  classical
  haveI hdisc : DiscreteTopology (complexLattice h1 h2 L) := inferInstance
  haveI hzlat : IsZLattice ℝ (complexLattice h1 h2 L) := inferInstance
  have hfinE : Module.finrank ℝ (mixedSpace K) = 2 := by
    rw [mixedEmbedding.finrank, hfin]
  obtain ⟨b, hb⟩ := exists_basis_of_isZLattice L hfinE
  have he : ∀ x : mixedSpace K,
      mixedSpaceEquivComplex (K := K) h1 h2 x = x.2 (uniqueComplexPlace (K := K) h2) :=
    fun x => mixedSpaceEquivComplex_apply (K := K) h1 h2 x
  -- `b.map e` 呈现 `complexLattice L`
  have hspan : Submodule.span ℤ
      (Set.range (b.map (mixedSpaceEquivComplex (K := K) h1 h2))) = complexLattice h1 h2 L := by
    rw [complexLattice_eq_map h1 h2 L, ← hb]
    have hrange : Set.range (b.map (mixedSpaceEquivComplex (K := K) h1 h2)) =
        (LinearMap.restrictScalars ℤ (mixedSpaceEquivComplex (K := K) h1 h2).toLinearMap) ''
          Set.range b := by
      rw [Basis.coe_map, Set.range_comp]
      rfl
    rw [hrange, Submodule.span_image]
  rw [covolume_eq_volume_real_fundamentalDomain (complexLattice h1 h2 L)
      (b.map (mixedSpaceEquivComplex (K := K) h1 h2)) hspan,
    covolume_eq_volume_real_fundamentalDomain L b hb,
    volume_real_fundamentalDomain_eq_map h1 h2 (mixedSpaceEquivComplex (K := K) h1 h2) he b]

end CovolumeTransport

/-! ## 三、搬回 `mixedSpace K`：拼出 `HasSmallDiameterBasis`

现在把 `ℂ` 上的直径界原封不动搬回来。短向量上界与所有格向量的下界都在
`mixedSpace K` 里已有现成结论（`exists_head_short_zBasis`、
`absNorm_le_norm_sq_idealLattice`），沿等距同构搬运时范数不变，
协体积由第二节的 `covolume_complexLattice_eq` 保持。 -/

section Main

variable [IsTotallyComplex K]

/-- 虚二次域时 `idealLattice K I` 在 `ℂ` 中的像。 -/
noncomputable abbrev idealLatticeComplex (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Submodule ℤ ℂ :=
  complexLattice (IsTotallyComplex.nrRealPlaces_eq_zero K)
    (nrComplexPlaces_eq_one (K := K) hfin) (mixedEmbedding.idealLattice K I)

/-- **短向量基搬到 `ℂ`**：`idealLatticeComplex` 也有「头向量短」的 `ℤ`-基。 -/
theorem exists_head_short_zBasis_complexLattice (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ f : Basis (Fin 2) ℤ (idealLatticeComplex (K := K) hfin I),
      ‖((f 0 : idealLatticeComplex (K := K) hfin I) : ℂ)‖ ^ 2 ≤
        4 / Real.pi * ZLattice.covolume (mixedEmbedding.idealLattice K I) volume := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  obtain ⟨fL, hfL⟩ := exists_head_short_zBasis (K := K) hfin I
  let g : (mixedEmbedding.idealLattice K I) ≃ₗ[ℤ] idealLatticeComplex (K := K) hfin I :=
    ZLattice.comap_equiv ℝ (mixedEmbedding.idealLattice K I) (mixedComplexInv (K := K) h1 h2)
  let fM : Basis (Fin 2) ℤ (idealLatticeComplex (K := K) hfin I) := fL.map g
  have hval : ∀ x : (mixedEmbedding.idealLattice K I),
      ((g x : idealLatticeComplex (K := K) hfin I) : ℂ) =
        mixedSpaceEquivComplex (K := K) h1 h2 (x : mixedSpace K) := by
    intro x
    rw [show g x = ZLattice.comap_equiv ℝ (mixedEmbedding.idealLattice K I)
        (mixedComplexInv (K := K) h1 h2) x from rfl, ZLattice.comap_equiv_apply]
    rfl
  refine ⟨fM, ?_⟩
  have h0 : fM 0 = g (fL 0) := rfl
  rw [h0, hval]
  have hnorm : ‖mixedSpaceEquivComplex (K := K) h1 h2
      ((fL 0 : mixedEmbedding.idealLattice K I) : mixedSpace K)‖ =
      ‖((fL 0 : mixedEmbedding.idealLattice K I) : mixedSpace K)‖ :=
    (mixedSpaceIsometryEquivComplex (K := K) h1 h2).norm_map _
  rw [hnorm]
  exact hfL

/-- **所有非零格向量的下界搬到 `ℂ`**。 -/
theorem absNorm_le_norm_sq_complexLattice (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∀ x : ℂ, x ∈ idealLatticeComplex (K := K) hfin I → x ≠ 0 →
      (2 / Real.sqrt |(discr K : ℝ)|) *
        ZLattice.covolume (mixedEmbedding.idealLattice K I) volume ≤ ‖x‖ ^ 2 := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  intro x hx hx0
  have hmem : complexToMixedCLE (K := K) h1 h2 x ∈ mixedEmbedding.idealLattice K I := hx
  have hy0 : complexToMixedCLE (K := K) h1 h2 x ≠ 0 := by
    intro hzero
    apply hx0
    have hxdecomp : mixedSpaceEquivComplex (K := K) h1 h2
        (complexToMixedCLE (K := K) h1 h2 x) = x :=
      LinearEquiv.apply_symm_apply (mixedSpaceEquivComplex (K := K) h1 h2) x
    rw [hzero, map_zero] at hxdecomp
    exact hxdecomp.symm
  obtain ⟨α, hα, hαeq⟩ := (mem_idealLattice K I).mp hmem
  have hα0 : α ≠ 0 := by
    intro hαzero
    apply hy0
    rw [hαzero, map_zero] at hαeq
    exact hαeq.symm
  have hxdecomp : mixedSpaceEquivComplex (K := K) h1 h2 (mixedEmbedding K α) = x := by
    rw [hαeq]
    exact LinearEquiv.apply_symm_apply (mixedSpaceEquivComplex (K := K) h1 h2) x
  have hnorm : ‖x‖ = ‖mixedEmbedding K α‖ := by
    rw [← hxdecomp]
    exact (mixedSpaceIsometryEquivComplex (K := K) h1 h2).norm_map _
  have hbase := absNorm_le_norm_sq_idealLattice (K := K) hfin I α hα hα0
  calc (2 / Real.sqrt |(discr K : ℝ)|) *
        ZLattice.covolume (mixedEmbedding.idealLattice K I) volume
      ≤ ‖mixedEmbedding K α‖ ^ 2 := hbase
    _ = ‖x‖ ^ 2 := by rw [hnorm]

/-- **引理 2.1（虚二次域，主结果）**：分式理想格形 `I` 的格存在直径统一的 `ℤ`-基，

`(∑ i, ‖b i‖)^2 ≤ C · covol(I)`，常数 `C` 只依赖 `K`（取 `C = 10/π + √|D_K|` 即可）。

证明路线：把格沿等距同构搬到 `ℂ`，在 `ℂ` 上用面积等式与取整引理得到直径界
（`exists_basis_diameter_bound_complex`），再搬回 `mixedSpace K`。 -/
theorem hasSmallDiameterBasis_imaginaryQuadratic (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    HasSmallDiameterBasis
      (2 * (4 / Real.pi + 1 / (2 / Real.sqrt |(discr K : ℝ)|) + (4 / Real.pi) / 4)) I := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hB : (0 : ℝ) < 2 / Real.sqrt |(discr K : ℝ)| := by
    have hD : (0 : ℝ) < Real.sqrt |(discr K : ℝ)| :=
      Real.sqrt_pos_of_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))
    positivity
  obtain ⟨fM, hshort⟩ := exists_head_short_zBasis_complexLattice (K := K) hfin I
  have hlow := absNorm_le_norm_sq_complexLattice (K := K) hfin I
  have hcov := covolume_complexLattice_eq h1 h2 hfin (mixedEmbedding.idealLattice K I)
  have hshort' : ‖((fM 0 : idealLatticeComplex (K := K) hfin I) : ℂ)‖ ^ 2 ≤
      4 / Real.pi * ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume := by
    rw [hcov]
    exact hshort
  have hlow' : ∀ x : ℂ, x ∈ idealLatticeComplex (K := K) hfin I → x ≠ 0 →
      (2 / Real.sqrt |(discr K : ℝ)|) *
        ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume ≤ ‖x‖ ^ 2 := by
    intro x hx hx0
    rw [hcov]
    exact hlow x hx hx0
  obtain ⟨b', hspan', hbound'⟩ :=
    exists_basis_diameter_bound_complex (idealLatticeComplex (K := K) hfin I) fM hB hshort' hlow'
  refine ⟨b'.map (mixedSpaceEquivComplex (K := K) h1 h2).symm, ?_, ?_⟩
  · -- `ℤ`-张成搬回来
    have hrange : Set.range (b'.map (mixedSpaceEquivComplex (K := K) h1 h2).symm) =
        (mixedSpaceEquivComplex (K := K) h1 h2).symm '' Set.range b' := by
      rw [Basis.coe_map, Set.range_comp]
    rw [hrange]
    change Submodule.span ℤ ((LinearMap.restrictScalars ℤ
        (mixedSpaceEquivComplex (K := K) h1 h2).symm.toLinearMap) '' Set.range b') =
      mixedEmbedding.idealLattice K I
    rw [Submodule.span_image, hspan', idealLatticeComplex,
      complexLattice_eq_map h1 h2 (mixedEmbedding.idealLattice K I), ← Submodule.map_comp]
    have hcomp : (LinearMap.restrictScalars ℤ
          (mixedSpaceEquivComplex (K := K) h1 h2).symm.toLinearMap).comp
        (LinearMap.restrictScalars ℤ (mixedSpaceEquivComplex (K := K) h1 h2).toLinearMap) =
        LinearMap.id := by
      refine LinearMap.ext (fun z => ?_)
      show (mixedSpaceEquivComplex (K := K) h1 h2).symm
        ((mixedSpaceEquivComplex (K := K) h1 h2) z) = z
      exact LinearEquiv.symm_apply_apply _ z
    rw [hcomp, Submodule.map_id]
  · -- 范数界搬回来
    have hsum : (∑ i, ‖(b'.map (mixedSpaceEquivComplex (K := K) h1 h2).symm) i‖) =
        ∑ i, ‖b' i‖ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Basis.map_apply]
      exact (mixedSpaceIsometryEquivComplex (K := K) h1 h2).symm.norm_map (b' i)
    rw [hsum]
    have hcov := covolume_complexLattice_eq h1 h2 hfin (mixedEmbedding.idealLattice K I)
    calc (∑ i, ‖b' i‖) ^ 2
        ≤ 2 * (4 / Real.pi + 1 / (2 / Real.sqrt |(discr K : ℝ)|) + (4 / Real.pi) / 4) *
            ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume := hbound'
      _ = 2 * (4 / Real.pi + 1 / (2 / Real.sqrt |(discr K : ℝ)|) + (4 / Real.pi) / 4) *
            ZLattice.covolume (mixedEmbedding.idealLattice K I) volume := by rw [hcov]

/-- **引理 2.1（虚二次域，常数化简形式）**：统一常数可取
`C = 10/π + √|D_K|`，它只依赖 `K`。 -/
theorem hasSmallDiameterBasis_imaginaryQuadratic' (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    HasSmallDiameterBasis (10 / Real.pi + Real.sqrt |(discr K : ℝ)|) I := by
  have hD : (0 : ℝ) < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))
  have hconst : 2 * (4 / Real.pi + 1 / (2 / Real.sqrt |(discr K : ℝ)|) +
      (4 / Real.pi) / 4) = 10 / Real.pi + Real.sqrt |(discr K : ℝ)| := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hDne : Real.sqrt |(discr K : ℝ)| ≠ 0 := ne_of_gt hD
    field_simp
    ring
  rw [← hconst]
  exact hasSmallDiameterBasis_imaginaryQuadratic (K := K) hfin I

end Main

end RayClassHeckeMoment

/-! ## 四、公理检查

按 Mathlib 惯例，允许 `propext`、`Classical.choice`、`Quot.sound` 三条标准公理；
本文件没有使用 `sorry`、`admit` 或自定义 `axiom`。 -/

#print axioms RayClassHeckeMoment.volume_real_fundamentalDomain_orthonormalBasis_complex
#print axioms RayClassHeckeMoment.covolume_sq_eq_gram_complex
#print axioms RayClassHeckeMoment.exists_basis_diameter_bound_complex
#print axioms RayClassHeckeMoment.volume_real_fundamentalDomain_eq_map
#print axioms RayClassHeckeMoment.covolume_complexLattice_eq
#print axioms RayClassHeckeMoment.exists_head_short_zBasis_complexLattice
#print axioms RayClassHeckeMoment.absNorm_le_norm_sq_complexLattice
#print axioms RayClassHeckeMoment.hasSmallDiameterBasis_imaginaryQuadratic
#print axioms RayClassHeckeMoment.hasSmallDiameterBasis_imaginaryQuadratic'

/-
# 引理 2.1 的组装层：射线类中的理想计数 = 格点计数

论文第 151–216 行（引理 2.1）的证明骨架是

1. 取整理想 `𝔟` 代表射线类 `C`；
2. `C` 中的整理想恰是 `(α)·𝔟`；
3. 每个理想恰好对应 `w_𝔮` 个 `α`（相差一个 `u ≡ 1 (mod 𝔮)` 的整体单位）；
4. `M_C(x) = (1/w_𝔮) · #{α : |α|² ≤ x/N𝔟}`。

本文件把第 2–4 步完整证出来：

* `wqUnits q`：`u ∈ 𝒪_K^×` 且 `u ≡ 1 (mod 𝔮)` 的子群，
  `card_wqUnits`：它的基数恰好是工程里已有的 `wq K q`（论文的 `w_𝔮`）；
* `MCIdealSet q b x`：射线类 `[𝔟]` 中范数 `≤ x` 的非零整理想；
* `MCAlphaSet q b hb x`：生成元集合（`α ≠ 0`、`α ≡ 1 (mod 𝔮)`、`(α)𝔟` 整、`|α|² ≤ x/N𝔟`）；
* `idealMulAlpha`：`MCIdealSet × wqUnits → MCAlphaSet` 的双射，
  即「每个理想恰好对应 `w_𝔮` 个 `α`」；
* `card_MCAlphaSet_eq` / `MC_count_eq`：`#α = M_C(x) · w_𝔮`，
  以及论文第 170–174 行的 `M_C(x) = (1/w_𝔮)·#α`。

## 与论文 `1 + 𝔮𝔟⁻¹` 写法的关系

论文把生成元集合写成「`α ∈ 1 + 𝔮𝔟⁻¹`」（分式理想的成员关系）。本文件用
`IsOneMod K q α`（逐素位赋值定义）＋「`(α)𝔟` 是整理想」来刻画同一个集合。

一个方向已在下面证出：`α - 1 ∈ 𝔮𝔟⁻¹` 推出 `(α)𝔟` 是整理想
（`spanSingleton_mul_le_one_of_mem_rayCoset`）。反方向（把成员关系翻译成
逐素位赋值）本文件未做，见文末「缺口」。

本文件不含 `sorry`，不含自定义公理。
-/
