import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-
Copyright (c) 2025 RayClassHeckeMoment. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

open NumberField
open NumberField.mixedEmbedding
open scoped Classical


/-!
# 虚二次域的混合空间到复数域

本文件只处理「完全虚、复素位数等于 `1`」的代数数域 `K`。此时混合空间

```
mixedSpace K = ({w // w.IsReal} → ℝ) × ({w // w.IsComplex} → ℂ)
```

中的实坐标部分为空。因此：

* 乘积空间上确界范数等于第二个坐标的范数（`norm_mixedSpace_eq_snd`）；
* 混合空间线性同构于 `ℂ`（`mixedSpaceEquivComplex`），并且还是**等距**同构
  （`mixedSpaceIsometryEquivComplex`）；
* 由此可以在 `mixedSpace K` 上造出内积（`nonempty_innerProductSpace_mixedSpace`）。

这些结论是「把混合空间里的几何搬到 `ℂ` 里做」的基础。混合空间自带的上确界范数
与 `InnerProductSpace.ofNorm` 造出的内积在语法上不匹配，直接在上确界范数上做几何
会撞实例钻石；本文件只提供等距同构，真正的几何都在 `ℂ` 里完成。

## 主要结论

* `isEmpty_realPlaces`：没有实素位时实坐标的指标类型为空；
* `unique_complexPlaces` / `uniqueComplexPlace`：复素位只有唯一一个；
* `norm_pi_eq_of_forall_eq`：在单点指标下上确界范数就是该点的范数；
* `norm_mixedSpace_eq_snd`：混合空间的上确界范数等于复坐标部分的范数；
* `mixedSpaceEquivComplexPi`、`complexPiEquivComplex`、`mixedSpaceEquivComplex`：三步线性等价；
* `mixedSpaceIsometryEquivComplex`：合成后的等距同构；
* `complexEmbeddingOfRingOfIntegers`：整数环通过唯一复素位嵌入 `ℂ`；
* `map_integerLattice`：整数格的像就是该嵌入的像张成的 `ℤ`-模；
* `properSpace_mixedSpace`、`parallelogram_mixedSpace`、`nonempty_innerProductSpace_mixedSpace`、
  `mixedSpaceInnerProductSpace`：紧性与内积结构。
-/


namespace RayClassHeckeMoment

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- 没有实素位时，实素位的指标类型为空。

`nrRealPlaces K` 就是 `{w // w.IsReal}` 的基数；基数为零等价于类型为空。 -/
theorem isEmpty_realPlaces (h1 : InfinitePlace.nrRealPlaces K = 0) :
    IsEmpty { w : InfinitePlace K // w.IsReal } :=
  Fintype.card_eq_zero_iff.mp h1

/-- 复素位数等于 `1` 时，复素位的指标类型是单点类型。

用 `Fintype.card_eq_one_iff` 取出唯一的复素位，再装成 `Unique` 实例。 -/
@[reducible] def unique_complexPlaces (h2 : InfinitePlace.nrComplexPlaces K = 1) :
    Unique { w : InfinitePlace K // w.IsComplex } :=
  { default := Classical.choose (Fintype.card_eq_one_iff.mp h2)
    uniq := Classical.choose_spec (Fintype.card_eq_one_iff.mp h2) }

/-- 唯一的复素位。 -/
def uniqueComplexPlace (h2 : InfinitePlace.nrComplexPlaces K = 1) :
    { w : InfinitePlace K // w.IsComplex } :=
  (unique_complexPlaces h2).default

/-- 指标类型只有一个点时，函数的上确界范数等于它在这一点上的范数。 -/
theorem norm_pi_eq_of_forall_eq {α : Type*} [Fintype α] {w₀ : α} (f : α → ℂ)
    (h : ∀ w : α, w = w₀) : ‖f‖ = ‖f w₀‖ := by
  refine le_antisymm ?_ (norm_le_pi_norm f w₀)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro w
  rw [h w]

/-- 没有实素位时，混合空间的上确界范数等于复坐标部分的范数。

上确界范数是两个坐标范数的最大值；实坐标部分的指标类型为空，所以它的范数为零，
最大值就等于复坐标部分的范数。 -/
theorem norm_mixedSpace_eq_snd (h1 : InfinitePlace.nrRealPlaces K = 0) (x : mixedSpace K) :
    ‖x‖ = ‖x.2‖ := by
  haveI : IsEmpty { w : InfinitePlace K // w.IsReal } := isEmpty_realPlaces h1
  have hx : x.1 = 0 := funext fun w => isEmptyElim w
  rw [Prod.norm_def, hx, norm_zero, max_eq_right (norm_nonneg x.2)]

/-- 混合空间到复坐标函数空间的线性等价：只取第二个坐标。

逆映射把实坐标填成 `0`；因为没有实素位，实坐标部分本来就只能是零函数，所以左右逆都成立。 -/
def mixedSpaceEquivComplexPi (h1 : InfinitePlace.nrRealPlaces K = 0) :
    mixedSpace K ≃ₗ[ℝ] ({ w : InfinitePlace K // w.IsComplex } → ℂ) :=
  { toFun := fun x => x.2
    invFun := fun y => (0, y)
    left_inv := by
      intro x
      haveI : IsEmpty { w : InfinitePlace K // w.IsReal } := isEmpty_realPlaces h1
      exact Prod.ext (funext fun w => isEmptyElim w) rfl
    right_inv := fun y => rfl
    map_add' := fun x y => rfl
    map_smul' := fun c x => rfl }

/-- 复坐标函数空间到 `ℂ` 的线性等价：取唯一复素位上的坐标。 -/
def complexPiEquivComplex (h2 : InfinitePlace.nrComplexPlaces K = 1) :
    ({ w : InfinitePlace K // w.IsComplex } → ℂ) ≃ₗ[ℝ] ℂ :=
  { toFun := fun f => f (uniqueComplexPlace h2)
    invFun := fun z _ => z
    left_inv := by
      intro f
      funext w
      have hw : w = uniqueComplexPlace h2 := (unique_complexPlaces h2).uniq w
      rw [hw]
    right_inv := fun z => rfl
    map_add' := fun f g => rfl
    map_smul' := fun c f => rfl }

/-- 由复坐标函数空间到 `ℂ` 的线性等价保范。 -/
theorem complexPiEquivComplex_norm (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (y : { w : InfinitePlace K // w.IsComplex } → ℂ) :
    ‖(complexPiEquivComplex h2) y‖ = ‖y‖ := by
  have h := norm_pi_eq_of_forall_eq y (fun w => (unique_complexPlaces h2).uniq w)
  simpa [complexPiEquivComplex] using h.symm

/-- 混合空间到 `ℂ` 的线性等价：先取复坐标，再取唯一复素位上的坐标。 -/
def mixedSpaceEquivComplex (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) : mixedSpace K ≃ₗ[ℝ] ℂ :=
  mixedSpaceEquivComplexPi h1 ≪≫ₗ complexPiEquivComplex h2

/-- 混合空间到 `ℂ` 的**等距**线性等价。

线性部分是 `mixedSpaceEquivComplex`；保范性由 `complexPiEquivComplex_norm` 和
`norm_mixedSpace_eq_snd` 拼成。 -/
def mixedSpaceIsometryEquivComplex (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) : mixedSpace K ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := mixedSpaceEquivComplex h1 h2
  norm_map' := by
    intro x
    show ‖(complexPiEquivComplex h2) (mixedSpaceEquivComplexPi h1 x)‖ = ‖x‖
    rw [complexPiEquivComplex_norm]
    exact (norm_mixedSpace_eq_snd h1 x).symm

/-- 整数环通过唯一的复素位嵌入 `ℂ`。 -/
def complexEmbeddingOfRingOfIntegers (h2 : InfinitePlace.nrComplexPlaces K = 1) :
    NumberField.RingOfIntegers K →+* ℂ :=
  (uniqueComplexPlace h2).1.embedding.comp (algebraMap (NumberField.RingOfIntegers K) K)

/-- 混合嵌入里的整数环元素，经 `mixedSpaceEquivComplex` 后正好等于复嵌入的值。 -/
theorem mixedSpaceEquivComplex_apply_mixedEmbedding (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (a : NumberField.RingOfIntegers K) :
    mixedSpaceEquivComplex h1 h2
        (mixedEmbedding K ((algebraMap (NumberField.RingOfIntegers K) K) a)) =
      complexEmbeddingOfRingOfIntegers h2 a := by
  show ((mixedEmbedding K) ((algebraMap (NumberField.RingOfIntegers K) K) a)).2
      (uniqueComplexPlace h2) =
    (uniqueComplexPlace h2).1.embedding ((algebraMap (NumberField.RingOfIntegers K) K) a)
  rw [mixedEmbedding.mixedEmbedding_apply_isComplex]

/-- 整数格在 `mixedSpaceEquivComplex` 下的像，等于整数环复嵌入像张成的 `ℤ`-模。

两个方向都是逐元素验证：整数格的定义就是混合嵌入的像，而
`mixedSpaceEquivComplex_apply_mixedEmbedding` 说明这张像正好是复嵌入的像。 -/
theorem map_integerLattice (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) :
    Submodule.map (LinearMap.restrictScalars ℤ (mixedSpaceEquivComplex h1 h2).toLinearMap)
        (mixedEmbedding.integerLattice K) =
      Submodule.span ℤ (Set.range fun a => complexEmbeddingOfRingOfIntegers h2 a) := by
  apply le_antisymm
  · rintro z ⟨y, hy, rfl⟩
    have hy' : y ∈ LinearMap.range
        (((mixedEmbedding K).comp (algebraMap (NumberField.RingOfIntegers K) K)).toIntAlgHom.toLinearMap) :=
      hy
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hy'
    change mixedSpaceEquivComplex h1 h2
        (mixedEmbedding K ((algebraMap (NumberField.RingOfIntegers K) K) a)) ∈
      Submodule.span ℤ (Set.range fun a => complexEmbeddingOfRingOfIntegers h2 a)
    rw [mixedSpaceEquivComplex_apply_mixedEmbedding]
    exact Submodule.subset_span ⟨a, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨mixedEmbedding K ((algebraMap (NumberField.RingOfIntegers K) K) a), ?_, ?_⟩
    · exact LinearMap.mem_range.mpr ⟨a, rfl⟩
    · change mixedSpaceEquivComplex h1 h2
          (mixedEmbedding K ((algebraMap (NumberField.RingOfIntegers K) K) a)) =
        complexEmbeddingOfRingOfIntegers h2 a
      rw [mixedSpaceEquivComplex_apply_mixedEmbedding]

/-- 混合空间是紧空间。

它是有限个 `ℝ` 和 `ℂ` 因子的乘积，紧性由 Mathlib 的实例给出。 -/
theorem properSpace_mixedSpace : ProperSpace (mixedSpace K) :=
  inferInstance

/-- 混合空间的上确界范数满足平行四边形恒等式。

证明把点搬到 `ℂ`：等距同构保持范数，而 `ℂ` 上的平行四边形恒等式由内积实例给出。 -/
theorem parallelogram_mixedSpace (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (x y : mixedSpace K) :
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  let e := mixedSpaceIsometryEquivComplex h1 h2
  calc
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖
        = ‖e (x + y)‖ * ‖e (x + y)‖ + ‖e (x - y)‖ * ‖e (x - y)‖ := by
          rw [e.norm_map, e.norm_map]
    _ = 2 * (‖e x‖ * ‖e x‖ + ‖e y‖ * ‖e y‖) := by
          rw [map_add e x y, map_sub e x y]
          exact parallelogram_law_with_norm_mul ℝ (e x) (e y)
    _ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
          rw [e.norm_map, e.norm_map]

/-- 混合空间上存在与上确界范数相容的内积。

由 Fréchet–von Neumann–Jordan 定理（`InnerProductSpace.ofNorm`）：满足平行四边形
恒等式的范数可以升级成内积。 -/
theorem nonempty_innerProductSpace_mixedSpace (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) :
    Nonempty (InnerProductSpace ℝ (mixedSpace K)) :=
  ⟨InnerProductSpace.ofNorm ℝ (parallelogram_mixedSpace h1 h2)⟩

/-- 混合空间上的内积实例（由平行四边形恒等式造出）。

注意这个实例与混合空间自带的乘积范数在语法上不匹配，直接拿它做几何会撞实例钻石；
本项目的几何都在 `ℂ` 里完成，这个实例只用于记录「内积结构存在」。 -/
@[reducible] def mixedSpaceInnerProductSpace (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) : InnerProductSpace ℝ (mixedSpace K) :=
  (nonempty_innerProductSpace_mixedSpace h1 h2).some

end

end RayClassHeckeMoment
