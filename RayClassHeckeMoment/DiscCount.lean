import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open MeasureTheory
open MeasureTheory Pointwise


/-!
# 圆盘格点计数（一）：格设置与基本域

## 目标（论文第 196–204 行）

```
#((v + Λ) ∩ D_R) = πR²/covol(Λ) + O_K(R/λ₁(Λ) + 1)
```

## 可用基础设施

Mathlib 的 `ZSpan` 提供：

| 引理 | 内容 |
|---|---|
| `ZSpan.isAddFundamentalDomain` | 基本域平铺整个空间 |
| `ZSpan.measure_fundamentalDomain` | 基本域体积 |
| `ZSpan.setFinite_inter` | 有界集与格的交有限 |
| `ZSpan.norm_fract_le` | `‖fract b m‖ ≤ Σᵢ ‖bᵢ‖` |
| `ZSpan.fract_eq_self` | `fract b x = x ↔ x ∈ 基本域` |

`Complex.volume_ball` 给出圆盘面积。

## 本文件

格设置、基本域、「基本域内元素范数有界」。计数证明的第一块。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- 基本域（固定 `K = ℝ` 的类型版本，避免 elaboration 找错基域）。 -/
def fundDom (b : Module.Basis (Fin 2) ℝ ℂ) : Set ℂ := ZSpan.fundamentalDomain b

/-- 格点集：`Λ = span_ℤ {ω₁, ω₂}`。 -/
def latticeSet (b : Module.Basis (Fin 2) ℝ ℂ) : Set ℂ :=
  (Submodule.span ℤ (Set.range b) : Set ℂ)

/-- 基本域的体积，即**协体积**。 -/
noncomputable def covol (b : Module.Basis (Fin 2) ℝ ℂ) : ℝ :=
  volume.real (fundDom b)

/-- 基本域的「直径常数」`Σᵢ ‖bᵢ‖`。 -/
noncomputable def diamConst (b : Module.Basis (Fin 2) ℝ ℂ) : ℝ :=
  ∑ i, ‖b i‖

theorem diamConst_nonneg (b : Module.Basis (Fin 2) ℝ ℂ) : 0 ≤ diamConst b :=
  Finset.sum_nonneg fun i _ => norm_nonneg (b i)

/-- **基本域内点的范数界**：`x ∈ F ⟹ ‖x‖ ≤ diamConst b`。

来自 `ZSpan.norm_fract_le` 与 `ZSpan.fract_eq_self`。 -/
theorem norm_le_diamConst {x : ℂ} (hx : x ∈ fundDom b) : ‖x‖ ≤ diamConst b := by
  have hfix : ZSpan.fract b x = x := (ZSpan.fract_eq_self (b := b) (x := x)).mpr hx
  rw [← hfix]
  exact ZSpan.norm_fract_le (b := b) x

/-- **基本域内两点的距离界**：`‖x − y‖ ≤ 2·diamConst b`。 -/
theorem dist_le_two_diamConst {x y : ℂ} (hx : x ∈ fundDom b) (hy : y ∈ fundDom b) :
    ‖x - y‖ ≤ 2 * diamConst b := by
  have h1 : ‖x‖ ≤ diamConst b := norm_le_diamConst hx
  have h2 : ‖y‖ ≤ diamConst b := norm_le_diamConst hy
  have hsub : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := by
    calc ‖x - y‖ = dist x y := by rw [dist_eq_norm]
      _ ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = ‖x‖ + ‖y‖ := by simp [dist_eq_norm]
  linarith

/-- 基本域平移后的元素距平移量不超过 `diamConst b`。

这是「`l ∈ D_{R-d}` ⟹ `F + l ⊆ D_R`」的依据。 -/
theorem norm_sub_le_of_mem_vadd {l y : ℂ}
    (hy : ∃ x ∈ fundDom b, x + l = y) : ‖y - l‖ ≤ diamConst b := by
  obtain ⟨x, hx, hxl⟩ := hy
  rw [← hxl, add_sub_cancel_right]
  exact norm_le_diamConst hx

/-- **基本域平移落在扩大圆盘内**：`‖l‖ ≤ R` 且 `x ∈ F` 时 `‖x + l‖ ≤ R + d`。

这是计数上界的第一步：`l ∈ D_R` 时 `F + l ⊆ D_{R+d}`。 -/
theorem cell_subset_ball {R : ℝ} {l x : ℂ} (hl : ‖l‖ ≤ R) (hx : x ∈ fundDom b) :
    ‖x + l‖ ≤ R + diamConst b := by
  have h1 : ‖x‖ ≤ diamConst b := norm_le_diamConst hx
  calc ‖x + l‖ ≤ ‖x‖ + ‖l‖ := norm_add_le x l
    _ ≤ diamConst b + R := by linarith
    _ = R + diamConst b := by ring

/-- 格点落在闭球内者有限（`ZSpan.setFinite_inter`）。 -/
theorem finite_lattice_inter_ball (R : ℝ) :
    {l : ℂ | l ∈ latticeSet b ∧ ‖l‖ ≤ R}.Finite := by
  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : ℂ) R) := Metric.isBounded_closedBall
  have h := ZSpan.setFinite_inter (b := b) hbdd
  apply h.subset
  intro l hl
  simp only [Set.mem_inter_iff]
  exact ⟨Metric.mem_closedBall.mpr (by simpa using hl.2), hl.1⟩

/-- **平移不变**：基本域平移后体积不变。

用 `measure_preimage_add`（平移是保测变换）。 -/
theorem volume_image_add (l : ℂ) :
    volume ((fun x : ℂ => x + l) '' fundDom b) = volume (fundDom b) := by
  have h2 : (fun x : ℂ => x + l) '' fundDom b = (fun x : ℂ => x - l) ⁻¹' fundDom b := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x - l, hx, by ring⟩
  rw [h2]
  simp [sub_eq_add_neg]

end RayClassHeckeMoment

/-
# 圆盘格点计数（二）：有限不相交并的测度

基本域的各格点平移 `F + l`（`l ∈ Λ`）是 a.e. 互不相交的
（`IsAddFundamentalDomain.aedisjoint`）。所以有限个平移之并的测度
等于块数乘以单块测度。

## 关键

用 `MeasurableSet`（比 `NullMeasurableSet` 强）：
`ZSpan.fundamentalDomain_measurableSet` 给出基本域可测；
平移的原像可测（`MeasurableSet.preimage`），所以平移后的块可测。
再转成 `nullMeasurableSet` 喂给 `measure_biUnion_finset₀`（它接受 `AEDisjoint`）。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- 格点类型（`ℤ`-span 的元素）。 -/
abbrev LatticePt (b : Module.Basis (Fin 2) ℝ ℂ) :=
  ↥(Submodule.span ℤ (Set.range b))

/-- 格点平移基本域的体积不变。 -/
theorem volume_vadd_fundDom (l : LatticePt b) :
    volume ((l : ℂ) +ᵥ (fundDom b : Set ℂ)) = volume (fundDom b) := by
  have h : ((l : ℂ) +ᵥ (fundDom b : Set ℂ)) = (fun x : ℂ => x + (l : ℂ)) '' fundDom b := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, by rw [add_comm]; exact hyx⟩
    · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, by rw [add_comm]; exact hyx⟩
  rw [h]
  exact volume_image_add (l : ℂ)

/-- 格点平移基本域后仍可测。 -/
theorem measurableSet_vadd_fundDom (l : LatticePt b) :
    MeasurableSet ((l : ℂ) +ᵥ (fundDom b : Set ℂ)) := by
  have hF : MeasurableSet (fundDom b) := ZSpan.fundamentalDomain_measurableSet b
  have heq : ((l : ℂ) +ᵥ (fundDom b : Set ℂ)) =
      (fun x : ℂ => x - (l : ℂ)) ⁻¹' fundDom b := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [← hyx, add_comm (l : ℂ) y, add_sub_cancel_right]
      exact hy
    · intro hx
      exact ⟨x - (l : ℂ), hx, by ring⟩
  rw [heq]
  exact hF.preimage (by fun_prop : Measurable fun x : ℂ => x - (l : ℂ))

/-- **有限不相交并的测度**：格点集的有限子集，其基本域平移之并的测度等于块数乘协体积。 -/
theorem volume_biUnion_vadd_fundDom (T : Finset (LatticePt b)) :
    volume (⋃ l ∈ T, ((l : ℂ) +ᵥ (fundDom b : Set ℂ))) = T.card * volume (fundDom b) := by
  have hdisj : (↑T : Set (LatticePt b)).Pairwise
      (Function.onFun (AEDisjoint volume) (fun l => ((l : ℂ) +ᵥ (fundDom b : Set ℂ)))) := by
    intro a _ c _ hac
    exact (ZSpan.isAddFundamentalDomain b volume).aedisjoint hac
  have hmeas : ∀ l ∈ T, NullMeasurableSet ((l : ℂ) +ᵥ (fundDom b : Set ℂ)) volume :=
    fun l _ => (measurableSet_vadd_fundDom l).nullMeasurableSet
  rw [measure_biUnion_finset₀ hdisj hmeas]
  simp only [volume_vadd_fundDom, Finset.sum_const]
  ring

end RayClassHeckeMoment

/-
# 圆盘格点计数（三）：上界

## 目标

```
#(Λ ∩ D_R) · covol <= pi (R + d + 1)^2        (d = diamConst b)
```

## 为什么半径多 1

`F + l` 里每个点距 `l` 不超过 `d`，所以距原点不超过 `R + d`。
但 `Metric.ball` 是开球，要求严格小于，取等号就进不去。
放宽到 `R + d + 1` 即可。

这个 `+1` 不影响结论：展开是 `pi R^2 + O(R d) + O(d^2)`，
除以 `covol` 后是 `pi R^2/covol + O(R/sqrt covol) + O(1)`，正是论文要的形状。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- 落在半径 `R` 圆盘内的格点（作为 `LatticePt b` 的有限集）。 -/
noncomputable def latticeBall (R : ℝ) : Finset (LatticePt b) :=
  let h := finite_lattice_inter_ball (b := b) R
  h.toFinset.attach.map
    ⟨fun x => ⟨x.1, (h.mem_toFinset.mp x.2).1⟩,
      by
        intro a c hac
        simp only [Subtype.mk.injEq] at hac
        exact Subtype.ext hac⟩

/-- `latticeBall R` 的成员恰好是范数不超过 `R` 的格点。 -/
theorem mem_latticeBall {R : ℝ} {l : LatticePt b} :
    l ∈ latticeBall (b := b) R ↔ ‖(l : ℂ)‖ ≤ R := by
  constructor
  · intro hl
    simp only [latticeBall, Finset.mem_map] at hl
    obtain ⟨x, _, hx⟩ := hl
    have h1 := (finite_lattice_inter_ball (b := b) R).mem_toFinset.mp x.2
    rw [← hx]
    exact h1.2
  · intro hl
    simp only [latticeBall, Finset.mem_map]
    refine ⟨⟨(l : ℂ), (finite_lattice_inter_ball (b := b) R).mem_toFinset.mpr ?_⟩,
      Finset.mem_attach _ _, ?_⟩
    · exact ⟨l.2, hl⟩
    · simp

/-- `NNReal.pi` 提升到 `ENNReal` 后取 `toReal` 得 `Real.pi`。 -/
theorem toReal_coe_nnreal_pi : (↑NNReal.pi : ENNReal).toReal = Real.pi := by
  have hcoe : (↑NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num
  rw [hcoe, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- 复平面上圆盘的 `real` 体积是 `r^2 * pi`。 -/
theorem volume_real_ball_complex (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : ℂ) r) = r ^ 2 * Real.pi := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, toReal_coe_nnreal_pi]

/-- **圆盘计数上界**：`#(Λ ∩ D_R) * covol ≤ pi (R + d + 1)^2`。 -/
theorem card_mul_covol_le (R : ℝ) (hR : 0 ≤ R) :
    ((latticeBall (b := b) R).card : ℝ) * covol b
      ≤ Real.pi * (R + diamConst b + 1) ^ 2 := by
  -- 并包含在圆盘内
  have hsub : (⋃ l ∈ latticeBall (b := b) R, ((l : ℂ) +ᵥ (fundDom b : Set ℂ)))
      ⊆ Metric.ball (0 : ℂ) (R + diamConst b + 1) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx
    obtain ⟨l, hl, y, hy, rfl⟩ := hx
    have hl' : ‖(l : ℂ)‖ ≤ R := mem_latticeBall.mp hl
    have hy' : ‖y‖ ≤ diamConst b := norm_le_diamConst hy
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖(l : ℂ) +ᵥ y‖ = ‖(l : ℂ) + y‖ := by rw [vadd_eq_add]
      _ ≤ ‖(l : ℂ)‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R + diamConst b := by linarith
      _ < R + diamConst b + 1 := by linarith
  -- 并的体积 = card * covol
  have hunion : volume.real (⋃ l ∈ latticeBall (b := b) R,
      ((l : ℂ) +ᵥ (fundDom b : Set ℂ)))
      = ((latticeBall (b := b) R).card : ℝ) * covol b := by
    rw [measureReal_def, volume_biUnion_vadd_fundDom, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    simp [covol, measureReal_def]
  -- 单调 + 圆盘面积
  have hmono : volume.real (⋃ l ∈ latticeBall (b := b) R,
      ((l : ℂ) +ᵥ (fundDom b : Set ℂ)))
      ≤ volume.real (Metric.ball (0 : ℂ) (R + diamConst b + 1)) :=
    MeasureTheory.measureReal_mono hsub
  rw [hunion, volume_real_ball_complex _ (by linarith [diamConst_nonneg (b := b)])] at hmono
  calc ((latticeBall (b := b) R).card : ℝ) * covol b
      ≤ (R + diamConst b + 1) ^ 2 * Real.pi := hmono
    _ = Real.pi * (R + diamConst b + 1) ^ 2 := by ring

end RayClassHeckeMoment

/-
# 圆盘格点计数（四）：几何引理

## 目标

圆盘内每个点都属于某个基本域平移块，而且那个平移量已经落在半径 `R + d` 的圆盘内。

```lean
theorem exists_lattice_of_mem_ball {x : ℂ} (hx : x ∈ Metric.ball 0 R) :
    exists l : LatticePt b, ||l|| <= R + diamConst b /\
      exists y ∈ fundDom b, y + l = x
```

## 为什么可行

Mathlib 的 `ZSpan.exist_unique_vadd_mem_fundamentalDomain` 是**逐点**的
（不是几乎处处）：任给 `x`，存在唯一的格点 `v` 使 `v +ᵥ x ∈ F`。

于是 `x = (v +ᵥ x) - v`，取 `l = -v`、`y = v +ᵥ x` 即可。

范数界：

```
||l|| = ||v|| = ||(v + x) - x|| <= ||v + x|| + ||x|| <= d + R
```
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- **几何引理**：圆盘内的点必属于某个基本域平移块，且平移量在 `D_{R+d}` 内。 -/
theorem exists_lattice_of_mem_ball {R : ℝ} {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) R) :
    ∃ l : LatticePt b, ‖(l : ℂ)‖ ≤ R + diamConst b ∧
      ∃ y ∈ fundDom b, y + (l : ℂ) = x := by
  obtain ⟨v, hv, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (b := b) x
  have hv' : (v : ℂ) +ᵥ x ∈ fundDom b := hv
  refine ⟨-v, ?_, ⟨(v : ℂ) +ᵥ x, hv', ?_⟩⟩
  · -- 范数界
    rw [Submodule.coe_neg, norm_neg]
    have h1 : ‖(v : ℂ) +ᵥ x‖ ≤ diamConst b := norm_le_diamConst hv'
    have h2 : ‖(v : ℂ)‖ ≤ ‖(v : ℂ) +ᵥ x‖ + ‖x‖ := by
      have h := norm_sub_le ((v : ℂ) +ᵥ x) x
      rw [vadd_eq_add, add_sub_cancel_right] at h
      exact h
    have hxle : ‖x‖ ≤ R := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact le_of_lt hx
    linarith
  · -- 和等于 x
    show ((v : ℂ) +ᵥ x) + -(v : ℂ) = x
    rw [vadd_eq_add]
    ring

end RayClassHeckeMoment

/-
# 圆盘格点计数（五）：下界第一步

## 目标

```
volume(D_R) <= #(Lambda 交 D_{R+d}) * covol
```

## 推导

由 `exists_lattice_of_mem_ball`（逐点，不是几乎处处），圆盘内每个点都落在
某个 `l +ᵥ F` 里，且 `||l|| <= R + d`。所以是**集合包含**而非几乎处处包含：

```
D_R 包含于 并_{l ∈ Lambda 交 D_{R+d}} (l +ᵥ F)
```

取测度，再用「有限不相交并」那条即得。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- 圆盘被那些「格点在 `D_{R+d}` 内」的基本域平移块盖住。 -/
theorem ball_subset_biUnion (R : ℝ) :
    Metric.ball (0 : ℂ) R ⊆
      ⋃ l ∈ latticeBall (b := b) (R + diamConst b), ((l : ℂ) +ᵥ (fundDom b : Set ℂ)) := by
  intro x hx
  obtain ⟨l, hl, y, hy, hyl⟩ := exists_lattice_of_mem_ball (b := b) hx
  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨mem_latticeBall.mpr hl, ?_⟩⟩
  refine Set.mem_vadd_set.mpr ⟨y, hy, ?_⟩
  rw [vadd_eq_add, add_comm, hyl]

/-- 这些块都落在足够大的圆盘里（用于说明测度有限）。 -/
theorem biUnion_subset_ball (R : ℝ) (_hR : 0 ≤ R) :
    (⋃ l ∈ latticeBall (b := b) R, ((l : ℂ) +ᵥ (fundDom b : Set ℂ)))
      ⊆ Metric.ball (0 : ℂ) (R + diamConst b + 1) := by
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx
  obtain ⟨l, hl, y, hy, rfl⟩ := hx
  have hl' : ‖(l : ℂ)‖ ≤ R := mem_latticeBall.mp hl
  have hy' : ‖y‖ ≤ diamConst b := norm_le_diamConst hy
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖(l : ℂ) +ᵥ y‖ = ‖(l : ℂ) + y‖ := by rw [vadd_eq_add]
    _ ≤ ‖(l : ℂ)‖ + ‖y‖ := norm_add_le _ _
    _ ≤ R + diamConst b := by linarith
    _ < R + diamConst b + 1 := by linarith

/-- **下界第一步**：`volume(D_R) <= #(Lambda 交 D_{R+d}) * covol`。 -/
theorem volume_ball_le_card_mul_covol (R : ℝ) (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : ℂ) R)
      ≤ ((latticeBall (b := b) (R + diamConst b)).card : ℝ) * covol b := by
  -- 测度单调
  have hmono : volume (Metric.ball (0 : ℂ) R) ≤
      volume (⋃ l ∈ latticeBall (b := b) (R + diamConst b),
        ((l : ℂ) +ᵥ (fundDom b : Set ℂ))) :=
    measure_mono (ball_subset_biUnion (b := b) R)
  -- 并的测度有限（含于大圆盘）
  have htop : volume (⋃ l ∈ latticeBall (b := b) (R + diamConst b),
      ((l : ℂ) +ᵥ (fundDom b : Set ℂ))) ≠ ⊤ := by
    have hle : volume (⋃ l ∈ latticeBall (b := b) (R + diamConst b),
        ((l : ℂ) +ᵥ (fundDom b : Set ℂ)))
        ≤ volume (Metric.ball (0 : ℂ) (R + diamConst b + diamConst b + 1)) :=
      measure_mono (by
        intro x hx
        exact biUnion_subset_ball (b := b) (R + diamConst b) (by linarith [diamConst_nonneg (b := b)]) hx)
    refine ne_top_of_le_ne_top ?_ hle
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.coe_ne_top)
  -- 转成 real
  have hreal : volume.real (Metric.ball (0 : ℂ) R) ≤
      volume.real (⋃ l ∈ latticeBall (b := b) (R + diamConst b),
        ((l : ℂ) +ᵥ (fundDom b : Set ℂ))) :=
    MeasureTheory.measureReal_mono (ball_subset_biUnion (b := b) R) htop
  -- 并的体积
  have hunion : volume.real (⋃ l ∈ latticeBall (b := b) (R + diamConst b),
      ((l : ℂ) +ᵥ (fundDom b : Set ℂ)))
      = ((latticeBall (b := b) (R + diamConst b)).card : ℝ) * covol b := by
    rw [measureReal_def, volume_biUnion_vadd_fundDom, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    simp [covol, measureReal_def]
  rw [hunion] at hreal
  exact hreal

end RayClassHeckeMoment

/-
# 圆盘格点计数（六）：最终误差估计

## 目标

```
|#(Lambda 交 D_R) * covol - pi R^2| <= pi (2 R (d+1) + (d+1)^2)
```

其中 `d = diamConst b`。

## 推导

**上界**（已有 `card_mul_covol_le`）：`#(Λ∩D_R)·covol <= π(R+d+1)²`，故
`#(Λ∩D_R)·covol - πR² <= π((R+d+1)² - R²) = π(2R(d+1) + (d+1)²)`。

**下界**：不必数边界环。直接把下界式 `volume_ball_le_card_mul_covol` 里的半径换成 `R - d`：

```
π(R-d)^2 = volume(D_{R-d}) <= #(Λ∩D_{R-d})·covol <= #(Λ∩D_R)·covol
```

故 `πR² - #(Λ∩D_R)·covol <= π(R² - (R-d)²) = π(2Rd - d²)`。

两边都在 `π(2R(d+1) + (d+1)²)` 以内。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

theorem covol_nonneg (b : Module.Basis (Fin 2) ℝ ℂ) : 0 ≤ covol b := by
  rw [covol]
  positivity

/-- 半径大的包含半径小的（格点集单调）。 -/
theorem latticeBall_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    latticeBall (b := b) R₁ ⊆ latticeBall (b := b) R₂ := by
  intro l hl
  rw [mem_latticeBall] at hl ⊢
  linarith

/-- **圆盘格点计数的误差估计**。

```
|#(Lambda 交 D_R) * covol - pi R^2| <= pi (2 R (d+1) + (d+1)^2)
```

其中 `d = diamConst b`，要求 `d <= R`。 -/
theorem disc_counting (R : ℝ) (hR : 0 ≤ R) (hRd : diamConst b ≤ R) :
    |((latticeBall (b := b) R).card : ℝ) * covol b - Real.pi * R ^ 2|
      ≤ Real.pi * (2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2) := by
  set d := diamConst b with hd
  have hdnn : 0 ≤ d := by rw [hd]; exact diamConst_nonneg b
  have hR'd : 0 ≤ R - d := by linarith
  -- 下界用的中间结论
  have hlow : (R - d) ^ 2 * Real.pi ≤ ((latticeBall (b := b) R).card : ℝ) * covol b := by
    have hstep1 : volume.real (Metric.ball (0 : ℂ) (R - d))
        ≤ ((latticeBall (b := b) (R - d + diamConst b)).card : ℝ) * covol b :=
      volume_ball_le_card_mul_covol (b := b) (R - d) hR'd
    have hRsub : R - d + diamConst b = R := by rw [hd]; ring
    rw [hRsub] at hstep1
    -- 单调
    have hcard : ((latticeBall (b := b) (R - d)).card : ℝ)
        ≤ ((latticeBall (b := b) R).card : ℝ) := by
      have hsub := Finset.card_le_card (latticeBall_mono (b := b) (show R - d ≤ R by linarith))
      exact Nat.cast_le.mpr hsub
    have hstep2 : ((latticeBall (b := b) (R - d)).card : ℝ) * covol b
        ≤ ((latticeBall (b := b) R).card : ℝ) * covol b :=
      mul_le_mul_of_nonneg_right hcard (covol_nonneg b)
    rw [volume_real_ball_complex _ hR'd] at hstep1
    linarith
  -- 上界
  have hup : ((latticeBall (b := b) R).card : ℝ) * covol b
      ≤ Real.pi * (R + d + 1) ^ 2 := card_mul_covol_le (b := b) R hR
  rw [abs_sub_le_iff]
  constructor
  · have hexp1 : (R + d + 1) ^ 2 = R ^ 2 + (2 * R * (d + 1) + (d + 1) ^ 2) := by ring
    nlinarith [hup, hexp1, hR, hdnn]
  · have hpi : 0 < Real.pi := Real.pi_pos
    have key : Real.pi * R ^ 2 - ((latticeBall (b := b) R).card : ℝ) * covol b
        ≤ Real.pi * (R ^ 2 - (R - d) ^ 2) := by nlinarith [hlow]
    have hexp2 : R ^ 2 - (R - d) ^ 2 = 2 * R * d - d ^ 2 := by ring
    rw [hexp2] at key
    have hmono : 2 * R * d - d ^ 2 ≤ 2 * R * (d + 1) + (d + 1) ^ 2 := by nlinarith [hR, hdnn]
    nlinarith [key, hmono, hpi]

end RayClassHeckeMoment

open MeasureTheory Pointwise


/-
# 圆盘格点计数（七）：除以协体积

## 已有

`disc_counting`：

```
|#(Λ 交 D_R) · covol − πR²| ≤ π(2R(d+1) + (d+1)²)
```

## 这一步

两边除以 `covol`，得到**单位面积上的误差**：

```
|#(Λ 交 D_R) − πR²/covol| ≤ π(2R(d+1) + (d+1)²)/covol
```

左边就是「实际格点数 − 主项」的形式，右边是误差。

## 与论文符号的对应

- `πR²/covol` 是主项（格点密度的倒数乘以面积）
- 取 `R = √x`，右边是 `π(2√x(d+1)+(d+1)²)/covol`
- 用 `d ≍ √covol` 放缩即得 `O(√x/√covol + 1)`，即论文的 `O(√(x/Q) + 1)`

最后那步放缩见本文件后面的 `disc_counting_div` 与 `ray_count_shape`。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- 格点集是 `span ℤ` 的底集。 -/
theorem latticeSet_eq_coe (b : Module.Basis (Fin 2) ℝ ℂ) :
    latticeSet b = (Submodule.span ℤ (Set.range b) : Set ℂ) := rfl

/-- `latticeBall b R` 的基数等于「半径内格点」有限集的基数。 -/
theorem card_latticeBall (R : ℝ) :
    (latticeBall (b := b) R).card = (finite_lattice_inter_ball (b := b) R).toFinset.card := by
  unfold latticeBall
  simp

/-- 格形相同时，「半径内格点」的两个有限集相同。 -/
theorem toFinset_eq_of_span_eq {b₁ b₂ : Module.Basis (Fin 2) ℝ ℂ}
    (h : Submodule.span ℤ (Set.range b₁) = Submodule.span ℤ (Set.range b₂)) (R : ℝ) :
    (finite_lattice_inter_ball (b := b₁) R).toFinset
      = (finite_lattice_inter_ball (b := b₂) R).toFinset := by
  ext l
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  have h₁ : latticeSet b₁ = (Submodule.span ℤ (Set.range b₁) : Set ℂ) := latticeSet_eq_coe b₁
  have h₂ : latticeSet b₂ = (Submodule.span ℤ (Set.range b₂) : Set ℂ) := latticeSet_eq_coe b₂
  simp only [Set.mem_setOf_eq, h₁, h₂, h]

/-- **计数只依赖格形**：两组基张成同一个 `ℤ`-格时，圆盘内格点数相同。 -/
theorem card_latticeBall_eq_of_span_eq {b₁ b₂ : Module.Basis (Fin 2) ℝ ℂ}
    (h : Submodule.span ℤ (Set.range b₁) = Submodule.span ℤ (Set.range b₂)) (R : ℝ) :
    (latticeBall (b := b₁) R).card = (latticeBall (b := b₂) R).card := by
  rw [card_latticeBall (b := b₁), card_latticeBall (b := b₂),
    toFinset_eq_of_span_eq h R]

end RayClassHeckeMoment

/-
# 圆盘格点计数（十一）：协体积接上 Mathlib 的 `ZLattice.covolume`

## 为什么要接

本工程定义

```lean
noncomputable def covol (b : Module.Basis (Fin 2) ℝ ℂ) : ℝ := volume.real (fundDom b)
```

Mathlib 有一套独立的协体积接口 `ZLattice.covolume`，并且已经算好了理想格的协体积。
把两者接起来，理想格形的协体积就能直接从 Mathlib 取。

## 桥

```lean
ZLattice.covolume_eq_measure_fundamentalDomain :
  IsAddFundamentalDomain (↥L) F μ → ZLattice.covolume L μ = μ.real F
```

而 `ZSpan.isAddFundamentalDomain` 恰好给出所需的 `IsAddFundamentalDomain`。
另外 `IsZLattice ℝ (span ℤ (range b))` 有现成实例（`infer_instance` 即得），
所以这条桥不需要任何额外假设。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- **除以协体积**：单位面积上的格点计数误差。 -/
theorem disc_counting_div (R : ℝ) (hR : 0 ≤ R) (hdR : diamConst b ≤ R)
    (hcpos : 0 < covol b) :
    |((latticeBall (b := b) R).card : ℝ) - Real.pi * R ^ 2 / covol b|
      ≤ Real.pi * (2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2) / covol b := by
  have hbase := disc_counting (b := b) R hR hdR
  -- 把左边通分
  have heq : ((latticeBall (b := b) R).card : ℝ) - Real.pi * R ^ 2 / covol b
      = (((latticeBall (b := b) R).card : ℝ) * covol b - Real.pi * R ^ 2) / covol b := by
    field_simp
  rw [heq, abs_div, abs_of_pos hcpos]
  exact div_le_div_of_nonneg_right hbase hcpos.le

end RayClassHeckeMoment

/-
# 圆盘格点计数（八）：相似类常数的推论

## 背景

已有 `disc_counting_div`：

```
|#(Λ 交 D_R) − πR²/covol| ≤ π(2R(d+1) + (d+1)²)/covol
```

要化成论文的 `O(R/√covol + 1)`，需要把 `d` 和 `√covol` 联系起来。
定量形式是「`d² ≤ K·covol`」（固定相似类下 `d ≍ √covol`）。

## 本文件

四条干净的砖块，全部只依赖 `K ≥ 0`、`covol ≥ 0` 和 `d² ≤ K·covol`：

1. `2√x ≤ x + 1`
2. `(√x + 1)² ≤ 2(x + 1)`
3. `d ≤ √K · √covol`
4. `(d+1)² ≤ 4(K+1)(covol + 1)`

第 1 条是地基：`2√x ≤ x+1 ⟺ (√x−1)² ≥ 0`。
注意上下文里的 `Real.sqrt (covol b) > 0` 会干扰 `nlinarith`，所以抽成独立引理。
-/


namespace RayClassHeckeMoment

/-- **基本不等式**：`2√x ≤ x + 1`（`x ≥ 0`）。

等价于 `(√x − 1)² ≥ 0`。 -/
theorem two_sqrt_le_add_one (x : ℝ) (hx : 0 ≤ x) : 2 * Real.sqrt x ≤ x + 1 := by
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]

/-- 推论：`(√x + 1)² ≤ 2(x + 1)`。 -/
theorem sqrt_add_one_sq_le (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x + 1) ^ 2 ≤ 2 * (x + 1) := by
  have h := two_sqrt_le_add_one x hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith [h, hsq]

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- **相似类常数的第一推论**：`d ≤ √K · √covol`。 -/
theorem diamConst_le_sqrt (K : ℝ) (hK : 0 ≤ K) (hdnn : 0 ≤ diamConst b)
    (hdiam : (diamConst b) ^ 2 ≤ K * covol b) :
    diamConst b ≤ Real.sqrt K * Real.sqrt (covol b) := by
  have h1 : diamConst b ≤ Real.sqrt (K * covol b) := by
    rw [← Real.sqrt_sq hdnn]
    exact Real.sqrt_le_sqrt hdiam
  calc diamConst b ≤ Real.sqrt (K * covol b) := h1
    _ = Real.sqrt K * Real.sqrt (covol b) := Real.sqrt_mul hK (covol b)

/-- **相似类常数的第二推论**：`(d+1)² ≤ 4(K+1)(covol + 1)`。

证明：`d + 1 ≤ (√K+1)(√covol+1)`，平方后用第 2 条。 -/
theorem diamConst_add_one_sq_le (K : ℝ) (hK : 0 ≤ K) (hdnn : 0 ≤ diamConst b)
    (hcov : 0 ≤ covol b) (hdiam : (diamConst b) ^ 2 ≤ K * covol b) :
    (diamConst b + 1) ^ 2 ≤ 4 * (K + 1) * (covol b + 1) := by
  have hs : 0 ≤ Real.sqrt (covol b) := Real.sqrt_nonneg _
  have hKp : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hds : diamConst b ≤ Real.sqrt K * Real.sqrt (covol b) :=
    diamConst_le_sqrt K hK hdnn hdiam
  -- d + 1 ≤ (√K+1)(√covol+1)
  have h1 : diamConst b + 1 ≤ (Real.sqrt K + 1) * (Real.sqrt (covol b) + 1) := by
    nlinarith [hds, hKp, hs, mul_nonneg hKp hs]
  have h1n : 0 ≤ diamConst b + 1 := by linarith
  have hMn : 0 ≤ Real.sqrt K + 1 := by linarith
  have hNn : 0 ≤ Real.sqrt (covol b) + 1 := by linarith
  -- 平方
  have h2 : (diamConst b + 1) ^ 2
      ≤ ((Real.sqrt K + 1) * (Real.sqrt (covol b) + 1)) ^ 2 :=
    pow_le_pow_left₀ h1n h1 2
  have h3 : (Real.sqrt K + 1) ^ 2 ≤ 2 * (K + 1) := sqrt_add_one_sq_le K hK
  have h4 : (Real.sqrt (covol b) + 1) ^ 2 ≤ 2 * (covol b + 1) :=
    sqrt_add_one_sq_le (covol b) hcov
  have h3n : 0 ≤ (Real.sqrt K + 1) ^ 2 := by positivity
  have h4n : 0 ≤ (Real.sqrt (covol b) + 1) ^ 2 := by positivity
  have h5 : ((Real.sqrt K + 1) * (Real.sqrt (covol b) + 1)) ^ 2
      = (Real.sqrt K + 1) ^ 2 * (Real.sqrt (covol b) + 1) ^ 2 := by ring
  rw [h5] at h2
  have h6 : (Real.sqrt K + 1) ^ 2 * (Real.sqrt (covol b) + 1) ^ 2
      ≤ (2 * (K + 1)) * (2 * (covol b + 1)) :=
    mul_le_mul h3 h4 h4n (by linarith)
  nlinarith [h2, h6, hK, hcov]

end RayClassHeckeMoment

/-
# 圆盘格点计数（十）：计数只依赖格形，不依赖基的选取

`disc_counting` 的陈述带一个 `b : Module.Basis (Fin 2) ℝ ℂ`，但 `#(Λ ∩ D_R)` 数学上
只依赖**格形** `Λ`。把它证出来，接理想格形时就不必挑基。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- **协体积桥**：本工程的 `covol` 等于 Mathlib 的 `ZLattice.covolume`。

于是理想格形的协体积可以直接用 Mathlib 的 `covolume_idealLattice`。 -/
theorem covol_eq_zlattice_covolume (b : Module.Basis (Fin 2) ℝ ℂ) :
    covol b = ZLattice.covolume (Submodule.span ℤ (Set.range b)) := by
  have hF : IsAddFundamentalDomain (↥(Submodule.span ℤ (Set.range b))) (fundDom b)
      (volume : Measure ℂ) :=
    ZSpan.isAddFundamentalDomain b volume
  have h := ZLattice.covolume_eq_measure_fundamentalDomain
    (Submodule.span ℤ (Set.range b)) (volume : Measure ℂ) hF
  rw [covol]
  exact h.symm

/-- 反过来写的形式（有时更好用）。 -/
theorem zlattice_covolume_eq_covol (b : Module.Basis (Fin 2) ℝ ℂ) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = covol b :=
  (covol_eq_zlattice_covolume b).symm

/-- 协体积为正（基张成的格非退化）。 -/
theorem covol_pos (b : Module.Basis (Fin 2) ℝ ℂ) : 0 < covol b := by
  rw [covol_eq_zlattice_covolume]
  exact ZLattice.covolume_pos (μ := volume) _

end RayClassHeckeMoment

/-
# 圆盘格点计数（十二）：不依赖基的格形形式

## 为什么要这一步

`disc_counting` 的陈述带一个 `b : Module.Basis (Fin 2) ℝ ℂ`。但接理想格形时，
困难恰恰在于**造不出那个基**（Mathlib 的 `IsZLattice.basis` 只覆盖 `ι → ℝ`）。

如果把计数改写成**只依赖格形 `Λ : Submodule ℤ ℂ`** 的形式，那接理想时就只剩一件事：
证明「某个格形等于理想对应的格形」——纯数论问题，不需要构造基。

## 本文件

1. `covol_eq_of_span_eq`：协体积只依赖格形（用 `ZLattice.covolume` 桥）
2. `latticeCount`：不依赖基的格点计数函数
3. `latticeCount_eq_card`：与基的版本一致
4. `disc_counting_count`：计数误差的基无关形式
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- **协体积只依赖格形**：两组基张成同一个 `ℤ`-格时协体积相同。

由 `covol_eq_zlattice_covolume` 把两边都换成 `ZLattice.covolume` 即得。 -/
theorem covol_eq_of_span_eq {b₁ b₂ : Module.Basis (Fin 2) ℝ ℂ}
    (h : Submodule.span ℤ (Set.range b₁) = Submodule.span ℤ (Set.range b₂)) :
    covol b₁ = covol b₂ := by
  rw [covol_eq_zlattice_covolume, covol_eq_zlattice_covolume, h]

/-- **不依赖基的格点计数**：格形 `Λ` 中范数不超过 `R` 的点的个数。 -/
noncomputable def latticeCount (Λ : Submodule ℤ ℂ) (R : ℝ) : ℕ :=
  {l : ℂ | l ∈ Λ ∧ ‖l‖ ≤ R}.ncard

/-- 格形版本的计数等于基版本的计数。 -/
theorem latticeCount_eq_card (b : Module.Basis (Fin 2) ℝ ℂ) (R : ℝ) :
    latticeCount (Submodule.span ℤ (Set.range b)) R = (latticeBall (b := b) R).card := by
  have hset : {l : ℂ | l ∈ (Submodule.span ℤ (Set.range b)) ∧ ‖l‖ ≤ R}
      = {l : ℂ | l ∈ latticeSet b ∧ ‖l‖ ≤ R} := rfl
  rw [latticeCount, hset]
  have hfin : {l : ℂ | l ∈ latticeSet b ∧ ‖l‖ ≤ R}.Finite :=
    finite_lattice_inter_ball (b := b) R
  rw [Set.ncard_eq_toFinset_card _ hfin, card_latticeBall (b := b) R]

/-- **计数误差的格形形式**：只依赖格形 `Λ` 和一个呈现它的基 `b`。

因为 `latticeCount` 与 `covol` 都只依赖格形（上两条），
这条定理里的 `b` 只是用来提供 `diamConst` 的辅助量——
换一个同样呈现 `Λ` 的基，左边完全不变。 -/
theorem disc_counting_count (b : Module.Basis (Fin 2) ℝ ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hRd : diamConst b ≤ R) :
    |(latticeCount (Submodule.span ℤ (Set.range b)) R : ℝ) * covol b - Real.pi * R ^ 2|
      ≤ Real.pi * (2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2) := by
  rw [latticeCount_eq_card]
  exact disc_counting (b := b) R hR hRd

/-- **格形形式的完整版**：给定任意呈现 `Λ` 的基 `b`，计数误差成立。

这条是接理想格形时的直接入口：只需找到**一个**基呈现理想格形，
不用管它是怎么来的。 -/
theorem disc_counting_lattice (Λ : Submodule ℤ ℂ) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ) (R : ℝ) (hR : 0 ≤ R)
    (hRd : diamConst b ≤ R) :
    |(latticeCount Λ R : ℝ) * covol b - Real.pi * R ^ 2|
      ≤ Real.pi * (2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2) := by
  rw [← hb]
  exact disc_counting_count (b := b) R hR hRd

end RayClassHeckeMoment

/-
# 圆盘格点计数（十三）：化成论文引理 2.1 的形状

## 目标

`disc_counting_div`：

```
|#(Λ∩D_R) − πR²/covol| ≤ π(2R(d+1) + (d+1)²)/covol
```

化成论文引理 2.1 的 `O(R/√covol + 1)` 形状。用**纯乘法形式**避免除法的重写麻烦：

```
|#(Λ∩D_R) − πR²/covol| · covol ≤ 8π(K+1)·(R·√covol + covol)
```

两边除以 `covol > 0` 即得 `|# − πR²/covol| ≤ 8π(K+1)(R/√covol + 1)`。

## 放缩（四条基础引理）

- `diamConst_le_sqrt`：`d ≤ √K·√covol`
- `diamConst_add_one_sq_le`：`(d+1)² ≤ 4(K+1)(covol+1)`
- 记 `s = √covol ≥ 1`

```
2R(d+1) ≤ 2R(√K·s+1) ≤ 4R(K+1)s
(d+1)² ≤ 4(K+1)(s²+1) ≤ 8(K+1)s²  = 8(K+1)·covol
```

合计 `≤ 4π(K+1)(Rs + 2s²) ≤ 8π(K+1)(Rs + s²)`。
-/


namespace RayClassHeckeMoment

variable {b : Module.Basis (Fin 2) ℝ ℂ}

/-- `√K ≤ K + 1`（`K ≥ 0`）。 -/
theorem real_sqrt_le_add_one (K : ℝ) (hK : 0 ≤ K) : Real.sqrt K ≤ K + 1 := by
  nlinarith [Real.sq_sqrt hK, Real.sqrt_nonneg K, sq_nonneg (Real.sqrt K - 1)]

/-- **论文引理 2.1 的计数误差形状**（乘法形式，格形版本）。

```
|#(Λ∩D_R) − πR²/covol| · covol ≤ 8π(K+1)·(R·√covol + covol)
```

常数只依赖相似类常数 `K`，与 `R` 无关——这正是论文强调的「误差一致」。 -/
theorem ray_count_shape (R : ℝ) (hR : 0 ≤ R) (K : ℝ) (hK : 0 ≤ K)
    (hdiam : (diamConst b) ^ 2 ≤ K * covol b) (hcov1 : 1 ≤ covol b)
    (hdR : diamConst b ≤ R) :
    |(latticeCount (Submodule.span ℤ (Set.range b)) R : ℝ) - Real.pi * R ^ 2 / covol b|
        * covol b
      ≤ 8 * Real.pi * (K + 1) * (R * Real.sqrt (covol b) + covol b) := by
  rw [latticeCount_eq_card]
  have hcpos : 0 < covol b := lt_of_lt_of_le one_pos hcov1
  have hdnn : 0 ≤ diamConst b := diamConst_nonneg b
  have hs : 0 ≤ Real.sqrt (covol b) := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt (covol b) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcov1
  have hs2 : Real.sqrt (covol b) ^ 2 = covol b := Real.sq_sqrt hcpos.le
  have hpi := Real.pi
  have hppi : 0 < Real.pi := Real.pi_pos
  have hKp : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  -- 砖块 1：d ≤ √K·s
  have hds : diamConst b ≤ Real.sqrt K * Real.sqrt (covol b) :=
    diamConst_le_sqrt (b := b) K hK hdnn hdiam
  -- 砖块 2：(d+1)² ≤ 4(K+1)(covol+1)
  have hsq : (diamConst b + 1) ^ 2 ≤ 4 * (K + 1) * (covol b + 1) :=
    diamConst_add_one_sq_le (b := b) K hK hdnn hcpos.le hdiam
  -- 砖块 3：(d+1)² ≤ 8(K+1)·covol
  have hB : (diamConst b + 1) ^ 2 ≤ 8 * (K + 1) * covol b := by
    rw [← hs2]
    nlinarith [hsq, hcov1, hK, hs]
  -- 砖块 4：2R(d+1) ≤ 4R(K+1)·s
  have hK1 : Real.sqrt K ≤ K + 1 := real_sqrt_le_add_one K hK
  have hA : 2 * R * (diamConst b + 1) ≤ 4 * R * (K + 1) * Real.sqrt (covol b) := by
    have h1 : diamConst b + 1 ≤ Real.sqrt K * Real.sqrt (covol b) + 1 := by linarith
    have h2 : Real.sqrt K * Real.sqrt (covol b) + 1
        ≤ 2 * (K + 1) * Real.sqrt (covol b) := by
      nlinarith [hK1, hs, hs1, hK]
    have h3 : diamConst b + 1 ≤ 2 * (K + 1) * Real.sqrt (covol b) := by linarith
    nlinarith [h3, hR]
  -- 乘 covol
  have hbase := disc_counting_div (b := b) R hR hdR hcpos
  have hmul : |((latticeBall (b := b) R).card : ℝ) - Real.pi * R ^ 2 / covol b| * covol b
      ≤ Real.pi * (2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hbase hcpos.le
    rwa [div_mul_cancel₀ _ hcpos.ne'] at h
  -- 分子放缩
  have hnum : Real.pi * (2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2)
      ≤ 8 * Real.pi * (K + 1) * (R * Real.sqrt (covol b) + covol b) := by
    have h1 : 2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2
        ≤ 8 * (K + 1) * (R * Real.sqrt (covol b) + covol b) := by
      nlinarith [hA, hB, hR, hs, hK]
    calc Real.pi * (2 * R * (diamConst b + 1) + (diamConst b + 1) ^ 2)
        ≤ Real.pi * (8 * (K + 1) * (R * Real.sqrt (covol b) + covol b)) :=
          mul_le_mul_of_nonneg_left h1 hppi.le
      _ = 8 * Real.pi * (K + 1) * (R * Real.sqrt (covol b) + covol b) := by ring
  exact hmul.trans hnum

end RayClassHeckeMoment
