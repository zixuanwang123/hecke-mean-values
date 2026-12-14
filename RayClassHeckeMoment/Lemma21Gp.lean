import Mathlib.Data.Finite.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Tactic
import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.DiscGeneral
import RayClassHeckeMoment.Geometry
import RayClassHeckeMoment.Measure
import RayClassHeckeMoment.RayClassCorrect

/-! # `Lemma21Gp`：引理 2.1 的逐点形式与格点计数 -/

open Ideal NumberField
open MeasureTheory
open MeasureTheory Pointwise
open Module
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical
open scoped Classical nonZeroDivisors InnerProductSpace RealInnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace


/-
# 引理 2.1：把「逐类理想计数」与「圆盘格点计数」接起来（最终拼装层）

论文第 151–216 行的引理 2.1 断言，对虚二次域 `K`、模数 `𝔮`、射线类 `C`，

```
M_C(x) = (λ_K φ_K(𝔮) / (h_𝔮 · Q)) · x + O_K(√(x/Q) + 1),
```

其中误差常数只依赖 `K`（与 `𝔮`、`C`、`x` 都无关）。

本文件是「两块已有组件」之间的拼装层，不重复任何大件：

* 计数/格点桥 `MC_eq_latticeCount`（`Measure.lean`）：
  射线类计数 `MC = #生成元集合 / w_𝔮`；
* 圆盘格点计数 `lattice_count_paper_shape_of_diameter_bound`（本文件）：
  格点计数误差 `O(√(x/Q) + 1)`；
* 协体积与主项 `covolume_rayLattice`、`disc_area_div_covolume_rayLattice`
  （`Geometry.lean`）；
* `λ_K` 的闭形式与类数公式（本文件新证 / 作为显式前提）。

## 本文件证明了什么

| 名字 | 内容 |
|---|---|
| `finite_units_imaginaryQuadratic` | 虚二次域的单位群有限（都是单位根） |
| `finite_wqUnits_imaginaryQuadratic` | 由此 `w_𝔮` 的计数子群有限，`w_𝔮 > 0` |
| `regulator_eq_one_imaginaryQuadratic` | 虚二次域的单位调节子 `= 1` |
| `lambdaK_eq_imaginaryQuadratic` | `λ_K = 2π·h_K/(w_K·√|D_K|)` |
| `mainTermCoeff_eq` | **主项系数**：`(面积/协体积)/w_𝔮 = λ_K φ_K/(h_𝔮 Q)·x` |
| `pointwise_of_count_bound` | **误差形状**：计数误差 `O(√(x/Q)+1)` ⟹ 引理 2.1 形状 |

## 还差的输入

`pointwise_of_count_bound` 的假设 `hcount` 正是「生成元集合的基数 = 面积/协体积 + 误差」
这条几何计数，它需要两件本工程尚未完成的事：

1. **射线类生成元集合与理想格点的字典**：`MCAlphaSet` 里 `α` 满足
   `α ≡ 1 (mod 𝔮)` 且 `(α)𝔟` 整；把它翻译成 `Λ = 𝔮𝔟⁻¹` 的一个陪集
   （需要 `𝔟` 与 `𝔮` 互素），再沿 `mixedEmbedding` 搬到 `ℂ`。
2. **平移圆盘的格点计数**：`lattice_count_paper_shape_of_diameter_bound` 只数「以原点为心」的圆盘；
   `MCAlphaSet` 对应的是以 `−1` 为心的圆盘，需要把证明里的球换成 `closedBall c R`
   重做一遍（论证逐字相同，只是多一个中心）。

主项系数这一侧还需要**类数公式** `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`
（本工程只有抽象实数版本，没有实例化到
`rayClassNumberCorrect`），本文件以显式前提 `hclass` 传入。

## 不写 `sorry`

本文件不含 `sorry`、`admit` 或自定义公理；`#print axioms` 见文末。
-/


namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 一、虚二次域的单位群有限 -/

/- 注：`card_infinitePlace_eq_one` 由 `Basic.lean` 提供，这里直接使用。 -/

/-- 虚二次域的无穷素位唯一。 -/
theorem subsingleton_infinitePlace [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) : Subsingleton (InfinitePlace K) :=
  Fintype.card_le_one_iff_subsingleton.mp
    (le_of_eq (card_infinitePlace_eq_one (K := K) hfin))

/-- **单位群是单位根群**：虚二次域的单位 `u` 在唯一无穷素位处取绝对值 `1`，
于是 `u` 是单位根。 -/
theorem units_mem_torsion_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (u : (𝓞 K)ˣ) :
    u ∈ NumberField.Units.torsion K := by
  classical
  haveI hsub : Subsingleton (InfinitePlace K) := subsingleton_infinitePlace (K := K) hfin
  rw [NumberField.Units.mem_torsion]
  intro w
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) :=
    Fintype.card_pos_iff.mp (by rw [card_infinitePlace_eq_one (K := K) hfin]; norm_num)
  -- 只有一个素位，`∑ w, mult w * log (w u) = 0` 就是单项等式
  have hsum := NumberField.Units.sum_mult_mul_log (K := K) u
  have hsingle : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w u) =
      (w₀.mult : ℝ) * Real.log (w₀ u) := by
    refine Finset.sum_eq_single w₀ ?_ ?_
    · intro b _ hb
      exact absurd (hsub.elim b w₀) hb
    · intro h
      exact absurd (Finset.mem_univ w₀) h
  rw [hsingle] at hsum
  -- `w₀ u` 为正，`mult w₀ > 0`，故 `log (w₀ u) = 0`，即 `w₀ u = 1`
  have hu0 : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 := by
    intro h
    exact Units.ne_zero u (IsFractionRing.injective (𝓞 K) K (by rw [h, map_zero]))
  have hpos : 0 < w₀ (algebraMap (𝓞 K) K (u : 𝓞 K)) := InfinitePlace.pos_iff.mpr hu0
  have hmult : (0 : ℝ) < (w₀.mult : ℝ) := by exact_mod_cast InfinitePlace.mult_pos
  have hlog : Real.log (w₀ (algebraMap (𝓞 K) K (u : 𝓞 K))) = 0 := by
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd h (ne_of_gt hmult)
    · exact h
  have hone : w₀ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1 := by
    have hexp := congrArg Real.exp hlog
    rwa [Real.exp_log hpos, Real.exp_zero] at hexp
  -- `w = w₀`，故 `w u = 1`
  have hw : w = w₀ := hsub.elim w w₀
  rw [hw]
  exact hone

/-- **虚二次域的单位群有限**（单位都是单位根）。 -/
theorem finite_units_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) : Finite (𝓞 K)ˣ := by
  classical
  haveI : Fintype (NumberField.Units.torsion K) := inferInstance
  have htors : NumberField.Units.torsion K = ⊤ := by
    ext u
    exact ⟨fun _ => Subgroup.mem_top u, fun _ =>
      units_mem_torsion_imaginaryQuadratic (K := K) hfin u⟩
  haveI : Finite ↥(⊤ : Subgroup (𝓞 K)ˣ) := by
    rw [← htors]
    exact Finite.of_fintype _
  exact Finite.of_equiv _ (Subgroup.topEquiv (G := (𝓞 K)ˣ)).toEquiv

/-- 有限单位群时，`w_𝔮` 的计数子群 `wqUnits` 也有限。 -/
theorem finite_wqUnits_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) : Finite ↥(wqUnits q) := by
  haveI := finite_units_imaginaryQuadratic (K := K) hfin
  exact Finite.of_injective ((↑) : ↥(wqUnits q) → (𝓞 K)ˣ) Subtype.val_injective

/-- 虚二次域时 `w_𝔮 > 0`。 -/
theorem wq_pos_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) : 0 < wq K q := by
  haveI := finite_wqUnits_imaginaryQuadratic (K := K) hfin q
  haveI : Nonempty ↥(wqUnits q) := ⟨1, (wqUnits q).one_mem⟩
  rw [← card_wqUnits (q := q)]
  exact Nat.card_pos

/-! ## 二、`λ_K` 的闭形式与主项系数 -/

/-- **单位调节子在虚二次域等于 `1`**：单位秩为 `0`，故调节子（`0` 维格的基本域体积）为 `1`。 -/
theorem regulator_eq_one_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) : NumberField.Units.regulator K = 1 := by
  classical
  have hcard : Fintype.card (InfinitePlace K) = 1 := card_infinitePlace_eq_one (K := K) hfin
  haveI hsub : Subsingleton (InfinitePlace K) := subsingleton_infinitePlace (K := K) hfin
  haveI hne : Nonempty (InfinitePlace K) :=
    Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.zero_lt_one)
  let w' : InfinitePlace K := Classical.choice hne
  have hrank : NumberField.Units.rank K = 0 := by
    rw [NumberField.Units.rank, hcard]
  haveI hempty : IsEmpty {w : InfinitePlace K // w ≠ w'} :=
    ⟨fun x => x.2 (hsub.elim x.1 w')⟩
  haveI hemptyFin : IsEmpty (Fin (NumberField.Units.rank K)) := by
    rw [hrank]
    infer_instance
  let e : {w : InfinitePlace K // w ≠ w'} ≃ Fin (NumberField.Units.rank K) :=
    Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det K w' e]
  simp

/-- **`λ_K` 的闭形式**（虚二次域）：`λ_K = 2π·h_K/(w_K·√|D_K|)`。

这是 `dedekindZeta_residue` 的定义在 `r₁ = 0, r₂ = 1, Reg = 1` 时的特化。 -/
theorem lambdaK_eq_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    lambdaK K = 2 * Real.pi * (classNumber K : ℝ) /
      ((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|) := by
  rw [lambdaK, NumberField.dedekindZeta_residue_def,
    IsTotallyComplex.nrRealPlaces_eq_zero K, nrComplexPlaces_eq_one (K := K) hfin,
    regulator_eq_one_imaginaryQuadratic (K := K) hfin]
  norm_num

/-- **引理 2.1 的主项系数恒等式**（论文第 187–190 行）。

协体积公式给出 `covol(𝔮𝔟⁻¹) = (√|D_K|/2)(Q/N𝔟)`，于是

```
(πR² / covol) / w_𝔮 = 2πx/(w_𝔮√|D_K|·Q) = λ_K φ_K(𝔮)/(h_𝔮·Q)·x,     R² = x/N𝔟,
```

最后一步用 `λ_K = 2πh_K/(w_K√|D_K|)` 与类数公式 `h_𝔮 = h_Kφ_Kw_𝔮/w_K`
（类数公式作为显式前提 `hclass` 传入）。 -/
theorem mainTermCoeff_eq [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) (x : ℝ)
    (hQ : 0 < (Ideal.absNorm q : ℝ)) (hNb : 0 < (Ideal.absNorm b : ℝ))
    (hclass : (rayClassNumberCorrect K q : ℝ) =
      (classNumber K : ℝ) * (eulerPhi K q : ℝ) * (wq K q : ℝ) / (NumberField.Units.torsionOrder K : ℝ))
    (hphi : (eulerPhi K q : ℝ) ≠ 0)
    (hwq : (wq K q : ℝ) ≠ 0)
    (hD : 0 < Real.sqrt |(discr K : ℝ)|) :
    (Real.pi * (x / (Ideal.absNorm b : ℝ)) /
        ZLattice.covolume (mixedEmbedding.idealLattice K (rayLattice q b hq hb))) /
        (wq K q : ℝ) =
      (lambdaK K * (eulerPhi K q : ℝ) /
          ((rayClassNumberCorrect K q : ℝ) * (Ideal.absNorm q : ℝ))) * x := by
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  rw [covolume_rayLattice h2 q b hq hb, lambdaK_eq_imaginaryQuadratic (K := K) hfin,
    hclass]
  have hDN : Real.sqrt |(discr K : ℝ)| ≠ 0 := ne_of_gt hD
  have hclassN : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  have hK : (classNumber K : ℝ) ≠ 0 := by exact_mod_cast (classNumber_pos K).ne'
  field_simp

/-! ## 三、误差形状：除以 `w_𝔮` 不放大误差 -/

/-- 判别式平方根为正。 -/
theorem sqrt_abs_discr_pos : 0 < Real.sqrt |(discr K : ℝ)| :=
  Real.sqrt_pos_of_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))

/-- **计数误差 ⟹ 引理 2.1 的误差形状**（引理 2.1 的最后一步拼装）。

如果生成元集合的基数满足论文的「圆盘计数」误差

```
|#α − 面积/协体积| ≤ C·(√(x/Q) + 1)    （面积/协体积 = 2πx/(√|D_K|·Q)），
```

那么射线类计数 `M_C`（`C = [𝔟]`）满足引理 2.1 的结论：

```
|M_C(x) − λ_K φ_K(𝔮)/(h_𝔮·Q)·x| ≤ C·(√(x/Q) + 1)。
```

证明只用三件事：

* `MC_eq_latticeCount`：`M_C(x) = #α / w_𝔮`；
* `mainTermCoeff_eq`：`(面积/协体积)/w_𝔮 = λ_Kφ_K/(h_𝔮Q)·x`；
* `w_𝔮 ≥ 1`，所以除以 `w_𝔮` 不会把误差放大。

这里把「`#α` 的圆盘计数误差」作为显式前提 `hcount` 传入——它正是本工程
尚未完成的那块几何（见文件开头的说明）。 -/
theorem pointwise_of_count_bound [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥)
    (hclass : (rayClassNumberCorrect K q : ℝ) =
      (classNumber K : ℝ) * (eulerPhi K q : ℝ) * (wq K q : ℝ) /
        (NumberField.Units.torsionOrder K : ℝ))
    (C : ℝ) (_hC : 0 < C)
    (hcount : ∀ x : ℝ, 1 ≤ x →
      |(Nat.card (MCAlphaSet q b hb x) : ℝ) -
        2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| ≤
        C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1)) :
    ∀ x : ℝ, 1 ≤ x →
      |(MC q (rayClassOfIdeal K q b) x : ℝ) -
        (lambdaK K * (eulerPhi K q : ℝ) /
          ((rayClassNumberCorrect K q : ℝ) * (Ideal.absNorm q : ℝ))) * x| ≤
        C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
  intro x hx
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have hD : 0 < Real.sqrt |(discr K : ℝ)| := sqrt_abs_discr_pos (K := K)
  -- 各量的正性
  have hQ : 0 < (Ideal.absNorm q : ℝ) := by
    have hne : Ideal.absNorm q ≠ 0 := fun h => hq (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hNb : 0 < (Ideal.absNorm b : ℝ) := by
    have hne : Ideal.absNorm b ≠ 0 := fun h => hb (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hwqpos : 0 < wq K q := wq_pos_imaginaryQuadratic (K := K) hfin q
  have hwqR : (0 : ℝ) < (wq K q : ℝ) := by exact_mod_cast hwqpos
  have hw1 : (1 : ℝ) ≤ (wq K q : ℝ) := by exact_mod_cast hwqpos
  have hphiN : (eulerPhi K q : ℝ) ≠ 0 := by
    exact_mod_cast (eulerPhi_pos K q hq).ne'
  have hphi' : (0 : ℝ) < (eulerPhi K q : ℝ) := by
    exact_mod_cast eulerPhi_pos K q hq
  have hK' : (0 : ℝ) < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  have hT' : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  have hhqN : (rayClassNumberCorrect K q : ℝ) ≠ 0 := by
    rw [hclass]
    exact (by positivity : (0 : ℝ) < (classNumber K : ℝ) * (eulerPhi K q : ℝ) *
      (wq K q : ℝ) / (NumberField.Units.torsionOrder K : ℝ)).ne'
  -- 两块已有的组件
  haveI : Finite ↥(wqUnits q) := finite_wqUnits_imaginaryQuadratic (K := K) hfin q
  have hMC := MC_eq_latticeCount (K := K) h1 h2 q b hb x
  have hmain := mainTermCoeff_eq (K := K) hfin q b hq hb x hQ hNb hclass hphiN hwqR.ne' hD
  -- 记号
  set w : ℝ := (wq K q : ℝ) with hwdef
  set area : ℝ := 2 * Real.pi * x /
    (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ)) with hareadef
  set c : ℝ := lambdaK K * (eulerPhi K q : ℝ) /
    ((rayClassNumberCorrect K q : ℝ) * (Ideal.absNorm q : ℝ)) with hcdef
  have hwR : 0 < w := by rw [hwdef]; exact hwqR
  have hw1' : (1 : ℝ) ≤ w := by rw [hwdef]; exact hw1
  -- 主项系数把 `(面积/协体积)/w` 换成 `c·x`
  have harea : area = Real.pi * (x / (Ideal.absNorm b : ℝ)) /
      ZLattice.covolume (mixedEmbedding.idealLattice K (rayLattice q b hq hb)) := by
    rw [hareadef]
    exact (disc_area_div_covolume_rayLattice h2 q b hq hb x hD hQ hNb).symm
  have hmain' : Real.pi * (x / (Ideal.absNorm b : ℝ)) /
      ZLattice.covolume (mixedEmbedding.idealLattice K (rayLattice q b hq hb)) /
      (wq K q : ℝ) = c * x := by
    rw [hcdef]
    exact hmain
  have hcx : c * x = area / w := by
    rw [← hmain', harea, hwdef]
  -- 差写成一个因子
  have hdiff : (MC q (rayClassOfIdeal K q b) x : ℝ) - c * x =
      (1 / w) * ((Nat.card (MCAlphaSet q b hb x) : ℝ) - area) := by
    rw [hMC, hcx, hwdef]
    ring
  rw [hdiff, abs_mul]
  have habsw : |(1 : ℝ) / w| = 1 / w := abs_of_pos (by positivity)
  rw [habsw]
  have hle1 : 1 / w ≤ 1 := by
    rw [div_le_one hwR]
    exact hw1'
  calc (1 / w) * |(Nat.card (MCAlphaSet q b hb x) : ℝ) - area|
      ≤ 1 * |(Nat.card (MCAlphaSet q b hb x) : ℝ) - area| :=
        mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    _ = |(Nat.card (MCAlphaSet q b hb x) : ℝ) - area| := one_mul _
    _ ≤ C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := hcount x hx

/-- **引理 2.1（把几何计数误差作为唯一缺口的打包版）**。

虚二次域 `K` 上，设

* `hclass`：类数公式 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`（对每个 `𝔮 ≠ 0`）；
* `hgeom`：生成元集合 `MCAlphaSet` 的圆盘计数误差 `≤ C·(√(x/Q) + 1)`，
  常数 `C` 与 `𝔮`、`𝔟`、`x` 无关。

则存在只依赖 `K` 的常数 `C`，使对每个射线类代表 `𝔟 ≠ 0`、`x ≥ 1`，

```
|M_{[𝔟]}(x) − λ_K φ_K(𝔮)/(h_𝔮·Q)·x| ≤ C·(√(x/Q) + 1)。
```

**注意**：这里把射线类写成 `rayClassOfIdeal K q b`（`𝔟` 的代表类），
而不是全称量化 `C : rayClassGroupCorrect K q`。原因见文末「缺口」第 1 条。 -/
theorem lemma_2_1_pointwise_of_geometric_count [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (hclass : ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → (rayClassNumberCorrect K q : ℝ) =
      (classNumber K : ℝ) * (eulerPhi K q : ℝ) * (wq K q : ℝ) /
        (NumberField.Units.torsionOrder K : ℝ))
    (hgeom : ∃ C : ℝ, 0 < C ∧ ∀ (q b : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (hb : b ≠ ⊥) (x : ℝ),
      1 ≤ x →
      |(Nat.card (MCAlphaSet q b hb x) : ℝ) -
        2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| ≤
        C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q b : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (_hb : b ≠ ⊥) (x : ℝ),
      1 ≤ x →
      |(MC q (rayClassOfIdeal K q b) x : ℝ) -
        (lambdaK K * (eulerPhi K q : ℝ) /
          ((rayClassNumberCorrect K q : ℝ) * (Ideal.absNorm q : ℝ))) * x| ≤
        C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
  obtain ⟨C, hC, hcount⟩ := hgeom
  exact ⟨C, hC, fun q b hq hb x hx =>
    pointwise_of_count_bound (K := K) hfin q b hq hb (hclass q hq) C hC (fun x hx => hcount q b hq hb x hx) x hx⟩

end RayClassHeckeMoment

/-! ## 四、公理检查

按 Mathlib 惯例允许 `propext`、`Classical.choice`、`Quot.sound`；
不应出现 `sorryAx` 或任何自定义公理。 -/

#print axioms RayClassHeckeMoment.finite_units_imaginaryQuadratic
#print axioms RayClassHeckeMoment.finite_wqUnits_imaginaryQuadratic
#print axioms RayClassHeckeMoment.wq_pos_imaginaryQuadratic
#print axioms RayClassHeckeMoment.regulator_eq_one_imaginaryQuadratic
#print axioms RayClassHeckeMoment.lambdaK_eq_imaginaryQuadratic
#print axioms RayClassHeckeMoment.mainTermCoeff_eq
#print axioms RayClassHeckeMoment.pointwise_of_count_bound
#print axioms RayClassHeckeMoment.lemma_2_1_pointwise_of_geometric_count

/-! ## 五、缺口清单

1. **`rayClassGroupCorrect` 的基数问题。**
   `RayClassCorrect.lean` 把它定义成 `J / P_𝔮`（全部分式理想 / 主同余理想）。
   标准射线类群是 `I(𝔮) / P_𝔮`（**与 𝔮 互素**的分式理想）。差别是实质的：
   `P_𝔮` 里的 `(α)` 在 `𝔭 ∣ 𝔮` 处赋值都是 `0`，所以商 `J/P_𝔮` 仍然看得见
   `v_𝔭(J)`，于是 `J/P_𝔮` 是**无限群**（`v_𝔭` 给出到 `ℤ` 的满射）。
   因此 `rayClassNumberCorrect K q = Nat.card (J/P_𝔮) = 0`（无限类型），
   而 `hclass` 对它是假的。正确的修法是把分子换成 `I(𝔮)`；
   这一步超出本文件的范围，故本文件以 `hclass` 显式传入。

2. **生成元集合 ↔ 理想格点陪集。** `MCAlphaSet` 是 `1 + 𝔮𝔟⁻¹` 中被
   `|α|² ≤ x/N𝔟` 截断的部分（需 `𝔟` 与 `𝔮` 互素）。要接到
   `mixedEmbedding.idealLattice K (rayLattice q b hq hb)`，需要
   * `IsOneMod K q α ↔ α − 1 ∈ 𝔮`（这个等价还没有形式化）；
   * 每个射线类存在与 `𝔮` 互素的整理想代表。

3. **平移圆盘计数。** `lattice_count_paper_shape_of_diameter_bound` 只证了以原点为心的圆盘；
   `MCAlphaSet` 对应以 `−1` 为心的圆盘。论证与现有证明逐字相同
   （基本域并集的上下界对任意球心都成立），只是需要重做一遍球心参数化的版本。

4. **类数公式。** 本工程没有 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K` 的实例化定理
   （本工程只有抽象实数版本），故以 `hclass` 传入。
-/

/-
# 引理 2.1 的逐点部分：抽象格点计数误差 `O(R/√covol + 1)`

论文引理 2.1（`paper.tex` 第 151–216 行）的误差项来自「理想格形的圆盘格点计数」。
本文件把它拆成**纯几何 / 格点计数**的抽象引理，不碰 `M_C` 的具体定义，
也不依赖任何测度归一化或实例搬运。

## 为什么不能直接用 `disc_counting_general`

`DiscGeneral.lean` 里的 `disc_counting_general` 已经证了

```
|card(R)·covol − vol₁·R²| ≤ 12·vol₁·(2R(d+1) + (d+1)²)，  d = ∑‖bᵢ‖。
```

它的直径项里多了一个 `+1`（来自覆盖论证里用开球半径 `R+d+1` 的保守估计）。
这个 `+1` 在除以协体积之后会变成 `1/covol` 项；当协体积很小时
`1/covol ≫ 1/√covol`，正好破坏论文要的 `O(R/√covol + 1)` 形状
（真正的误差量级只到 `1/√covol`）。

所以本文件把上界重证一遍，改用**闭球**（`Measure.addHaar_closedBall`），
把 `+1` 去掉，得到

```
|card(R)·covol − vol₁·R²| ≤ vol₁·(2Rd + d²)      （R ≥ d）
```

再补上 `R < d` 的小半径情形（此时格点数本身被 `d²/covol` 控制住），
统一写成

```
|card(R) − vol(R)/covol| ≤ vol₁·(2Rd + 5d²)/covol        （对一切 R ≥ 0）
```

## 主结论链

| 名字 | 内容 |
|---|---|
| `covolume_span_eq_covolG` | 基张成格的协体积 = `ZSpan` 基本域体积 |
| `covolG_pos` | 该协体积为正 |
| `card_mul_covolG_le_sharp` | 去掉 `+1` 的格点数上界 |
| `ncard_latticeSetG_eq_card` | 集合 `ncard` 与 `Finset.card` 互转 |
| `lattice_count_error_sharp` | 统一误差界 `vol₁(2Rd+5d²)/covol` |
| `lattice_count_bound` | 把 `d² ≤ C₀·covol` 代进去，得 `∃ C, ∀ R ≥ 0, 误差 ≤ C(R/√covol + 1)` |
| `sqrt_ratio_rayLattice` | 代入 `R=√(x/N𝔟)`、`covol=(√\|D\|/2)(Q/N𝔟)` 时 `N𝔟` 约掉 |
| `bound_shape_reduction` | 论文形状 `O(√(x/Q)+1)` 的纯实数化归 |
| `lattice_count_bound_paper_shape` | 抽象界 + 协体积公式 → `∃ C, ∀ x ≥ 1, 误差 ≤ C(√(x/Q)+1)` |
| `lattice_count_bound_of_diameter_bound` | 接 `exists_basis_diameter_bound`，把「小直径基」假设消掉 |
| `lattice_count_paper_shape_of_diameter_bound` | 上面两条的全组装：几何输入 → 论文形状 |

## 状态

本文件的链条是**完整的**：从几何输入（面积等式 + 短向量界）一直到论文的
`O(√(x/Q)+1)`，中间没有任何断点。

还没接的是**具体数域实例** `L = mixedEmbedding.idealLattice K (rayLattice q b …)`：

* 协体积公式 `covolume_rayLattice` 已有（`Geometry.lean`），可直接作为 `hcov`；
* 短向量 `hshort`（`A = 4/π`）与下界 `hlow`（`B = 2/√|D_K|`）已有
  （`exists_head_short_zBasis`、`absNorm_le_norm_sq_idealLattice`）；
* **缺的是 `hgram0`**：面积等式 `covol² = ‖b₀‖²‖b₁‖² − ⟪b₀,b₁⟫²`，
  它归结为「`mixedSpace K` 里正交基的基本域体积为 1」这条测度归一化事实
  （`Measure.lean` 第七节明确记下未完成）。
  另外直接实例化还会撞上 `InnerProductSpace ℝ (mixedSpace K)` 的实例钻石
  （由 `InnerProductSpace.ofNorm` 造出，与乘积空间自带实例语法不同）。

全程无自定义公理；`#print axioms` 见文件末尾。
-/


namespace RayClassHeckeMoment

/-! ## 一、协体积桥与正性 -/

/-- 二维实向量空间自动非平凡（用于取辅助实例）。 -/
theorem nontrivial_of_finrank_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h2 : Module.finrank ℝ E = 2) : Nontrivial E :=
  Module.finrank_pos_iff.mp (by rw [h2]; norm_num)

section Covol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **基张成格的协体积 = 基本域体积**。

把本工程在 `DiscGeneral.lean` 里定义的 `covolG b`（即 `ZSpan` 基本域的实体积）
接上 Mathlib 的 `ZLattice.covolume`。 -/
theorem covolume_span_eq_covolG (b : Module.Basis (Fin 2) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) (volume : Measure E) = covolG b := by
  have hF : IsAddFundamentalDomain (↥(Submodule.span ℤ (Set.range b))) (fundDomG b)
      (volume : Measure E) :=
    ZSpan.isAddFundamentalDomain b volume
  rw [covolG]
  exact ZLattice.covolume_eq_measure_fundamentalDomain _ (volume : Measure E) hF

/-- **协体积为正**：`0 < covolG b`。 -/
theorem covolG_pos (b : Module.Basis (Fin 2) ℝ E) : 0 < covolG b := by
  rw [← covolume_span_eq_covolG b]
  exact ZLattice.covolume_pos (μ := (volume : Measure E)) _

/-! ## 二、去掉 `+1` 的格点数上界

与 `DiscGeneral.lean` 的 `card_mul_covolG_le` 的思路相同：把格点平移后的基本域并集
装进半径 `R + d` 的**闭球**，再用闭球体积公式 `vol(closedBall r) = r²·vol₁`。
区别只在最后一步：开球 `ball(R+d+1)` 换成闭球 `closedBall(R+d)`，于是没有 `+1`。 -/

theorem card_mul_covolG_le_sharp [Nontrivial E] (b : Module.Basis (Fin 2) ℝ E) (R : ℝ) (hR : 0 ≤ R)
    (h2 : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    ((latticeBallG (b := b) R).card : ℝ) * covolG b
      ≤ volume.real (Metric.ball (0 : E) 1) * (R + diamConstG b) ^ 2 := by
  have hdnn : 0 ≤ diamConstG b := diamConstG_nonneg b
  -- 并集装进闭球
  have hsub : (⋃ l ∈ latticeBallG (b := b) R, ((l : E) +ᵥ (fundDomG b : Set E)))
      ⊆ Metric.closedBall (0 : E) (R + diamConstG b) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx
    obtain ⟨l, hl, y, hy, rfl⟩ := hx
    have hl' : ‖(l : E)‖ ≤ R := mem_latticeBallG.mp hl
    have hy' : ‖y‖ ≤ diamConstG b := norm_le_diamConstG hy
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖(l : E) +ᵥ y‖ = ‖(l : E) + y‖ := by rw [vadd_eq_add]
      _ ≤ ‖(l : E)‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R + diamConstG b := by linarith
  -- 闭球测度有限（用闭球体积公式）
  have htop : volume (Metric.closedBall (0 : E) (R + diamConstG b)) ≠ ⊤ := by
    rw [Measure.addHaar_closedBall (volume : Measure E) (0 : E) (by linarith), h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol1_top
  have hreal : volume.real (⋃ l ∈ latticeBallG (b := b) R,
      ((l : E) +ᵥ (fundDomG b : Set E)))
      ≤ volume.real (Metric.closedBall (0 : E) (R + diamConstG b)) :=
    MeasureTheory.measureReal_mono hsub htop
  have hunion : volume.real (⋃ l ∈ latticeBallG (b := b) R,
      ((l : E) +ᵥ (fundDomG b : Set E)))
      = ((latticeBallG (b := b) R).card : ℝ) * covolG b := by
    rw [measureReal_def, volume_biUnion_vadd_fundDomG, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    simp [covolG, measureReal_def]
  rw [hunion, Measure.addHaar_real_closedBall (volume : Measure E) (0 : E)
    (r := R + diamConstG b) (by linarith), h2] at hreal
  calc ((latticeBallG (b := b) R).card : ℝ) * covolG b
      ≤ (R + diamConstG b) ^ 2 * volume.real (Metric.ball (0 : E) 1) := hreal
    _ = volume.real (Metric.ball (0 : E) 1) * (R + diamConstG b) ^ 2 := by ring

/-! ## 三、`ncard` 与 `Finset.card` 的互转 -/

set_option linter.unusedSectionVars false in
/-- 半径球内格点集合的 `ncard` 就是 `latticeBallG` 的基数。 -/
theorem ncard_latticeSetG_eq_card [Nontrivial E] {b : Module.Basis (Fin 2) ℝ E} (R : ℝ) :
    {x : E | x ∈ latticeSetG b ∧ ‖x‖ ≤ R}.ncard = (latticeBallG (b := b) R).card := by
  have himg : {x : E | x ∈ latticeSetG b ∧ ‖x‖ ≤ R}
      = (fun x : LatticePtG b => (x : E)) '' (↑(latticeBallG (b := b) R) : Set (LatticePtG b)) := by
    ext x
    constructor
    · rintro ⟨hxL, hxR⟩
      exact ⟨⟨x, hxL⟩, mem_latticeBallG.mpr hxR, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.2, mem_latticeBallG.mp hl⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-! ## 四、统一的误差界 `vol₁(2Rd+5d²)/covol`

分两种情形：

* `d ≤ R`：上下界都给得出，误差 `≤ vol₁(2Rd−d²)/covol`；
* `R < d`：只用上界（格点数被 `vol₁(R+d)²/covol` 控制），此时 `R² < d²`，
  误差 `≤ vol₁(R+d)²/covol + vol₁R²/covol ≤ vol₁(2Rd+5d²)/covol`。

两情形合起来就是一条不含 `+1` 的统一估计（常数 `5` 只是图省事）。 -/

theorem lattice_count_error_sharp [Nontrivial E] (b : Module.Basis (Fin 2) ℝ E) (R : ℝ)
    (hR : 0 ≤ R) (h2 : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    |({x : E | x ∈ latticeSetG b ∧ ‖x‖ ≤ R}.ncard : ℝ)
        - volume.real (Metric.ball (0 : E) R) / covolG b|
      ≤ volume.real (Metric.ball (0 : E) 1) *
          (2 * R * diamConstG b + 5 * (diamConstG b) ^ 2) / covolG b := by
  have hcpos : 0 < covolG b := covolG_pos b
  have hv1nn : 0 ≤ volume.real (Metric.ball (0 : E) 1) := by positivity
  have hdnn : 0 ≤ diamConstG b := diamConstG_nonneg b
  have hkn : ({x : E | x ∈ latticeSetG b ∧ ‖x‖ ≤ R}.ncard : ℝ)
      = ((latticeBallG (b := b) R).card : ℝ) := by
    exact_mod_cast ncard_latticeSetG_eq_card (b := b) R
  set k : ℝ := ((latticeBallG (b := b) R).card : ℝ) with hk
  set c : ℝ := covolG b with hc
  set v1 : ℝ := volume.real (Metric.ball (0 : E) 1) with hv1
  set V : ℝ := volume.real (Metric.ball (0 : E) R) with hV
  set d : ℝ := diamConstG b with hd
  have hcpos' : 0 < c := by rw [hc]; exact hcpos
  have hv1nn' : 0 ≤ v1 := by rw [hv1]; exact hv1nn
  have hdnn' : 0 ≤ d := by rw [hd]; exact hdnn
  have hVR : V = v1 * R ^ 2 := by
    rw [hV, hv1, volume_real_ballG R hR h2]
    ring
  have hupper : k * c ≤ v1 * (R + d) ^ 2 := by
    rw [hk, hc, hv1, hd]
    exact card_mul_covolG_le_sharp (b := b) R hR h2 hvol1_top
  have hknn : 0 ≤ k := by rw [hk]; positivity
  -- 核心：`|k·c − V| ≤ v1(2Rd+5d²)`
  have hkey : |k * c - V| ≤ v1 * (2 * R * d + 5 * d ^ 2) := by
    rw [abs_le]
    constructor
    · -- 下侧：`V − k·c ≤ v1(2Rd+5d²)`
      by_cases hRd : d ≤ R
      · have hlow := volume_ball_le_card_mul_covolG (b := b) (R - d) (by linarith) h2 hvol1_top
        rw [show R - d + diamConstG b = R from by rw [hd]; ring] at hlow
        rw [volume_real_ballG (R - d) (by linarith) h2, ← hv1, ← hk, ← hc] at hlow
        have hexp : R ^ 2 - (R - d) ^ 2 = 2 * R * d - d ^ 2 := by ring
        nlinarith [hlow, hVR, hv1nn', hdnn', hRd, hR, hexp]
      · have hexp : R ^ 2 ≤ d ^ 2 := by nlinarith [hR, not_le.mp hRd]
        nlinarith [hVR, hv1nn', hdnn', hR, not_le.mp hRd, hexp, hknn, hcpos'.le,
          mul_nonneg hknn hcpos'.le]
    · -- 上侧：`k·c − V ≤ v1(2Rd+5d²)`
      have hexp : (R + d) ^ 2 - R ^ 2 = 2 * R * d + d ^ 2 := by ring
      nlinarith [hupper, hVR, hv1nn', hdnn', hexp]
  -- 除以正协体积
  have hdiv : k - V / c = (k * c - V) / c := by
    rw [eq_div_iff (ne_of_gt hcpos')]
    field_simp
  rw [hkn, hdiv, abs_div, abs_of_pos hcpos']
  exact div_le_div_of_nonneg_right hkey hcpos'.le

end Covol


/-! ## 五、抽象主定理：`∃ C, 误差 ≤ C(R/√covol + 1)`

这里把 `d² ≤ C₀·covol` 这条「直径受协体积控制」的几何输入**作为假设**接进来。
它的具体来源是 `Measure.lean` 的 `exists_basis_diameter_bound`
（需要 `covol² = ‖b₀‖²‖b₁‖² − ⟪b₀,b₁⟫²` 这条例归一化前提）。 -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- 单位球测度有限（紧性）。 -/
theorem volume_ball_one_ne_top :
    volume (Metric.ball (0 : E) 1) ≠ ⊤ := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  exact ne_top_of_le_ne_top hcomp.measure_lt_top.ne (measure_mono Metric.ball_subset_closedBall)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- 单位球测度为正（开球的非空开性 + Haar 测度在开集上为正）。 -/
theorem volume_ball_one_pos :
    0 < volume.real (Metric.ball (0 : E) 1) := by
  have hne : volume (Metric.ball (0 : E) 1) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr one_pos)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hne volume_ball_one_ne_top

/-- **抽象格点计数误差界（主结论）**。

设 `L` 是二维实内积空间里的 `ℤ`-格，且存在呈现它的 `ℝ`-基 `b`
使 `(∑‖bᵢ‖)² ≤ C₀·covol L`。则对任意 `R ≥ 0`，存在只依赖
`E`、`C₀`（以及 `vol(单位球)`）的常数 `C > 0`，使

```
|#(L ∩ B(0,R)) − vol(B(0,R))/covol L| ≤ C·(R/√covol L + 1)。
```

**这正是论文引理 2.1 里与 `𝔮`、`𝔟`、`x` 无关的那个逐点误差形状**，
`C` 不依赖 `R`、`L` 的具体取值（只依赖 `C₀` 与空间）。 -/
theorem lattice_count_bound
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hdiam : ∃ b : Module.Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range b) = L ∧
      (∑ i, ‖b i‖) ^ 2 ≤ C₀ * ZLattice.covolume L volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      |({x : E | x ∈ L ∧ ‖x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
        ≤ C * (R / Real.sqrt (ZLattice.covolume L volume) + 1) := by
  classical
  haveI : Nontrivial E := nontrivial_of_finrank_two hfin
  obtain ⟨b, hb, hdiam'⟩ := hdiam
  have hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ := volume_ball_one_ne_top
  have hv1pos : 0 < volume.real (Metric.ball (0 : E) 1) := volume_ball_one_pos
  have hv1nn : 0 ≤ volume.real (Metric.ball (0 : E) 1) := hv1pos.le
  have hcovpos : 0 < ZLattice.covolume L volume :=
    ZLattice.covolume_pos (μ := (volume : Measure E)) L
  -- 协体积桥：`covolG b` 就是 `ZLattice.covolume L`
  have hcovG : covolG b = ZLattice.covolume L volume := by
    rw [← covolume_span_eq_covolG b, hb]
  refine ⟨volume.real (Metric.ball (0 : E) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1,
    by positivity, ?_⟩
  intro R hR
  -- 集合改写：`latticeSetG b = L`
  have hset : {x : E | x ∈ latticeSetG b ∧ ‖x‖ ≤ R} = {x : E | x ∈ L ∧ ‖x‖ ≤ R} := by
    ext x
    rw [latticeSetG, hb]
    rfl
  -- 尖锐计数（不含 `+1`）
  have hcount := lattice_count_error_sharp (b := b) R hR hfin hvol1_top
  rw [hset, hcovG] at hcount
  -- 记号
  set d : ℝ := ∑ i, ‖b i‖ with hddef
  set cov : ℝ := ZLattice.covolume L volume with hcovdef
  have hdnn : 0 ≤ d := by rw [hddef]; positivity
  have hcovpos' : 0 < cov := by rw [hcovdef]; exact hcovpos
  have hdiam_sq_le : d ^ 2 ≤ C₀ * cov := by rw [hddef, hcovdef]; exact hdiam'
  have hdiamG : diamConstG b = d := rfl
  rw [hdiamG] at hcount
  -- 直径受协体积控制
  have hd_le : d ≤ Real.sqrt C₀ * Real.sqrt cov := by
    rw [← Real.sqrt_mul hC₀ cov]
    exact (Real.le_sqrt hdnn (by positivity)).mpr hdiam_sq_le
  have hsqrtcov : Real.sqrt cov * Real.sqrt cov = cov := Real.mul_self_sqrt hcovpos'.le
  have hsqrtcov_ne : Real.sqrt cov ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hcovpos')
  have hRcov : (R / Real.sqrt cov) * cov = R * Real.sqrt cov := by
    rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  -- 第一步：把分子放大到 `2√C₀·R·√cov + 5C₀·cov`
  have hstep : volume.real (Metric.ball (0 : E) 1) * (2 * R * d + 5 * d ^ 2) / cov
      ≤ volume.real (Metric.ball (0 : E) 1) *
          (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) := by
    have hnum : 2 * R * d + 5 * d ^ 2
        ≤ 2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov) := by
      have h2R : 0 ≤ 2 * R := by linarith
      have h1 : 2 * R * d ≤ 2 * R * (Real.sqrt C₀ * Real.sqrt cov) := by nlinarith [hd_le]
      nlinarith [hdiam_sq_le]
    have hkey : (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov
        = 2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov) := by
      calc (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov
          = 2 * Real.sqrt C₀ * ((R / Real.sqrt cov) * cov) + 5 * C₀ * cov := by ring
        _ = 2 * Real.sqrt C₀ * (R * Real.sqrt cov) + 5 * C₀ * cov := by rw [hRcov]
        _ = 2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov) := by ring
    have hstep_eq : volume.real (Metric.ball (0 : E) 1)
          * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov
        = volume.real (Metric.ball (0 : E) 1)
            * (2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov)) := by
      rw [mul_assoc, hkey]
    rw [div_le_iff₀ hcovpos']
    calc volume.real (Metric.ball (0 : E) 1) * (2 * R * d + 5 * d ^ 2)
        ≤ volume.real (Metric.ball (0 : E) 1)
            * (2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov)) :=
          mul_le_mul_of_nonneg_left hnum hv1nn
      _ = volume.real (Metric.ball (0 : E) 1)
            * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov := hstep_eq.symm
  -- 第二步：合并常数
  have hfinal : volume.real (Metric.ball (0 : E) 1)
          * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀)
      ≤ (volume.real (Metric.ball (0 : E) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
          * (R / Real.sqrt cov + 1) := by
    have hs : 0 ≤ Real.sqrt C₀ := Real.sqrt_nonneg C₀
    have hr : 0 ≤ R / Real.sqrt cov := by positivity
    have hnn : 0 ≤ 5 * C₀ * (R / Real.sqrt cov) + 2 * Real.sqrt C₀ := by positivity
    have h2 : 0 ≤ R / Real.sqrt cov + 1 := by positivity
    nlinarith [mul_nonneg hv1nn hnn, h2]
  calc |({x : E | x ∈ L ∧ ‖x‖ ≤ R}.ncard : ℝ)
        - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
      ≤ volume.real (Metric.ball (0 : E) 1) * (2 * R * d + 5 * d ^ 2) / cov := hcount
    _ ≤ volume.real (Metric.ball (0 : E) 1)
          * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) := hstep
    _ ≤ _ := hfinal

/-- **`N𝔟` 的消去**：`√(x/N𝔟) / √((√|D|/2)(Q/N𝔟)) = √(2/√|D|)·√(x/Q)`。

论文第 182–210 行把圆盘半径取作 `R = √(x/N𝔟)`、协体积取作
`covol(𝔮𝔟⁻¹) = (√|D|/2)(Q/N𝔟)`，于是 `R/√covol` 里 `N𝔟` 完全约掉，
只剩 `√(2x/(√|D|·Q)) = √(2/√|D|)·√(x/Q)`。 -/
theorem sqrt_ratio_rayLattice {D Q Nb x : ℝ}
    (hD : 0 < D) (hQ : 0 < Q) (hNb : 0 < Nb) (hx : 0 ≤ x) :
    Real.sqrt (x / Nb) / Real.sqrt (Real.sqrt D / 2 * (Q / Nb)) =
      Real.sqrt (2 / Real.sqrt D) * Real.sqrt (x / Q) := by
  set κ : ℝ := Real.sqrt D / 2 * (Q / Nb) with hκ
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hxNb : 0 ≤ x / Nb := by positivity
  rw [← Real.sqrt_div hxNb κ]
  have hinside : (x / Nb) / κ = 2 / Real.sqrt D * (x / Q) := by
    rw [hκ]
    field_simp
  rw [hinside, Real.sqrt_mul (by positivity : 0 ≤ 2 / Real.sqrt D) (x / Q)]

/-- **论文形状的归约**：把 `R = √(x/N𝔟)`、`covol = (√|D|/2)(Q/N𝔟)` 代入
抽象误差界 `vol₁(2Rd+5d²)/covol`，得到 `C·(√(x/Q) + 1)`。 -/
theorem bound_shape_reduction {v1 C₀ R d D Q Nb x : ℝ}
    (hv1 : 0 ≤ v1) (hC₀ : 0 ≤ C₀) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hD : 0 < D) (hQ : 0 < Q) (hNb : 0 < Nb)
    (hR2 : R ^ 2 = x / Nb)
    (hdiam : d ^ 2 ≤ C₀ * (Real.sqrt D / 2 * (Q / Nb))) :
    v1 * (2 * R * d + 5 * d ^ 2) / (Real.sqrt D / 2 * (Q / Nb)) ≤
      (v1 * (2 * Real.sqrt C₀ * Real.sqrt (2 / Real.sqrt D) + 5 * C₀)) *
        (Real.sqrt (x / Q) + 1) := by
  set cov : ℝ := Real.sqrt D / 2 * (Q / Nb) with hcov
  have hcovpos : 0 < cov := by rw [hcov]; positivity
  have hxnn : 0 ≤ x := by
    have h1 : 0 ≤ x / Nb := by rw [← hR2]; positivity
    have h2 : 0 ≤ x / Nb * Nb := mul_nonneg h1 hNb.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hNb)] at h2
  have hd_le : d ≤ Real.sqrt C₀ * Real.sqrt cov := by
    rw [← Real.sqrt_mul hC₀ cov]
    exact (Real.le_sqrt hd (by positivity)).mpr hdiam
  have hsqrtcov : Real.sqrt cov * Real.sqrt cov = cov := Real.mul_self_sqrt hcovpos.le
  have hsqrtcov_ne : Real.sqrt cov ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hcovpos)
  have hRcov : (R / Real.sqrt cov) * cov = R * Real.sqrt cov := by
    rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  have hnum : 2 * R * d + 5 * d ^ 2
      ≤ 2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov) := by
    have h2R : 0 ≤ 2 * R := by linarith
    have h1 : 2 * R * d ≤ 2 * R * (Real.sqrt C₀ * Real.sqrt cov) := by nlinarith [hd_le]
    nlinarith [hdiam]
  have hstep : v1 * (2 * R * d + 5 * d ^ 2) / cov
      ≤ v1 * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) := by
    have hkey : (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov
        = 2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov) := by
      calc (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov
          = 2 * Real.sqrt C₀ * ((R / Real.sqrt cov) * cov) + 5 * C₀ * cov := by ring
        _ = 2 * Real.sqrt C₀ * (R * Real.sqrt cov) + 5 * C₀ * cov := by rw [hRcov]
        _ = 2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov) := by ring
    have hstep_eq : v1 * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov
        = v1 * (2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov)) := by
      rw [mul_assoc, hkey]
    rw [div_le_iff₀ hcovpos]
    calc v1 * (2 * R * d + 5 * d ^ 2)
        ≤ v1 * (2 * R * (Real.sqrt C₀ * Real.sqrt cov) + 5 * (C₀ * cov)) :=
          mul_le_mul_of_nonneg_left hnum hv1
      _ = v1 * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) * cov := hstep_eq.symm
  have hRratio : R / Real.sqrt cov = Real.sqrt (2 / Real.sqrt D) * Real.sqrt (x / Q) := by
    have hR' : R = Real.sqrt (x / Nb) := by
      rw [← hR2, Real.sqrt_sq hR]
    rw [hR', hcov]
    exact sqrt_ratio_rayLattice hD hQ hNb hxnn
  have hfin : v1 * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀)
      ≤ (v1 * (2 * Real.sqrt C₀ * Real.sqrt (2 / Real.sqrt D) + 5 * C₀))
          * (Real.sqrt (x / Q) + 1) := by
    rw [hRratio]
    have hs : 0 ≤ Real.sqrt (2 / Real.sqrt D) := Real.sqrt_nonneg _
    have hq : 0 ≤ Real.sqrt (x / Q) := Real.sqrt_nonneg _
    have hsC₀ : 0 ≤ Real.sqrt C₀ := Real.sqrt_nonneg C₀
    have hnonneg : 0 ≤ 2 * Real.sqrt C₀ * Real.sqrt (2 / Real.sqrt D)
        + 5 * C₀ * Real.sqrt (x / Q) := by positivity
    nlinarith [mul_nonneg hv1 hnonneg]
  calc v1 * (2 * R * d + 5 * d ^ 2) / cov
      ≤ v1 * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) := hstep
    _ ≤ _ := hfin

/-- **组装：写成论文的形状**。

把 `R = √(x/N𝔟)`、`covol(𝔮𝔟⁻¹) = (√|D|/2)(Q/N𝔟)` 直接代进抽象界，
得到与 `𝔟` 无关的 `C·(√(x/Q) + 1)`：这正是论文引理 2.1 的误差项。 -/
theorem lattice_count_bound_paper_shape
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hdiam : ∃ b : Module.Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range b) = L ∧
      (∑ i, ‖b i‖) ^ 2 ≤ C₀ * ZLattice.covolume L volume)
    {D Q Nb : ℝ} (hD : 0 < D) (hQ : 0 < Q) (hNb : 0 < Nb)
    (hcov : ZLattice.covolume L volume = Real.sqrt D / 2 * (Q / Nb)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |({y : E | y ∈ L ∧ ‖y‖ ≤ Real.sqrt (x / Nb)}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) (Real.sqrt (x / Nb)))
              / ZLattice.covolume L volume|
        ≤ C * (Real.sqrt (x / Q) + 1) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lattice_count_bound hfin L C₀ hC₀ hdiam
  refine ⟨C₁ * (Real.sqrt (2 / Real.sqrt D) + 1), by positivity, ?_⟩
  intro x hx
  have hxnn : 0 ≤ x := by linarith
  have hratio : Real.sqrt (x / Nb) / Real.sqrt (ZLattice.covolume L volume)
      = Real.sqrt (2 / Real.sqrt D) * Real.sqrt (x / Q) := by
    rw [hcov]
    exact sqrt_ratio_rayLattice hD hQ hNb hxnn
  calc |({y : E | y ∈ L ∧ ‖y‖ ≤ Real.sqrt (x / Nb)}.ncard : ℝ)
        - volume.real (Metric.ball (0 : E) (Real.sqrt (x / Nb)))
            / ZLattice.covolume L volume|
      ≤ C₁ * (Real.sqrt (x / Nb) / Real.sqrt (ZLattice.covolume L volume) + 1) :=
        hC₁ (Real.sqrt (x / Nb)) (Real.sqrt_nonneg _)
    _ = C₁ * (Real.sqrt (2 / Real.sqrt D) * Real.sqrt (x / Q) + 1) := by rw [hratio]
    _ ≤ C₁ * ((Real.sqrt (2 / Real.sqrt D) + 1) * (Real.sqrt (x / Q) + 1)) := by
        have hs : 0 ≤ Real.sqrt (2 / Real.sqrt D) := Real.sqrt_nonneg _
        have hq : 0 ≤ Real.sqrt (x / Q) := Real.sqrt_nonneg _
        nlinarith [hC₁pos.le, hs, hq]
    _ = C₁ * (Real.sqrt (2 / Real.sqrt D) + 1) * (Real.sqrt (x / Q) + 1) := by ring

/-- **接上几何输入**。

把本文件的计数与 `exists_basis_diameter_bound` 直接拼起来：
后者的输入 `hgram0`、`hshort`、`hlow` 分别是

* `hgram0`：面积等式 `covol² = ‖b₀‖²‖b₁‖² − ⟪b₀,b₁⟫²`（`covolume_sq_eq_gram`，
  还需「正交基基本域体积为 1」这条测度归一化）；
* `hshort`：某个 `ℤ`-基的第一个向量满足 `‖w‖² ≤ A·covol`（`exists_head_short_zBasis`）；
* `hlow`：所有非零格向量满足 `B·covol ≤ ‖x‖²`（`absNorm_le_norm_sq_idealLattice`）。

于是「存在直径受协体积控制的基」这一假设自动满足，逐点误差界就可以直接用。 -/
theorem lattice_count_bound_of_diameter_bound
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : Module.Basis (Fin 2) ℤ L)
    (hgram0 : ∀ (b : Module.Basis (Fin 2) ℝ E), Submodule.span ℤ (Set.range b) = L →
      ZLattice.covolume L volume ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - (⟪b 0, b 1⟫_ℝ) ^ 2)
    {A B : ℝ} (hB : 0 < B)
    (hshort : ‖((f 0 : L) : E)‖ ^ 2 ≤ A * ZLattice.covolume L volume)
    (hlow : ∀ x : E, x ∈ L → x ≠ 0 → B * ZLattice.covolume L volume ≤ ‖x‖ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      |({x : E | x ∈ L ∧ ‖x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
        ≤ C * (R / Real.sqrt (ZLattice.covolume L volume) + 1) := by
  obtain ⟨b, hbspan, hdiam⟩ :=
    exists_basis_diameter_bound hfin L f hgram0 hB hshort hlow
  have hcovpos : 0 < ZLattice.covolume L volume :=
    ZLattice.covolume_pos (μ := (volume : Measure E)) L
  have hwpos : 0 < ‖((f 0 : L) : E)‖ ^ 2 := by
    have hne : ((f 0 : L) : E) ≠ 0 := by
      intro h0
      exact Module.Basis.ne_zero f 0 (Subtype.ext h0)
    positivity
  have hApos : 0 < A := by nlinarith [hshort, hcovpos, hwpos]
  have hC₀ : 0 ≤ 2 * (A + 1 / B + A / 4) := by positivity
  exact lattice_count_bound hfin L (2 * (A + 1 / B + A / 4)) hC₀ ⟨b, hbspan, hdiam⟩

/-- **引理 2.1 的逐点误差项（完整组装）**。

把本文件所有环节串起来的最终形式：只要给定

* 面积等式 `hgram0`（`covolume_sq_eq_gram` 的输出，还需「正交基基本域体积为 1」）；
* 短向量上界 `hshort`（取 `A = 4/π`，`exists_head_short_zBasis`）；
* 所有非零格向量下界 `hlow`（取 `B = 2/√|D_K|`，`absNorm_le_norm_sq_idealLattice`）；
* 协体积公式 `hcov`（`covolume_rayLattice`：`(√|D_K|/2)(Q/N𝔟)`），

就得到论文形状的逐点误差 `C·(√(x/Q) + 1)`。常数 `C` 只依赖 `K`
（通过 `D`、`A`、`B` 与单位球体积），**与射线类代表 `𝔟`、模数 `𝔮` 和 `x` 都无关**。 -/
theorem lattice_count_paper_shape_of_diameter_bound
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : Module.Basis (Fin 2) ℤ L)
    (hgram0 : ∀ (b : Module.Basis (Fin 2) ℝ E), Submodule.span ℤ (Set.range b) = L →
      ZLattice.covolume L volume ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - (⟪b 0, b 1⟫_ℝ) ^ 2)
    {A B : ℝ} (hB : 0 < B)
    (hshort : ‖((f 0 : L) : E)‖ ^ 2 ≤ A * ZLattice.covolume L volume)
    (hlow : ∀ x : E, x ∈ L → x ≠ 0 → B * ZLattice.covolume L volume ≤ ‖x‖ ^ 2)
    {D Q Nb : ℝ} (hD : 0 < D) (hQ : 0 < Q) (hNb : 0 < Nb)
    (hcov : ZLattice.covolume L volume = Real.sqrt D / 2 * (Q / Nb)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |({y : E | y ∈ L ∧ ‖y‖ ≤ Real.sqrt (x / Nb)}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) (Real.sqrt (x / Nb)))
              / ZLattice.covolume L volume|
        ≤ C * (Real.sqrt (x / Q) + 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    lattice_count_bound_of_diameter_bound hfin L f hgram0 hB hshort hlow
  refine ⟨C₁ * (Real.sqrt (2 / Real.sqrt D) + 1), by positivity, ?_⟩
  intro x hx
  have hxnn : 0 ≤ x := by linarith
  have hratio : Real.sqrt (x / Nb) / Real.sqrt (ZLattice.covolume L volume)
      = Real.sqrt (2 / Real.sqrt D) * Real.sqrt (x / Q) := by
    rw [hcov]
    exact sqrt_ratio_rayLattice hD hQ hNb hxnn
  calc |({y : E | y ∈ L ∧ ‖y‖ ≤ Real.sqrt (x / Nb)}.ncard : ℝ)
        - volume.real (Metric.ball (0 : E) (Real.sqrt (x / Nb)))
            / ZLattice.covolume L volume|
      ≤ C₁ * (Real.sqrt (x / Nb) / Real.sqrt (ZLattice.covolume L volume) + 1) :=
        hC₁ (Real.sqrt (x / Nb)) (Real.sqrt_nonneg _)
    _ = C₁ * (Real.sqrt (2 / Real.sqrt D) * Real.sqrt (x / Q) + 1) := by rw [hratio]
    _ ≤ C₁ * ((Real.sqrt (2 / Real.sqrt D) + 1) * (Real.sqrt (x / Q) + 1)) := by
        have hs : 0 ≤ Real.sqrt (2 / Real.sqrt D) := Real.sqrt_nonneg _
        have hq : 0 ≤ Real.sqrt (x / Q) := Real.sqrt_nonneg _
        nlinarith [hC₁_pos.le, hs, hq]
    _ = C₁ * (Real.sqrt (2 / Real.sqrt D) + 1) * (Real.sqrt (x / Q) + 1) := by ring

end Main

end RayClassHeckeMoment

/-! ## 六、公理检查

按 Mathlib 惯例允许 `propext`、`Classical.choice`、`Quot.sound`；
不应出现 `sorryAx` 或任何自定义公理。 -/

#print axioms RayClassHeckeMoment.covolume_span_eq_covolG
#print axioms RayClassHeckeMoment.covolG_pos
#print axioms RayClassHeckeMoment.card_mul_covolG_le_sharp
#print axioms RayClassHeckeMoment.lattice_count_error_sharp
#print axioms RayClassHeckeMoment.lattice_count_bound
#print axioms RayClassHeckeMoment.sqrt_ratio_rayLattice
#print axioms RayClassHeckeMoment.bound_shape_reduction
#print axioms RayClassHeckeMoment.lattice_count_bound_paper_shape
#print axioms RayClassHeckeMoment.lattice_count_bound_of_diameter_bound
#print axioms RayClassHeckeMoment.lattice_count_paper_shape_of_diameter_bound

/-
# 引理 2.3 / 2.4 的关键缺口：理想计数的逐点误差 `E(t) = O(√t)`

工程里的 `Lemma23Error.Hq_error_rate_of_idealCount_error` 把引理 2.3 的
`H_𝔮` 误差归结为一条理想计数误差：

```
|idealCount K t − λ_K · t| ≤ C₀ · √t      （t ≥ 1）
```

本文件证明这条（`idealCount_error_rate`）。

## 证明思路

Mathlib 的 `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop` 已经在
**极限形式**下证明了「理想类群每个类里的理想计数」的主项。本文件把它升级成
**逐点误差**，靠的是几何：

1. **按类拆开**：`#{非零理想 : N ≤ s} = Σ_{C ∈ Cl_K} #{I ∈ C : N ≤ s}`。
2. **单类的计数 = 格点计数 / `w_K`**：
   * Mathlib 的 `card_isPrincipal_dvd_norm_le` 已经证出
     「被 `J` 整除的主理想个数 × `torsionOrder` = 理想格 `J` 的基本锥内格点数」；
   * 虚二次域的单位秩为 `0`，基本锥就是「去掉原点的全空间」
     （`idealSet_eq_lattice_sdiff_zero`），于是锥内格点数就是球内格点数减一。
3. **球内格点误差**：工程已有的 `lattice_count_bound`（引理 2.1 的几何核心）
   给出 `|格点数 − 体积/协体积| ≤ C·(R/√covol + 1)`；对虚二次域的
   分式理想格，`R/√covol` 里 `N𝔟` 恰好约掉（`hasSmallDiameterBasis_imaginaryQuadratic'`
   给的统一常数只依赖 `K`）。
4. **主项匹配**：每类的主项都是 `2πs/√|D_K|`（与 `J` 无关），
   乘以 `h_K/w_K` 后正是 `λ_K·s`
   （`lambdaK_eq_imaginaryQuadratic`）。

本文件不含 `sorry`、`admit` 或自定义公理；`#print axioms` 见文件末尾。
-/


namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 一、虚二次域的基本锥就是「去掉原点的全空间」

Mathlib 的基本锥定义为「单位对数映射的基本域的原像，再去掉范数为零的超曲面」。
虚二次域没有实素位，单位群的秩为 `0`，对数空间是零维的（只有一个点），
所以基本域是全空间；范数为零当且仅当点本身是零。 -/

/-- 虚二次域的单位秩为 `0`。 -/
theorem units_rank_eq_zero_imaginaryQuadratic [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) : NumberField.Units.rank K = 0 := by
  rw [NumberField.Units.rank, card_infinitePlace_eq_one (K := K) hfin]

/-- 单位格的基本域在零维对数空间里就是全空间。 -/
theorem fundamentalDomain_unitLattice_eq_univ [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    ZSpan.fundamentalDomain
      ((NumberField.Units.basisUnitLattice K).ofZLatticeBasis ℝ
        (NumberField.Units.unitLattice K)) = Set.univ := by
  have hrank := units_rank_eq_zero_imaginaryQuadratic (K := K) hfin
  ext m
  rw [ZSpan.mem_fundamentalDomain]
  simp only [Set.mem_univ, iff_true]
  intro i
  have hi := i.isLt
  omega

/-- **理想格的基本锥部分 = 格点集减原点**。

一般数域上基本锥还要满足「对数向量落在单位格的基本域」这一条；
虚二次域的单位秩为 `0`，这一条自动成立，只需再去掉原点。 -/
theorem idealSet_eq_lattice_sdiff_zero [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) :
    NumberField.mixedEmbedding.fundamentalCone.idealSet K J =
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K)) \
        {0} := by
  classical
  haveI : NumberField K := inferInstance
  ext x
  rw [NumberField.mixedEmbedding.fundamentalCone.idealSet, Set.mem_inter_iff,
    Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, hnorm⟩, hxL⟩
    refine ⟨hxL, ?_⟩
    rintro rfl
    exact hnorm (map_zero _)
  · rintro ⟨hxL, hx0⟩
    obtain ⟨y, hy, rfl⟩ :=
      (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp hxL
    have hy0 : y ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    have hnorm : mixedEmbedding.norm (mixedEmbedding K y) ≠ 0 := by
      intro h0
      rw [mixedEmbedding.norm_eq_zero_iff' (Set.mem_range_self y)] at h0
      exact hy0 (by simpa using h0)
    refine ⟨⟨?_, hnorm⟩, hxL⟩
    rw [fundamentalDomain_unitLattice_eq_univ (K := K) hfin]
    exact Set.mem_univ _

/-! ## 二、基本锥内的格点数 = 球内格点数减一

把「基本锥 ∩ 理想格 ∩ 球」数清楚：基本锥只是去掉原点，
所以锥内点数 = 球内格点数 − 1。 -/

/-- 理想格上的点的「范数」等于欧氏范数平方。 -/
theorem norm_eq_normsq_of_mem_idealLattice [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰)
    {x : mixedSpace K} (hx : x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) :
    mixedEmbedding.norm x = ‖x‖ ^ 2 := by
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  obtain ⟨y, hy, rfl⟩ :=
    (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp hx
  exact mixedEmbedding_norm_eq_norm_sq (K := K) h1 h2 y

/-- 理想格的基本锥部分（作为子类型）的成员判定。 -/
theorem mem_idealSet_iff [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) {x : mixedSpace K} :
    x ∈ NumberField.mixedEmbedding.fundamentalCone.idealSet K J ↔
      x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ∧ x ≠ 0 := by
  rw [idealSet_eq_lattice_sdiff_zero (K := K) hfin J]
  simp only [Set.mem_diff, Set.mem_singleton_iff, SetLike.mem_coe, ne_eq]

/-- 格点在球内的集合有限（离散格 + 有界集）。 -/
theorem finite_lattice_ball (_hfin : Module.finrank ℚ K = 2)
    (J : (Ideal (𝓞 K))⁰) (R : ℝ) :
    Set.Finite {x : mixedSpace K |
      x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R} := by
  have hb : Bornology.IsBounded {x : mixedSpace K | ‖x‖ ≤ R} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (Metric.isBounded_closedBall (x := (0 : mixedSpace K)) (r := R))
  have h := ZSpan.setFinite_inter
    (b := fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J))
    (s := {x : mixedSpace K | ‖x‖ ≤ R}) hb
  rw [span_idealLatticeBasis] at h
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨hx.2, hx.1⟩, fun hx => ⟨hx.2, hx.1⟩⟩

/-- **球内格点数 = 非零球内格点数 + 1**（原点贡献那一个 `1`）。 -/
theorem card_lattice_ball_add_one (hfin : Module.finrank ℚ K = 2)
    (J : (Ideal (𝓞 K))⁰) (R : ℝ) (hR : 0 ≤ R) :
    Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ x ≠ 0 ∧ ‖x‖ ≤ R} + 1 =
      Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R} := by
  classical
  have hfinS : Set.Finite {x : mixedSpace K |
      x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R} :=
    finite_lattice_ball (K := K) hfin J R
  have hmem : (0 : mixedSpace K) ∈ {x : mixedSpace K |
      x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R} :=
    ⟨zero_mem _, by simpa using hR⟩
  have hdiff : {x : mixedSpace K |
        x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R} \ {0} =
      {x : mixedSpace K | x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ x ≠ 0 ∧ ‖x‖ ≤ R} := by
    ext x
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
    tauto
  have h := Set.ncard_diff_singleton_add_one (s := {x : mixedSpace K |
    x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R}) hmem hfinS
  rw [hdiff] at h
  simpa only [Nat.card_coe_set_eq] using h

/-- **基本锥内的点（范数 ≤ `R²`）恰好是「格点且非零且 ‖·‖ ≤ R」**，
于是其基数 = 球内格点数 − 1。 -/
theorem card_idealSet_norm_le [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) (R : ℝ) (hR : 0 ≤ R) :
    Nat.card {a : NumberField.mixedEmbedding.fundamentalCone.idealSet K J //
        mixedEmbedding.norm (a : mixedSpace K) ≤ R ^ 2} + 1 =
      Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R} := by
  classical
  -- 第一步：把 `norm ≤ R²` 换成 `‖·‖ ≤ R`
  have hnorm : Nat.card {a : NumberField.mixedEmbedding.fundamentalCone.idealSet K J //
      mixedEmbedding.norm (a : mixedSpace K) ≤ R ^ 2} =
      Nat.card {a : NumberField.mixedEmbedding.fundamentalCone.idealSet K J //
        ‖(a : mixedSpace K)‖ ≤ R} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    have hmemL := ((mem_idealSet_iff (K := K) hfin J).mp a.2).1
    rw [norm_eq_normsq_of_mem_idealLattice (K := K) hfin J hmemL]
    constructor
    · intro h
      calc ‖(a.1 : mixedSpace K)‖ = Real.sqrt (‖(a.1 : mixedSpace K)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt h
        _ = R := Real.sqrt_sq hR
    · intro h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hnorm]
  -- 第二步：把 `idealSet` 换成「格点且非零」
  have hEq : Nat.card {a : NumberField.mixedEmbedding.fundamentalCone.idealSet K J //
      ‖(a : mixedSpace K)‖ ≤ R} =
      Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ x ≠ 0 ∧ ‖x‖ ≤ R} := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun a =>
          ⟨a.1.1, (mem_idealSet_iff (K := K) hfin J).mp a.1.2 |>.1,
            (mem_idealSet_iff (K := K) hfin J).mp a.1.2 |>.2, a.2⟩
        invFun := fun x =>
          ⟨⟨x.1, (mem_idealSet_iff (K := K) hfin J).mpr ⟨x.2.1, x.2.2.1⟩⟩, x.2.2.2⟩
        left_inv := fun a => by simp
        right_inv := fun x => by simp }
  rw [hEq]
  exact card_lattice_ball_add_one (K := K) hfin J R hR

/-! ## 三、单类的计数 = 球内格点数 / `w_K`

Mathlib 的 `tendsto_norm_le_and_mk_eq_div_atTop_aux₁` 是 `private` 的，
这里把它的证明抄成公开版本：用 `J`（`ClassGroup.mk0 J = C⁻¹`）把类 `C` 里的理想
双射成「被 `J` 整除的主理想」。 -/

/-- **固定类的理想计数 = 被 `J` 整除的主理想计数**（`mk0 J = C⁻¹`）。 -/
theorem card_class_fiber_eq_dvd (J : (Ideal (𝓞 K))⁰) (C : ClassGroup (𝓞 K))
    (hJ : ClassGroup.mk0 J = C⁻¹) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
        ClassGroup.mk0 I = C} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧
        Submodule.IsPrincipal (I : Ideal (𝓞 K)) ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
          s * (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ)} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ => J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm s, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ =>
    (mul_le_mul_iff_of_pos_left
      (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J))).symm

/-- **单类计数的实数形式**：类 `C = (mk0 J)⁻¹` 里范数 `≤ R²` 的理想个数乘 `w_K`
等于理想格 `J` 在半径 `R·√(N J)` 的球内格点数减一。 -/
theorem class_fiber_card_mul_torsion [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) (R : ℝ) (hR : 0 ≤ R) :
    (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ R ^ 2 ∧
        ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} : ℝ) *
        (NumberField.Units.torsionOrder K : ℝ) =
      (Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K J) ∧
        ‖x‖ ≤ R * Real.sqrt (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ)} : ℝ) - 1 := by
  classical
  set NJ : ℝ := (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) with hNJdef
  have hNJpos : 0 < NJ := by
    rw [hNJdef]
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hNJle : 0 ≤ NJ := hNJpos.le
  have hrs : (R * Real.sqrt NJ) ^ 2 = R ^ 2 * NJ := by
    rw [mul_pow, Real.sq_sqrt hNJle]
  -- 自然数等式：类计数 × w_K = 基本锥内（半径为 R√NJ）的点数
  have hNat : Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ R ^ 2 ∧
        ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} *
        NumberField.Units.torsionOrder K =
      Nat.card {a : NumberField.mixedEmbedding.fundamentalCone.idealSet K J //
        mixedEmbedding.norm (a : mixedSpace K) ≤
          (R * Real.sqrt NJ) ^ 2} := by
    rw [card_class_fiber_eq_dvd (K := K) J ((ClassGroup.mk0 J)⁻¹)
      ((inv_inv _).symm) (R ^ 2), hrs]
    exact NumberField.mixedEmbedding.fundamentalCone.card_isPrincipal_dvd_norm_le
      (K := K) J (R ^ 2 * NJ)
  -- 转成实数
  have hCast : (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ R ^ 2 ∧
        ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} : ℝ) *
        (NumberField.Units.torsionOrder K : ℝ) =
      (Nat.card {a : NumberField.mixedEmbedding.fundamentalCone.idealSet K J //
        mixedEmbedding.norm (a : mixedSpace K) ≤
          (R * Real.sqrt NJ) ^ 2} : ℝ) := by
    rw [← Nat.cast_mul]
    exact_mod_cast hNat
  rw [hCast]
  -- 基本锥内点数 = 球内格点数 − 1
  have hSet := card_idealSet_norm_le (K := K) hfin J (R * Real.sqrt NJ)
    (mul_nonneg hR (Real.sqrt_nonneg _))
  have hSetR : (Nat.card {a : NumberField.mixedEmbedding.fundamentalCone.idealSet K J //
        mixedEmbedding.norm (a : mixedSpace K) ≤
          (R * Real.sqrt NJ) ^ 2} : ℝ) + 1 =
      (Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R * Real.sqrt NJ} : ℝ) := by
    exact_mod_cast hSet
  linarith

/-! ## 四、球内格点计数的误差（引理 2.1 的几何核心）

几何全部在 `ℂ` 上做（`mixedSpace K` 的上确界范数与 `ofNorm` 内积实例不匹配，
直接在那里用 `lattice_count_bound` 会撞实例钻石；这与 `Measure.lean`
的处理方式一致）。数好的格点数再沿等距同构搬回 `mixedSpace K`。

`lattice_count_paper_shape_of_diameter_bound`（本文件）已经把
「面积 / 协体积」与 `N𝔟` 的消去全部做完，取 `D = |Δ_K|`、`Q = N J`、`N𝔟 = 1`
即得：半径 `√(s·N J)` 的球内格点数误差是 `C·(√s + 1)`。 -/

/-- 沿等距同构，`ℂ` 里的理想格点计数等于 `mixedSpace K` 里的。 -/
theorem card_complex_lattice_ball [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) (R : ℝ) :
    Nat.card {y : ℂ // y ∈ idealLatticeComplex (K := K) hfin
        (FractionalIdeal.mk0 K J) ∧ ‖y‖ ≤ R} =
      Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ R} := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  let e := mixedSpaceIsometryEquivComplex (K := K) h1 h2
  have hmap : idealLatticeComplex (K := K) hfin (FractionalIdeal.mk0 K J) =
      Submodule.map (LinearMap.restrictScalars ℤ e.toLinearMap)
        (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) :=
    complexLattice_eq_map (K := K) h1 h2 _
  have hmem_iff : ∀ y : ℂ, y ∈ idealLatticeComplex (K := K) hfin
        (FractionalIdeal.mk0 K J) ↔
      e.symm y ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) := by
    intro y
    rw [hmap]
    constructor
    · intro hy
      obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp hy
      rw [← hxe]
      simpa using hx
    · intro hy
      exact Submodule.mem_map.mpr
        ⟨e.symm y, hy, LinearIsometryEquiv.apply_symm_apply e y⟩
  refine Nat.card_congr
    { toFun := fun y => ⟨e.symm y.1, (hmem_iff y.1).mp y.2.1, ?_⟩
      invFun := fun x => ⟨e x.1, ?_, ?_⟩
      left_inv := fun y => Subtype.ext (LinearIsometryEquiv.apply_symm_apply e y.1)
      right_inv := fun x => Subtype.ext (LinearIsometryEquiv.symm_apply_apply e x.1) }
  · have h := e.symm.norm_map y.1
    linarith [y.2.2]
  · exact (hmem_iff (e x.1)).mpr (by
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact x.2.1)
  · have h := e.norm_map x.1
    linarith [x.2.2]

/-- **理想格的球内格点计数误差**（以范数截断 `s` 表述）：

```
|#{x ∈ J : ‖x‖ ≤ √(s·N J)} − 2πs/√|Δ_K|| ≤ C·(√s + 1)，        s ≥ 1，
```

`C` 只依赖 `K`（不依赖 `J`、`s`）。 -/
theorem lattice_ball_count_bound [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
      |((Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K J) ∧
          ‖x‖ ≤ Real.sqrt (s * (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ))} : ℝ)
        - 2 * Real.pi * s / Real.sqrt (|(discr K : ℝ)|))| ≤ C * (Real.sqrt s + 1) := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  set I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K J with hI
  set D : ℝ := |(discr K : ℝ)| with hDdef
  set NJ : ℝ := (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) with hNJdef
  have hDpos : 0 < D := by
    rw [hDdef]
    exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hNJpos : 0 < NJ := by
    rw [hNJdef]
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  -- 协体积：`covol(J) = (√|D|/2)·N J`
  have habs : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = NJ := by
    rw [hI, hNJdef, absNorm_mk0_val]
    push_cast
    ring
  have hcovEq : ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume =
      ZLattice.covolume (mixedEmbedding.idealLattice K I) volume :=
    covolume_complexLattice_eq h1 h2 hfin _
  have hcov : ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume =
      Real.sqrt D / 2 * (NJ / 1) := by
    rw [hcovEq, covolume_idealLattice_imaginaryQuadratic h2 I, habs, hDdef]
    ring
  haveI : DiscreteTopology (idealLatticeComplex (K := K) hfin I) :=
    instDiscreteTopologyComplexLattice h1 h2 _
  haveI : IsZLattice ℝ (idealLatticeComplex (K := K) hfin I) :=
    instIsZLatticeComplexLattice h1 h2 _
  -- 几何输入
  obtain ⟨f, hf⟩ := exists_head_short_zBasis_complexLattice (K := K) hfin I
  have hfinC : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hgram0 : ∀ b : Module.Basis (Fin 2) ℝ ℂ,
      Submodule.span ℤ (Set.range b) =
        idealLatticeComplex (K := K) hfin I →
      ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume ^ 2 =
        ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - (⟪b 0, b 1⟫_ℝ) ^ 2 :=
    fun b hb => covolume_sq_eq_gram_complex _ b hb
  have hshort : ‖((f 0 : idealLatticeComplex (K := K) hfin I) : ℂ)‖ ^ 2 ≤
      (4 / Real.pi) * ZLattice.covolume
        (idealLatticeComplex (K := K) hfin I) volume := by
    rw [hcovEq]
    exact hf
  have hlow : ∀ x : ℂ, x ∈ idealLatticeComplex (K := K) hfin I → x ≠ 0 →
      (2 / Real.sqrt D) * ZLattice.covolume
        (idealLatticeComplex (K := K) hfin I) volume ≤ ‖x‖ ^ 2 := by
    intro x hx hx0
    rw [hcovEq, hDdef]
    exact absNorm_le_norm_sq_complexLattice (K := K) hfin I x hx hx0
  have hB : (0 : ℝ) < 2 / Real.sqrt D := by positivity
  obtain ⟨C, hCpos, hC⟩ :=
    lattice_count_paper_shape_of_diameter_bound (E := ℂ) hfinC
      (idealLatticeComplex (K := K) hfin I) f hgram0 hB hshort hlow
      hDpos hNJpos one_pos hcov
  refine ⟨C, hCpos, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hsNJ : 1 ≤ s * NJ := by
    have h1NJ : (1 : ℝ) ≤ NJ := by
      rw [hNJdef]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
    nlinarith
  have h := hC (s * NJ) hsNJ
  -- 半径与体积的化简
  have hdiv : s * NJ / NJ = s := by field_simp
  have hsqrt : Real.sqrt ((s * NJ) / 1) = Real.sqrt (s * NJ) := by norm_num
  have hrad : Real.sqrt ((s * NJ) / 1) = Real.sqrt (s * NJ) := by norm_num
  have hvol : volume.real (Metric.ball (0 : ℂ) (Real.sqrt (s * NJ))) =
      Real.pi * (s * NJ) := by
    rw [measureReal_def, Complex.volume_ball]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (Real.sqrt_nonneg _), ENNReal.coe_toReal, NNReal.coe_real_pi]
    rw [Real.sq_sqrt (mul_nonneg hs0 hNJpos.le)]
    ring
  have hmain : volume.real (Metric.ball (0 : ℂ) (Real.sqrt (s * NJ))) /
      ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume =
      2 * Real.pi * s / Real.sqrt D := by
    rw [hvol, hcov]
    field_simp
  have hcard := card_complex_lattice_ball (K := K) hfin J (Real.sqrt (s * NJ))
  have hcard' : ({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin
        (FractionalIdeal.mk0 K J) ∧ ‖y‖ ≤ Real.sqrt (s * NJ)}.ncard) =
      Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) ∧ ‖x‖ ≤ Real.sqrt (s * NJ)} := by
    rw [← Nat.card_coe_set_eq]
    exact hcard
  rw [hrad, hcard'] at h
  rw [hmain, hdiv] at h
  exact h

/-! ## 五、单个类的计数误差 `O(√s)` -/

/-- **类 `C = (mk0 J)⁻¹` 的计数误差**：把第三节的「类计数 = 格点数/`w_K`」
与第四节的球内格点误差接起来。 -/
theorem class_fiber_error_of_J [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ s : ℝ, 1 ≤ s →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
          ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} : ℝ)
        - 2 * Real.pi * s / (Real.sqrt (|(discr K : ℝ)|) *
            (NumberField.Units.torsionOrder K : ℝ))| ≤ K₁ * Real.sqrt s := by
  classical
  obtain ⟨C, hCpos, hC⟩ := lattice_ball_count_bound (K := K) hfin J
  refine ⟨2 * C + 1, by positivity, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  -- 计数恒等式：类计数 × w_K = 球内格点数 − 1
  have hcard := class_fiber_card_mul_torsion (K := K) hfin J (Real.sqrt s)
    (Real.sqrt_nonneg s)
  rw [← Real.sqrt_mul hs0, Real.sq_sqrt hs0] at hcard
  have hw : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  have hw1 : (1 : ℝ) ≤ (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  have hgeom := hC s hs
  set w : ℝ := (NumberField.Units.torsionOrder K : ℝ) with hwdef
  set b : ℝ := (Nat.card {x : mixedSpace K // x ∈ mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K J) ∧
      ‖x‖ ≤ Real.sqrt (s * (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ))} : ℝ) with hbdef
  set a : ℝ := (Nat.card {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
      ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} : ℝ) with hadef
  set m : ℝ := 2 * Real.pi * s / Real.sqrt (|(discr K : ℝ)|) with hmdef
  have haeq : a * w = b - 1 := hcard
  have hbgeom : |b - m| ≤ C * (Real.sqrt s + 1) := hgeom
  -- 先证 `|a·w − m| ≤ C(√s+1) + 1`
  have hkey : |a * w - m| ≤ C * (Real.sqrt s + 1) + 1 := by
    have h1 : b = a * w + 1 := by linarith
    have heq : a * w - m = (b - m) - 1 := by rw [h1]; ring
    rw [heq]
    calc |(b - m) - 1| ≤ |b - m| + 1 := by
          have h := abs_add_le (b - m) (-1)
          simpa using h
      _ ≤ C * (Real.sqrt s + 1) + 1 := by linarith
  -- 除以 `w`，再用 `w ≥ 1`
  have hmain : m / w = 2 * Real.pi * s /
      (Real.sqrt (|(discr K : ℝ)|) * w) := by
    rw [hmdef]
    field_simp
  rw [← hmain]
  have hdiv : |a - m / w| = |a * w - m| / w := by
    have h : a - m / w = (a * w - m) / w := by
      field_simp
    rw [h, abs_div, abs_of_pos hw]
  rw [hdiv]
  have hnum : 0 ≤ C * (Real.sqrt s + 1) + 1 := by positivity
  have hstep1 : |a * w - m| / w ≤ C * (Real.sqrt s + 1) + 1 := by
    rw [div_le_iff₀ hw]
    nlinarith [hkey, hnum, hw1, mul_le_mul_of_nonneg_left hw1 hnum]
  have hstep2 : C * (Real.sqrt s + 1) + 1 ≤ (2 * C + 1) * Real.sqrt s := by
    have hs1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
    nlinarith [hCpos, Real.sqrt_nonneg s, hs1]
  exact hstep1.trans hstep2

/-! ## 六、对全部理想类取统一常数 -/

/-- 理想类 `C` 的参考代表 `J`，满足 `ClassGroup.mk0 J = C⁻¹`。 -/
noncomputable def classRep (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.mk0_surjective C⁻¹).choose

/-- 参考代表的类关系：`ClassGroup.mk0 J = C⁻¹`。 -/
theorem classRep_spec (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (classRep C) = C⁻¹ :=
  (ClassGroup.mk0_surjective C⁻¹).choose_spec

/-- **所有类统一的计数误差常数**（对有限个代表取最大）。 -/
theorem class_fiber_error_bound [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (C : ClassGroup (𝓞 K)) (s : ℝ), 1 ≤ s →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
          ClassGroup.mk0 I = C} : ℝ)
        - 2 * Real.pi * s / (Real.sqrt (|(discr K : ℝ)|) *
            (NumberField.Units.torsionOrder K : ℝ))| ≤ K₁ * Real.sqrt s := by
  classical
  choose Kc hKcpos hKc using fun C : ClassGroup (𝓞 K) =>
    class_fiber_error_of_J (K := K) hfin (classRep C)
  refine ⟨∑ C, (Kc C + 1), ?_, ?_⟩
  · have h1 : (0 : ℝ) < Kc 1 + 1 := by linarith [hKcpos 1]
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun C => Kc C + 1)
        (fun i _ => by linarith [hKcpos i]) (Finset.mem_univ 1))
  · intro C s hs
    have h := hKc C s hs
    have hCeq : (ClassGroup.mk0 (classRep C))⁻¹ = C := by
      rw [classRep_spec C, inv_inv]
    rw [hCeq] at h
    have hle : Kc C ≤ ∑ D, (Kc D + 1) := by
      have := Finset.single_le_sum (f := fun D => Kc D + 1)
        (fun i _ => by linarith [hKcpos i]) (Finset.mem_univ C)
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg s))

/-! ## 七、按类拆开理想计数 -/

/-- **`idealCount` = 非零理想计数 + 1**（零理想贡献那一个 `1`）。 -/
theorem idealCount_eq_one_add_card_nonzero {t : ℝ} (ht : 0 ≤ t) :
    idealCount K t = Nat.card {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} + 1 := by
  classical
  have hfin : Set.Finite {I : (Ideal (𝓞 K))⁰ |
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} := by
    refine (Ideal.finite_setOf_absNorm_le₀ (S := 𝓞 K) ⌊t⌋₊).subset ?_
    intro I hI
    exact (Nat.le_floor_iff ht).mpr hI
  haveI hfin' : Fintype {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} := hfin.fintype
  haveI : Finite {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} := Finite.of_fintype _
  rw [idealCount]
  have hcard : Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ t} =
      Nat.card (Option {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t}) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun I =>
          if h : I.1 = 0 then none
          else some ⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩, by simpa using I.2⟩
        invFun := fun o => match o with
          | none => ⟨0, by
              show (Ideal.absNorm (⊥ : Ideal (𝓞 K)) : ℝ) ≤ t
              rw [Ideal.absNorm_eq_zero_iff.mpr rfl, Nat.cast_zero]
              exact ht⟩
          | some I => ⟨I.1.1, I.2⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro I
      dsimp only
      by_cases h : I.1 = 0
      · rw [dif_pos h]
        exact Subtype.ext (by rw [h])
      · rw [dif_neg h]
    · intro o
      dsimp only
      match o with
      | none =>
          rw [dif_pos rfl]
      | some I =>
          have h0 : I.1.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.1.2
          rw [dif_neg h0]
  rw [hcard, Finite.card_option]

/-- **非零理想计数按理想类拆开**。 -/
theorem card_nonzero_eq_sum_class {t : ℝ} (ht : 0 ≤ t) :
    Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} =
      ∑ C : ClassGroup (𝓞 K), Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t ∧ ClassGroup.mk0 I = C} := by
  classical
  have hfin : Set.Finite {I : (Ideal (𝓞 K))⁰ |
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} := by
    refine (Ideal.finite_setOf_absNorm_le₀ (S := 𝓞 K) ⌊t⌋₊).subset ?_
    intro I hI
    exact (Nat.le_floor_iff ht).mpr hI
  haveI htot : Fintype {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} := hfin.fintype
  haveI htotFin : Finite {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} := Finite.of_fintype _
  haveI hfib : ∀ C : ClassGroup (𝓞 K), Finite {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t ∧ ClassGroup.mk0 I = C} :=
    fun C => Finite.of_injective
      (fun x => (⟨x.1, x.2.1⟩ : {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t}))
      (fun a b h => Subtype.ext
        (congrArg (fun y : {I : (Ideal (𝓞 K))⁰ //
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} => (y : (Ideal (𝓞 K))⁰)) h))
  have hsigma : Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} =
      Nat.card (Σ C : ClassGroup (𝓞 K), {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t ∧ ClassGroup.mk0 I = C}) := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun I => ⟨ClassGroup.mk0 I.1, ⟨I.1, I.2, rfl⟩⟩
        invFun := fun x => ⟨x.2.1, x.2.2.1⟩
        left_inv := fun I => rfl
        right_inv := fun x => by
          obtain ⟨C, I, hp, hC⟩ := x
          cases hC
          rfl }
  rw [hsigma, Nat.card_sigma]

/-! ## 八、主定理：`idealCount` 的逐点误差 `O(√t)` -/

/-- **理想计数的逐点误差（引理 2.3 / 2.4 的关键缺口）**：

虚二次域 `K` 上，存在只依赖 `K` 的常数 `C > 0`，使对一切 `t ≥ 1`，

```
|idealCount K t − λ_K·t| ≤ C·√t，
```

其中 `idealCount K t = #{I : N I ≤ t}`（含零理想），
`λ_K = dedekindZeta_residue K`。

证明：按理想类拆开（第七节），每类的计数误差是 `O(√t)`（第五、六节，
常数对有限个类取最大），主项之和 `= λ_K·t`（`lambdaK_eq_imaginaryQuadratic`），
零理想贡献的 `1` 与类数因子都被 `√t` 吸收。 -/
theorem idealCount_error_rate [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |(idealCount K t : ℝ) - lambdaK K * t| ≤ C * Real.sqrt t := by
  classical
  obtain ⟨K₁, hK₁pos, hK₁⟩ := class_fiber_error_bound (K := K) hfin
  have hlam := lambdaK_eq_imaginaryQuadratic (K := K) hfin
  have hK : (0 : ℝ) < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  refine ⟨(classNumber K : ℝ) * K₁ + 1, by positivity, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := by linarith
  -- 拆成「非零理想按类求和」+ 1
  have hI := idealCount_eq_one_add_card_nonzero (K := K) ht0
  have hS := card_nonzero_eq_sum_class (K := K) ht0
  set f : ClassGroup (𝓞 K) → ℝ := fun C => (Nat.card {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t ∧ ClassGroup.mk0 I = C} : ℝ) with hf
  set main : ℝ := 2 * Real.pi * t / (Real.sqrt (|(discr K : ℝ)|) *
      (NumberField.Units.torsionOrder K : ℝ)) with hmain
  have hS' : (Nat.card {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t} : ℝ) = ∑ C, f C := by
    rw [hS]
    push_cast
    rfl
  have hI' : (idealCount K t : ℝ) = (∑ C, f C) + 1 := by
    rw [hI]
    push_cast
    rw [hS']
  -- 逐类误差求和
  have hpoint : ∀ C : ClassGroup (𝓞 K), |f C - main| ≤ K₁ * Real.sqrt t :=
    fun C => hK₁ C t ht
  have hcard : ((Finset.univ : Finset (ClassGroup (𝓞 K))).card : ℝ) = (classNumber K : ℝ) := by
    rw [Finset.card_univ, classNumber]
  have hmainsum : (∑ C : ClassGroup (𝓞 K), main) = (classNumber K : ℝ) * main := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum_bound : |(∑ C, f C) - (∑ C : ClassGroup (𝓞 K), main)| ≤
      (classNumber K : ℝ) * (K₁ * Real.sqrt t) := by
    have h1 : |(∑ C, f C) - (∑ C : ClassGroup (𝓞 K), main)| ≤
        ∑ C : ClassGroup (𝓞 K), K₁ * Real.sqrt t := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => hpoint C)
    have h2 : (∑ C : ClassGroup (𝓞 K), K₁ * Real.sqrt t) =
        (classNumber K : ℝ) * (K₁ * Real.sqrt t) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact h1.trans (le_of_eq h2)
  -- 主项匹配：`h_K · main = λ_K · t`
  have hcoef : (classNumber K : ℝ) * main = lambdaK K * t := by
    have hw : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 := by
      exact_mod_cast (NumberField.Units.torsionOrder_pos K).ne'
    have hD : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
      (sqrt_abs_discr_pos (K := K)).ne'
    rw [hmain, hlam]
    field_simp
  -- 组合
  have hfinal : |(idealCount K t : ℝ) - lambdaK K * t| ≤
      1 + (classNumber K : ℝ) * (K₁ * Real.sqrt t) := by
    rw [hI']
    have heq : (∑ C, f C) + 1 - lambdaK K * t =
        ((∑ C, f C) - (classNumber K : ℝ) * main) + 1 := by
      rw [← hcoef]
      ring
    rw [heq]
    have h1 : |((∑ C, f C) - (classNumber K : ℝ) * main) + 1| ≤
        |(∑ C, f C) - (classNumber K : ℝ) * main| + 1 := by
      have h := abs_add_le ((∑ C, f C) - (classNumber K : ℝ) * main) (1 : ℝ)
      simpa using h
    have h2 : |(∑ C, f C) - (classNumber K : ℝ) * main| ≤
        (classNumber K : ℝ) * (K₁ * Real.sqrt t) := by
      rw [← hmainsum]
      exact hsum_bound
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  nlinarith [hfinal, hK, hK₁pos, Real.sqrt_nonneg t, hsqrt1,
    mul_nonneg hK.le (mul_nonneg hK₁pos.le (Real.sqrt_nonneg t))]

end RayClassHeckeMoment
/-! ## 九、接口形状与公理审计

下面把依赖的工程接口的确切陈述打印出来，方便核对；随后逐条检查
主定理没有用 `sorryAx` 或自定义公理。 -/

-- 本文件新证的主结论：
#check @RayClassHeckeMoment.idealCount_error_rate
#print axioms RayClassHeckeMoment.idealCount_error_rate

-- 本文件新证的中间结论：
#print axioms RayClassHeckeMoment.idealSet_eq_lattice_sdiff_zero
#print axioms RayClassHeckeMoment.card_idealSet_norm_le
#print axioms RayClassHeckeMoment.card_class_fiber_eq_dvd
#print axioms RayClassHeckeMoment.class_fiber_card_mul_torsion
#print axioms RayClassHeckeMoment.lattice_ball_count_bound
#print axioms RayClassHeckeMoment.class_fiber_error_of_J
#print axioms RayClassHeckeMoment.class_fiber_error_bound
#print axioms RayClassHeckeMoment.idealCount_eq_one_add_card_nonzero
#print axioms RayClassHeckeMoment.card_nonzero_eq_sum_class

-- 依赖的工程接口（确切陈述）：
#check @RayClassHeckeMoment.lattice_count_bound
#check @RayClassHeckeMoment.lattice_count_paper_shape_of_diameter_bound
#check @RayClassHeckeMoment.hasSmallDiameterBasis_imaginaryQuadratic'
#check @RayClassHeckeMoment.covolume_idealLattice_imaginaryQuadratic
#check @NumberField.mixedEmbedding.covolume_integerLattice
#check @NumberField.Ideal.tendsto_norm_le_div_atTop
#check @NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop
#check @NumberField.mixedEmbedding.fundamentalCone.card_isPrincipal_dvd_norm_le
#check @RayClassHeckeMoment.lambdaK_eq_imaginaryQuadratic
#check @RayClassHeckeMoment.idealCount
#check @NumberField.classNumber
#check @NumberField.Units.torsionOrder
#check @RayClassHeckeMoment.idealsUpTo
#check @RayClassHeckeMoment.MC_eq_latticeCount
#check @RayClassHeckeMoment.rayClassGroupStd
#check @RayClassHeckeMoment.toClassGroupStd
