import Mathlib.Tactic
import RayClassHeckeMoment.Lemma21Gp
import RayClassHeckeMoment.LKConvergence
import RayClassHeckeMoment.Measure
import RayClassHeckeMoment.Rebuild
import RayClassHeckeMoment.Translated

/-! # `ModuleEUncond`：模块 E 的无条件化（标准射线类群上的逐类计数） -/
open Filter Ideal NumberField MeasureTheory Module
open scoped BigOperators Topology
open scoped nonZeroDivisors


/-
# 模块 E 的无条件化

论文第 381–429 行（模块 E）要证：

> 对非主射线类特征 `χ`，`P_χ(T) = Σ_{N𝔞≤T} χ(𝔞)/N𝔞` 在 `T → ∞` 时收敛。

## 两个需要无条件化的问题

### 问题 1：`LKConvergence` 用的是**无限**射线类群

工程里有两套射线类群定义：

* `rayClassGroupCorrect K q = J / P_𝔮`（`RayClassCorrect.lean`）——**无限群**，
  所以 `LKConvergence.classCount`、`ACharBound.ray_class_char_partial_sum_bound`
  都要带一个 `[Fintype (rayClassGroupCorrect K q)]` 假设，而该假设**不可能满足**，
  这些定理在逻辑上因此是空洞的。
* `rayClassGroupStd K q = I(𝔮) / P_𝔮`（`RayClassStd.lean`）——有限群，
  有限性由 `finite_rayClassGroupStd_of_ne_bot` 无条件给出。

这里把模块 E 的整条链条在**有限群**上重建一遍：

```
逐类计数误差  ⟹  A(N) = Σ_{N𝔞≤N} χ([𝔞]) 的部分和界  ⟹  P_χ(T) 收敛  ⟹  L_K(1,χ) 是真极限
```

这样不需要任何 `[Fintype]` 假设，链条第 (1)(2)(3) 步全部无条件。

### 问题 2：逐类计数误差本身

链条唯一的输入是论文引理 2.1 的逐类计数误差

```
‖M_C(N) − c_𝔮·N‖ ≪_K √(N/Q) + 1。
```

这里把「这一条 ⟹ 模块 E 结论」完整证出（`tendsto_Pchi_std_of_classCount_bound`），
并在文件末尾说明链条下游所需的字典。

## 说明

本文件不含 `sorry` / `admit` / 自定义公理。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、标准射线类群上的逐类计数 -/

/-- **理想 `I` 在标准射线类群 `Cl_𝔮 = I(𝔮)/P_𝔮` 中的类**。

`I = 0` 或 `I` 与 `𝔮` 不互素时返回 `none`（论文的求和本来也只对与 `𝔮`
互素的理想做）。这是一个**总函数**，便于把「按类分组」写成 `Finset` 上的重排。 -/
noncomputable def classOfIdealStd (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) :
    Option (rayClassGroupStd K q) := by
  classical
  exact if h : ∃ (hI : I ≠ 0), IsCoprimeTo K q
      (((toFractionalIdealUnit K I hI) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    then some (rayClassOfIdealStd K q I h.choose h.choose_spec) else none

/-- **射线类 `C` 中范数不超过 `N` 的非零理想个数**（论文的 `M_C(N)`，
标准射线类群版本）。 -/
noncomputable def classCountStd (q : Ideal (𝓞 K)) (C : rayClassGroupStd K q)
    (N : ℕ) : ℕ := by
  classical
  exact ((idealsUpTo K N).filter (fun I => classOfIdealStd K q I = some C)).card

/-- **`pinnedWStd` 与 `classOfIdealStd` 的关系**：

`pinnedWStd q χ I` 就是「`I` 的类等于 `C` 时取 `χ C`，否则取 `0`」。
这正是论文的权重 `w 𝔞 = χ([𝔞])`（不互素时补 `0`）。 -/
theorem pinnedWStd_eq_classOfIdealStd (q : Ideal (𝓞 K)) (χ : RayCharStd K q)
    (I : Ideal (𝓞 K)) :
    pinnedWStd K q χ I
      = match classOfIdealStd K q I with
        | some C => (χ C : ℂ)
        | none => 0 := by
  classical
  unfold pinnedWStd classOfIdealStd
  by_cases h : ∃ (hI : I ≠ 0), IsCoprimeTo K q
      (((toFractionalIdealUnit K I hI) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

/-! ## 二、按射线类分组

`A(N) = Σ_{N𝔞≤N} w 𝔞 = Σ_C χ(C)·M_C(N)`。 -/

/-- **按射线类分组**（标准群版本）：

```
Σ_C M_C(N)·χ(C) = Σ_{N𝔞≤N} w 𝔞，   w 𝔞 = χ([𝔞])。
```

证明是把 `M_C(N)` 写成指示函数之和，交换求和次序，再对每个 `I`
用「`Σ_C [I 的类 = C]·χ(C) = χ([I])`」。 -/
theorem sum_classCountStd_mul_eq (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupStd K q)] (χ : RayCharStd K q) (N : ℕ) :
    ∑ C : rayClassGroupStd K q, (classCountStd K q C N : ℂ) * (χ C : ℂ)
      = idealPartialSum K (pinnedWStd K q χ) N := by
  classical
  -- `M_C(N)` 写成指示函数之和。
  have hcard : ∀ C : rayClassGroupStd K q, (classCountStd K q C N : ℂ)
      = ∑ I ∈ idealsUpTo K N,
          (if classOfIdealStd K q I = some C then (1 : ℂ) else 0) := by
    intro C
    rw [classCountStd, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : classOfIdealStd K q I = some C <;> simp [h]
  calc ∑ C : rayClassGroupStd K q, (classCountStd K q C N : ℂ) * (χ C : ℂ)
      = ∑ C : rayClassGroupStd K q,
          (∑ I ∈ idealsUpTo K N,
            (if classOfIdealStd K q I = some C then (1 : ℂ) else 0)) * (χ C : ℂ) := by
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [hcard C]
    _ = ∑ C : rayClassGroupStd K q, ∑ I ∈ idealsUpTo K N,
          ((if classOfIdealStd K q I = some C then (1 : ℂ) else 0) * (χ C : ℂ)) := by
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ I ∈ idealsUpTo K N, ∑ C : rayClassGroupStd K q,
          ((if classOfIdealStd K q I = some C then (1 : ℂ) else 0) * (χ C : ℂ)) :=
        Finset.sum_comm
    _ = ∑ I ∈ idealsUpTo K N, pinnedWStd K q χ I := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [pinnedWStd_eq_classOfIdealStd K q χ I]
        cases hg : classOfIdealStd K q I with
        | none =>
            refine Finset.sum_eq_zero fun C _ => ?_
            simp
        | some C₀ =>
            have hsum : (∑ C : rayClassGroupStd K q,
                  ((if (some C₀ : Option (rayClassGroupStd K q)) = some C then (1 : ℂ) else 0)
                    * (χ C : ℂ)))
                = ∑ C : rayClassGroupStd K q, (if C₀ = C then (χ C : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun C _ => ?_
              by_cases h : C₀ = C
              · subst h
                rw [if_pos rfl, if_pos rfl, one_mul]
              · have h' : ¬ ((some C₀ : Option (rayClassGroupStd K q)) = some C) := by
                  simp [h]
                rw [if_neg h', if_neg h, zero_mul]
            rw [hsum, Fintype.sum_ite_eq C₀ (fun C => (χ C : ℂ))]
    _ = idealPartialSum K (pinnedWStd K q χ) N := rfl

/-! ## 三、逐类计数误差 ⟹ 理想部分和界 -/

/-- **逐类计数误差 ⟹ `A(N)` 的部分和界**（标准群版本，论文第 402 行）。

设非主特征 `χ` 的逐类误差满足

```
‖M_C(N) − c·N‖ ≤ K₀·(√(N/Q) + 1)   （对每个射线类 C），
```

则

```
‖Σ_{N𝔞≤N} χ([𝔞])‖ ≤ h_𝔮·K₀·(√(N/Q) + 1)，
```

其中 `h_𝔮 = #Cl_𝔮 = Fintype.card (rayClassGroupStd K q)`。

证明只用两条代数事实（`ACharBound` 里的通用引理）：主项 `c·N` 乘
`χ(C)` 求和后消失（`char_sum_density_cancels_of_ne_one`），
误差和用三角不等式控制（`char_error_sum_bound_lemma21`）。 -/
theorem idealPartialSum_bound_of_classCountStd (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupStd K q)] (χ : RayCharStd K q) (hχ : χ ≠ 1)
    (c K₀ Q : ℝ) (_hK₀ : 0 ≤ K₀) (_hQ : 0 < Q)
    (N : ℕ) (_hN : 1 ≤ N)
    (hcount : ∀ C : rayClassGroupStd K q,
      ‖(classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) :
    ‖idealPartialSum K (pinnedWStd K q χ) N‖
      ≤ (Fintype.card (rayClassGroupStd K q) : ℝ) * (K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) := by
  classical
  -- 把部分和写成 `Σ_C χ(C)·M_C(N)`。
  have hgroup : idealPartialSum K (pinnedWStd K q χ) N
      = ∑ C : rayClassGroupStd K q, (χ C : ℂ) * (classCountStd K q C N : ℂ) := by
    rw [← sum_classCountStd_mul_eq K q χ N]
    exact Finset.sum_congr rfl fun C _ => mul_comm _ _
  rw [hgroup]
  -- 拆成「主项 + 误差」。
  have hsplit : ∀ C : rayClassGroupStd K q,
      (χ C : ℂ) * (classCountStd K q C N : ℂ)
        = (χ C : ℂ) * ((c : ℂ) * (N : ℂ)
            + ((classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ))) := by
    intro C
    ring
  rw [Finset.sum_congr rfl fun C _ => hsplit C]
  have hcancel := char_sum_density_cancels_of_ne_one (G := rayClassGroupStd K q) χ hχ
    (fun C => (classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ)) (c : ℂ) ((N : ℂ))
  calc ‖∑ C : rayClassGroupStd K q,
        (χ C : ℂ) * ((c : ℂ) * (N : ℂ)
          + ((classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ)))‖
      = ‖∑ C : rayClassGroupStd K q,
          (χ C : ℂ) * ((classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ))‖ := by
        exact congrArg (fun z : ℂ => ‖z‖) hcancel
    _ ≤ (Fintype.card (rayClassGroupStd K q) : ℝ) * (K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) :=
        char_error_sum_bound_lemma21 χ
          (fun C => (classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ)) K₀ (N : ℝ) Q hcount

/-! ## 四、逐类计数误差 ⟹ `P_χ` 收敛（模块 E 的主结论） -/

/-- **模块 E（标准群版本）**：逐类计数误差 ⟹ `P_χ(T)` 收敛。

这是 `LKConvergence.tendsto_Pchi_of_partial_sum_bound` 与第三节的部分和界的拼接；
`Q` 换成 `1/Q` 是因为上游定理用 `√(N·Q')` 形状。 -/
theorem tendsto_Pchi_std_of_classCount_bound (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (χ : RayCharStd K q) (hχ : χ ≠ 1)
    (c K₀ Q : ℝ) (hK₀ : 0 ≤ K₀) (hQ : 0 < Q)
    (hcount : ∀ (C : rayClassGroupStd K q) (N : ℕ), 1 ≤ N →
      ‖(classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) :
    ∃ L : ℂ,
      Tendsto (fun T : ℕ => Pchi K (pinnedWStd K q χ) T) atTop (nhds L) := by
  classical
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  refine tendsto_Pchi_of_partial_sum_bound (K := K) (w := pinnedWStd K q χ)
    (C := (Fintype.card (rayClassGroupStd K q) : ℝ) * K₀) (Q := 1 / Q)
    (mul_nonneg (by positivity) hK₀) (by positivity) ?_
  intro N hN
  have h := idealPartialSum_bound_of_classCountStd K q χ hχ c K₀ Q hK₀ hQ N hN
    (fun C => hcount C N hN)
  have hQinv : (N : ℝ) * (1 / Q) = (N : ℝ) / Q := by ring
  rw [hQinv]
  calc ‖idealPartialSum K (pinnedWStd K q χ) N‖
      ≤ (Fintype.card (rayClassGroupStd K q) : ℝ) * (K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) := h
    _ = ((Fintype.card (rayClassGroupStd K q) : ℝ) * K₀)
          * (Real.sqrt ((N : ℝ) / Q) + 1) := by ring

/-- **模块 E 的最终落点：`LK K w` 是真极限**（标准群版本）。

逐类计数误差成立时，`LK K (pinnedWStd q χ)` 定义里 `Classical.choose`
挑到的确实是 `P_χ` 的极限，不是兜底的 `0`。 -/
theorem LK_is_true_limit_std_of_classCount_bound (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (χ : RayCharStd K q) (hχ : χ ≠ 1)
    (c K₀ Q : ℝ) (hK₀ : 0 ≤ K₀) (hQ : 0 < Q)
    (hcount : ∀ (C : rayClassGroupStd K q) (N : ℕ), 1 ≤ N →
      ‖(classCountStd K q C N : ℂ) - (c : ℂ) * (N : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) :
    Tendsto (fun T : ℕ => Pchi K (pinnedWStd K q χ) T) atTop
      (nhds (LK K (pinnedWStd K q χ))) := by
  classical
  obtain ⟨L, hL⟩ := tendsto_Pchi_std_of_classCount_bound K q hq χ hχ c K₀ Q hK₀ hQ hcount
  exact LK_spec K _ ⟨L, hL⟩

/-! ## 五、平移圆盘计数：`Λ = 𝔮𝔟⁻¹` 的论文形状误差（无条件）

论文引理 2.1 的几何部分要数的是**以 `−1` 为心**的圆盘里的格点：

```
#{α ∈ 1 + 𝔮𝔟⁻¹ : |α|² ≤ x/N𝔟}
```

令 `Λ = 𝔮𝔟⁻¹`、`z = α − 1`，这等价于「`z ∈ Λ` 且 `‖1 + z‖ ≤ √(x/N𝔟)`」，
即 `Λ` 在以 `−1` 为心的圆盘里的格点数。本节把 `TranslatedDisc.lean` 的
平移圆盘定理 `lattice_count_bound_shifted_of_diameter` 实例化到
`Λ = idealLattice(𝔮𝔟⁻¹)` 上，**无条件**得到论文引理 2.1 的误差形状：

```
|#{z ∈ Λ : ‖1+z‖ ≤ R} − πR²/covol(Λ)| ≤ C·(√(x/N𝔟)/√covol(Λ) + 1)
 = C·(√(2/√|D_K|)·√(x/Q) + 1) ≤ C'·(√(x/Q) + 1)。
```

常数 `C'` 只依赖数域 `K`（通过 `|D_K|`），与 `x`、`𝔟`、`𝔮` 都无关。 -/

section Geometric

variable [IsTotallyComplex K]

/-- **`idealLatticeComplex` 的统一直径界**（常数 `10/π + √|D_K|` 只依赖 `K`）。

这是 `MeasureNormalize.hasSmallDiameterBasis_imaginaryQuadratic'` 的 `ℂ` 版本：
在 `ℂ` 上用面积等式与取整引理得到直径界，常数化简为 `10/π + √|D_K|`。 -/
theorem exists_basis_diameter_complexLattice (hfin : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ bb : Module.Basis (Fin 2) ℝ ℂ,
      Submodule.span ℤ (Set.range bb) = idealLatticeComplex (K := K) hfin I ∧
      (∑ i, ‖bb i‖) ^ 2 ≤ (10 / Real.pi + Real.sqrt |(discr K : ℝ)|) *
        ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hD : (0 : ℝ) < Real.sqrt |(discr K : ℝ)| := sqrt_abs_discr_pos (K := K)
  have hB : (0 : ℝ) < 2 / Real.sqrt |(discr K : ℝ)| := by positivity
  haveI : DiscreteTopology (idealLatticeComplex (K := K) hfin I) :=
    instDiscreteTopologyComplexLattice h1 h2 _
  haveI : IsZLattice ℝ (idealLatticeComplex (K := K) hfin I) :=
    instIsZLatticeComplexLattice h1 h2 _
  obtain ⟨f, hshort⟩ := exists_head_short_zBasis_complexLattice (K := K) hfin I
  have hlow := absNorm_le_norm_sq_complexLattice (K := K) hfin I
  have hcov := covolume_complexLattice_eq (K := K) h1 h2 hfin
    (mixedEmbedding.idealLattice K I)
  have hshort' : ‖((f 0 : idealLatticeComplex (K := K) hfin I) : ℂ)‖ ^ 2 ≤
      4 / Real.pi * ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume := by
    rw [hcov]
    exact hshort
  have hlow' : ∀ x : ℂ, x ∈ idealLatticeComplex (K := K) hfin I → x ≠ 0 →
      (2 / Real.sqrt |(discr K : ℝ)|) *
        ZLattice.covolume (idealLatticeComplex (K := K) hfin I) volume ≤ ‖x‖ ^ 2 := by
    intro x hx hx0
    rw [hcov]
    exact hlow x hx hx0
  obtain ⟨bb, hspan, hdiam⟩ := exists_basis_diameter_bound_complex
    (idealLatticeComplex (K := K) hfin I) f hB hshort' hlow'
  refine ⟨bb, hspan, ?_⟩
  have hconst : 2 * (4 / Real.pi + 1 / (2 / Real.sqrt |(discr K : ℝ)|)
      + (4 / Real.pi) / 4) = 10 / Real.pi + Real.sqrt |(discr K : ℝ)| := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hDne : Real.sqrt |(discr K : ℝ)| ≠ 0 := ne_of_gt hD
    field_simp
    ring
  rw [← hconst]
  exact hdiam

set_option linter.unusedSectionVars false in
/-- **平移圆盘计数（论文引理 2.1 的几何部分，无条件）**：

对 `Λ = 𝔮𝔟⁻¹`（作为 `ℂ` 中的格 `idealLatticeComplex(Λ)`），以 `−1` 为心、
半径 `R = √(x/N𝔟)` 的圆盘里的格点数满足论文形状的误差

```
|#{z ∈ Λ : ‖1+z‖ ≤ R} − 2πx/(√|D_K|·Q)| ≤ C·(√(x/Q) + 1)，
```

常数 `C` 只依赖 `K`，与 `x`、`𝔟`、`𝔮` 无关（这正是引理 2.1 强调的「一致」）。 -/
theorem shifted_rayLattice_count_paper_shape [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
          ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ))}.ncard : ℝ)
        - 2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))|
      ≤ C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  -- 判别式的平方根
  have hDD : (0 : ℝ) < |(discr K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hD : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos_of_pos hDD
  -- `N𝔮 > 0`、`N𝔟 > 0`
  have hQ : 0 < (Ideal.absNorm q : ℝ) := by
    have hne : Ideal.absNorm q ≠ 0 := fun h0 => hq (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hNb : 0 < (Ideal.absNorm b : ℝ) := by
    have hne : Ideal.absNorm b ≠ 0 := fun h0 => hb (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero hne
  -- 直径界与协体积
  haveI : DiscreteTopology
      (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) :=
    instDiscreteTopologyComplexLattice h1 h2 _
  haveI : IsZLattice ℝ (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) :=
    instIsZLatticeComplexLattice h1 h2 _
  obtain ⟨bb, hbbspan, hbbdiam⟩ :=
    exists_basis_diameter_complexLattice (K := K) hfin (rayLattice q b hq hb)
  have hC₀ : 0 ≤ 10 / Real.pi + Real.sqrt |(discr K : ℝ)| := by positivity
  have hcov : ZLattice.covolume
        (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume =
      Real.sqrt |(discr K : ℝ)| / 2 *
        ((Ideal.absNorm q : ℝ) / (Ideal.absNorm b : ℝ)) := by
    rw [covolume_complexLattice_eq (K := K) h1 h2 hfin]
    exact covolume_rayLattice (K := K) h2 q b hq hb
  -- 平移圆盘定理：`v = 1`（平移向量）
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lattice_count_bound_shifted_of_diameter (E := ℂ)
    Complex.finrank_real_complex (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb))
    (10 / Real.pi + Real.sqrt |(discr K : ℝ)|) hC₀ ⟨bb, hbbspan, hbbdiam⟩ (1 : ℂ)
  refine ⟨C₁ * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) + 1), by positivity,
    fun x hx => ?_⟩
  have hxnn : (0 : ℝ) ≤ x := by linarith
  have hR : 0 ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ)) := Real.sqrt_nonneg _
  have hcount := hC₁ (Real.sqrt (x / (Ideal.absNorm b : ℝ))) hR
  -- 圆盘面积：`πR² = πx/N𝔟`
  have hvol : volume.real (Metric.ball (0 : ℂ) (Real.sqrt (x / (Ideal.absNorm b : ℝ)))) =
      Real.pi * (x / (Ideal.absNorm b : ℝ)) := by
    rw [measureReal_def, Complex.volume_ball]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.coe_toReal, NNReal.coe_real_pi]
    rw [Real.sq_sqrt (by positivity)]
    ring
  -- 面积 / 协体积 = 论文主项 `2πx/(√|D|·Q)`
  have hmain : volume.real (Metric.ball (0 : ℂ)
        (Real.sqrt (x / (Ideal.absNorm b : ℝ)))) /
        ZLattice.covolume (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume =
      2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ)) := by
    rw [hvol, hcov]
    exact disc_area_div_covolume_formula |(discr K : ℝ)| (Ideal.absNorm q : ℝ)
      (Ideal.absNorm b : ℝ) x hD hQ hNb
  rw [hmain] at hcount
  -- `R/√covol = √(2/√|D|)·√(x/Q)`（`N𝔟` 约掉）
  have hratio : Real.sqrt (x / (Ideal.absNorm b : ℝ)) /
      Real.sqrt (ZLattice.covolume
        (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume) =
      Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) *
        Real.sqrt (x / (Ideal.absNorm q : ℝ)) := by
    rw [hcov]
    exact sqrt_ratio_rayLattice hDD hQ hNb hxnn
  calc |({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
          ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ))}.ncard : ℝ)
        - 2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))|
      ≤ C₁ * (Real.sqrt (x / (Ideal.absNorm b : ℝ)) /
          Real.sqrt (ZLattice.covolume
            (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume) + 1) := hcount
    _ = C₁ * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) *
          Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by rw [hratio]
    _ ≤ C₁ * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) + 1) *
          (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
        have hs : 0 ≤ Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) := Real.sqrt_nonneg _
        have hq' : 0 ≤ Real.sqrt (x / (Ideal.absNorm q : ℝ)) := Real.sqrt_nonneg _
        nlinarith [hC₁pos.le, hs, hq', mul_nonneg hs hq']
    _ = C₁ * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) + 1) *
          (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := rfl

/-! ### 五之补：引理 2.1 的主项系数（标准群版，无条件）

`Lemma21Final.mainTermCoeff_eq` 的主项系数带一条显式前提 `hclass`，而它的
`rayClassNumberCorrect` 是 `J/P_𝔮`（无限群）的基数，于是该前提为假、定理空洞。
下面用 `card_rayClassGroupStd_final`（无条件）把同一条恒等式在
标准射线类群 `rayClassNumberStd = Nat.card (Cl_𝔮)` 上重写一遍。 -/

set_option linter.unusedSectionVars false in
/-- **射线类数公式（`ℝ` 形式，标准群，无条件）**：
`|Cl_𝔮| = h_K·φ_K(𝔮)·w_𝔮/w_K`。

`card_rayClassGroupStd_final` 给的是 `ℕ` 上带整除的等式；
这里先复用 `card_rayClassGroupStd_of_hyp` 的中间等式转成 `ℝ` 上的除法形式。 -/
theorem card_rayClassGroupStd_real [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    (rayClassNumberStd K q : ℝ) =
      (classNumber K : ℝ) * (eulerPhi K q : ℝ) * (wq K q : ℝ) /
        (NumberField.Units.torsionOrder K : ℝ) := by
  classical
  rw [rayClassNumberStd]
  -- 复用基数分解 `natCard_ks_quot_mul_card_inf`，得到 `|Cl_𝔮|·w_K = h_K·φ_K·w_𝔮`
  have hcard := natCard_ks_quot_mul_card_inf K q
  rw [card_KS_quot_UqSub_eq_eulerPhi K q hq, natCard_UqSub_inf_ESub,
    natCard_ESub, natCard_unitsInK_eq_torsionOrder K hfin] at hcard
  have key : Nat.card (rayClassGroupStd K q) * NumberField.Units.torsionOrder K
      = classNumber K * eulerPhi K q * wq K q := by
    rw [natCard_rayClassGroupStd_eq_classNumber_mul_ker K q
        (toClassGroupStd_surjective K q hq), natCard_ker_eq,
      mul_assoc, hcard.symm, ← mul_assoc]
  have ht : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  rw [eq_div_iff ht.ne']
  exact_mod_cast key

set_option linter.unusedSectionVars false in
/-- **引理 2.1 的主项系数（标准射线类群版）**：

```
(πR² / covol(𝔮𝔟⁻¹)) / w_𝔮 = λ_K·φ_K(𝔮)/(h_𝔮·Q)·x，   R² = x/N𝔟，
```

这里把 `covol(𝔮𝔟⁻¹)` 直接写成 `covolume_rayLattice` 给出的显式值
`(√|D_K|/2)·(Q/N𝔟)`（两者相等正是 `covolume_rayLattice`）。
`h_𝔮` 用标准群的类数 `rayClassNumberStd`，其公式由
`card_rayClassGroupStd_real` 无条件给出。 -/
theorem mainTermCoeffStd_eq [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (_hb : b ≠ ⊥) (x : ℝ)
    (hQ : 0 < (Ideal.absNorm q : ℝ)) (hNb : 0 < (Ideal.absNorm b : ℝ))
    (hphi : (eulerPhi K q : ℝ) ≠ 0)
    (hwq : (wq K q : ℝ) ≠ 0)
    (hD : 0 < Real.sqrt |(discr K : ℝ)|) :
    (Real.pi * (x / (Ideal.absNorm b : ℝ)) /
        (Real.sqrt |(discr K : ℝ)| / 2 *
          ((Ideal.absNorm q : ℝ) / (Ideal.absNorm b : ℝ)))) /
        (wq K q : ℝ) =
      (lambdaK K * (eulerPhi K q : ℝ) /
          ((rayClassNumberStd K q : ℝ) * (Ideal.absNorm q : ℝ))) * x := by
  have hclass := card_rayClassGroupStd_real (K := K) hfin q hq
  rw [lambdaK_eq_imaginaryQuadratic (K := K) hfin, hclass]
  have hDN : Real.sqrt |(discr K : ℝ)| ≠ 0 := ne_of_gt hD
  have hclassN : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  have hK : (classNumber K : ℝ) ≠ 0 := by exact_mod_cast (classNumber_pos K).ne'
  field_simp

end Geometric

/-! ## 六、公理检查 -/

#print axioms RayClassHeckeMoment.sum_classCountStd_mul_eq
#print axioms RayClassHeckeMoment.idealPartialSum_bound_of_classCountStd
#print axioms RayClassHeckeMoment.tendsto_Pchi_std_of_classCount_bound
#print axioms RayClassHeckeMoment.LK_is_true_limit_std_of_classCount_bound
#print axioms RayClassHeckeMoment.exists_basis_diameter_complexLattice
#print axioms RayClassHeckeMoment.shifted_rayLattice_count_paper_shape
#print axioms RayClassHeckeMoment.card_rayClassGroupStd_real
#print axioms RayClassHeckeMoment.mainTermCoeffStd_eq

/-!
## 七、与后续模块的衔接

### 已无条件的部分

1. **模块 E 的链条在有限群上重建完毕**（第一–四节）：
   `classCountStd` → 按类分组 → 部分和界 → `P_χ` 收敛 → `LK` 是真极限。
   与 `LKConvergence.lean` 的版本相比，这里不再有任何
   `[Fintype (rayClassGroupCorrect K q)]` 假设（`J/P_𝔮` 无限，那个假设不可满足）。
2. **引理 2.1 的几何部分**（第五节）：`Λ = 𝔮𝔟⁻¹` 的平移圆盘计数误差
   已无条件证成论文形状 `C·(√(x/Q)+1)`，常数只依赖 `K`。

### 与 `MCAlphaSet` 的字典

要把第五节的格点计数接到 `classCountStd`（即论文的 `M_C`），需要字典
（设 `𝔟` 与 `𝔮` 互素、`𝔟 ≠ 0`）：

```
α − 1 ∈ 𝔮𝔟⁻¹  ↔  IsOneMod K q α ∧ (α)·𝔟 是整理想。
```

数学上两个方向都归约为「对每个 `p` 比较 `count`」；完整的证明见
`MCDict.mem_rayCoset_iff`。有了它，
`#MCAlphaSet = #(Λ ∩ 平移圆盘)`，再配合 `card_MCAlphaSet_eq`（`#α = M_C·w_𝔮`）、
`card_rayClassGroupStd_final`（主项系数）和第五节，就得到 `classCountStd` 的逐类误差界，
从而 `tendsto_Pchi_std_of_classCount_bound` 的前提成立。

### 注意：`lemma_2_1_pointwise_of_geometric_count` 不能直接用

`Lemma21Final.lemma_2_1_pointwise_of_geometric_count` 的 `hclass` 前提是

```
∀ q ≠ 0, (rayClassNumberCorrect K q : ℝ) = h_K·φ_K(𝔮)·w_𝔮/w_K，
```

而 `rayClassNumberCorrect` 用的是 `J/P_𝔮`；该群无限
（`RayClassStd.infinite_rayClassGroupCorrect`），故左边是 `0`、右边为正，
前提不可满足，定理因此是空洞的。要在标准群上用它，得先把
`pointwise_of_count_bound` / `mainTermCoeff_eq` 换成 `rayClassNumberStd`
（`card_rayClassGroupStd_final` 已无条件给出类数公式）。
-/

end RayClassHeckeMoment
