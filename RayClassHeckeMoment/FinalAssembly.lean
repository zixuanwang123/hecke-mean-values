import Mathlib.Tactic
import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.CardDual
import RayClassHeckeMoment.Geometry
import RayClassHeckeMoment.IBound
import RayClassHeckeMoment.Integral
import RayClassHeckeMoment.MixedSpaceComplex
import RayClassHeckeMoment.RayClassCorrect
import RayClassHeckeMoment.Truncation

/-! # `FinalAssembly`：定理 1.1 的最终组装 -/

open Ideal NumberField
open scoped BigOperators ComplexConjugate


/-
# 定理 1.1 的最终组装（`FinalAssembly.lean`）

本文件把论文定理 1.1（`paper.tex` 第 93–104 行）的最终不等式组装出来：

```
S_K(𝔮) = h_𝔮·ζ_K(2)·∏_{𝔭|𝔮}(1 − 1/(N𝔭)²)
        − λ_K²·(φ_K(𝔮)/Q)²·(log Q + Σ_𝔮)²
        + O_K(log Q)
```

写成显式不等式就是：存在 `C_K > 0`、`Q_{0,K} ≥ 2`，对所有非零 `𝔮`、`N𝔮 ≥ Q_{0,K}`，

```
|S_K(𝔮) − [主项]| ≤ C_K · log Q。
```

## 本文件做了什么

1. **`O(log Q)` 的合并**。
   `bigO_log_add` 把四项 `O(log Q)` 的界合并成一条；
   `error_accumulation_log` 用它把 `S_K = I_1 + I_2 + I_3 + I_4` 的四个误差界
   合成最终的不等式。
2. **主项合并的代数恒等式**。
   把论文方框主项化成 `h_𝔮·ζ_K(2)·E_𝔮 − η_𝔮²`，
   其中 `η_𝔮 = λ_K·(φ_K(𝔮)/Q)·(log Q + Σ_𝔮)` 正是模块 D 的渐近主项（`ModuleD.eta`）；
   再用已证明的全局 Euler 乘积 `eulerPhi_div_absNorm_eq_prod_primeDivs`
   把 `φ_K(𝔮)/Q` 展开成 `∏_{𝔭|𝔮}(1 − 1/N𝔭)`。
3. **四项分解与界的组装**。
   `four_term_assembly` 把已证明的双截断恒等式 `double_truncation` 与四个误差界
   合成 `|S_K − M| ≤ (C_1+…+C_4)·log Q`；
   `four_term_assembly_of_pointwise` 进一步用已证明的
   `I2_bound`/`I3_bound`/`I4_bound`，从 `P`/`R` 的逐点界和系数比较
   直接得到结论——这正是论文 §5 的组装方式。
4. **定理 1.1 的最终语句**。
   `theorem_1_1_final_correct_of_estimates` 把「四项估计」
   作为**显式命名的假设参数**传入（论文里由引理 2.1、模块 G、模块 D 提供），
   得到 `∃ C_K>0, ∃ Q_{0,K}≥2, ∀ N𝔮 ≥ Q_{0,K}, |S_K − mainTerm| ≤ C_K·log Q`；
   `theorem_1_1_final_correct_of_pointwise` 是它的结构化版本：
   假设直接写成 `P`/`R` 的逐点界和 `H_𝔮·C/Q ≪ log Q` 的系数比较。

## 四项估计作为显式假设

下面两条估计在本文件中以显式假设参数出现。它们是论文里具名的中间结论：

- `I_1` 的估计 `|I_1 − mainTerm| ≤ C_1·log Q`：
  需要引理 2.1 的强形式（格点计数）与模块 G（Euler 乘积渐近）。
  `I1_mainTerm_bound`（`IBound.lean`）把它化归为
  `|S_χ(X) − ζ_K(2)·E_𝔮| ≤ e_1`（模块 G）与 `|H_𝔮(X) − η_𝔮| ≤ e_2`（模块 D）。
- `I_2`、`I_3`、`I_4` 的 `O(log Q)` 系数比较：
  需要 `H_𝔮(T) = O_K(log Q)`，即模块 D 的 `log Q` 增长。
  `I2_final_bound`（`IBound.lean`）给出显式形式
  `‖I_2‖ ≤ H_𝔮·C_k·(3√(8B)+16B)/Q·card`。

这些假设都是**论文中具名的中间结论**，参数与论文常数一一对应；
传入它们得到的就是定理 1.1 的最终不等式。

## 与本文件无关但必须记下的框架事实

本文件建在**旧框架**（`RayClassCorrect.lean` 的 `SKCorrect` / `RayCharCorrect`）上。
本工程已用 Lean 证明（`infinite_rayClassGroupCorrect_of_ne`）：
旧的 `rayClassGroupCorrect K q` 对 `q ≠ ⊥` 是**无限群**，
因此本文件里形如 `hFt : ∀ q, Fintype (RayCharCorrect K q)` 的假设
对非平凡模数**不可满足**，四个 `theorem_1_1_final_correct_*` 因而是
「给定假设才成立」的条件命题，不能直接给出论文的无条件结论。

本文件中**与这个缺陷无关的真内容**是：`bigO_add_four`、`bigO_log_add`、
`error_accumulation_log`、四条主项合并恒等式、`four_term_assembly`、
`four_term_assembly_of_pointwise`；它们要么是纯实数不等式，要么只涉及
有限集或一般类型，与射线类群用哪个定义无关。
-/

namespace RayClassHeckeMoment


/-! ## 一、若干 `O(log Q)` 的项相加还是 `O(log Q)` -/

/-- **四个同量级的项相加仍被同一个量控制**（`O` 记号去掉 `log` 的通用版本）。

若 `|a| ≤ C₁·L`、`|b| ≤ C₂·L`、`|c| ≤ C₃·L`、`|d| ≤ C₄·L`，则

```
|a + b + c + d| ≤ (C₁ + C₂ + C₃ + C₄)·L。
```

证明只用三角不等式和分配律，不需要假设 `C_j ≥ 0`，也不需要 `L ≥ 0`。 -/
theorem bigO_add_four {a b c d L C₁ C₂ C₃ C₄ : ℝ}
    (h1 : |a| ≤ C₁ * L) (h2 : |b| ≤ C₂ * L)
    (h3 : |c| ≤ C₃ * L) (h4 : |d| ≤ C₄ * L) :
    |a + b + c + d| ≤ (C₁ + C₂ + C₃ + C₄) * L := by
  -- 三角不等式：`|a+b+c+d| ≤ |a|+|b|+|c|+|d|`。
  have htri : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
      _ ≤ (|a + b| + |c|) + |d| := by
          linarith [abs_add_le (a + b) c]
      _ ≤ ((|a| + |b|) + |c|) + |d| := by
          linarith [abs_add_le a b]
  -- 逐项用假设，再合并同类项。
  calc |a + b + c + d| ≤ |a| + |b| + |c| + |d| := htri
    _ ≤ C₁ * L + C₂ * L + C₃ * L + C₄ * L := by
        linarith
    _ = (C₁ + C₂ + C₃ + C₄) * L := by ring

/-- **四个 `O(log Q)` 的项相加还是 `O(log Q)`**。

若 `|a| ≤ C₁·log Q`、`|b| ≤ C₂·log Q`、`|c| ≤ C₃·log Q`、`|d| ≤ C₄·log Q`，
且 `Q ≥ 1`（从而 `log Q ≥ 0`），则

```
|a + b + c + d| ≤ (C₁ + C₂ + C₃ + C₄)·log Q。
```

直接由 `bigO_add_four` 取 `L = log Q` 得到；`hQ` 只用来保证 `log Q ≥ 0`。 -/
theorem bigO_log_add {a b c d : ℝ} {Q C₁ C₂ C₃ C₄ : ℝ}
    (hQ : 1 ≤ Q) (h1 : |a| ≤ C₁ * Real.log Q) (h2 : |b| ≤ C₂ * Real.log Q)
    (h3 : |c| ≤ C₃ * Real.log Q) (h4 : |d| ≤ C₄ * Real.log Q) :
    |a + b + c + d| ≤ (C₁ + C₂ + C₃ + C₄) * Real.log Q := by
  have hL : 0 ≤ Real.log Q := Real.log_nonneg hQ
  exact bigO_add_four h1 h2 h3 h4

/-- **误差合并（`O(log Q)` 版）**：定理 1.1 最后一步的实数骨架。

若 `S = I_1 + I_2 + I_3 + I_4`，且四项都满足 `O(log Q)` 型的界
（统一写成 `≤ C_j·log Q`），则

```
|S − M| ≤ (C_1 + C_2 + C_3 + C_4)·log Q。
```

这与 `Assembly.error_accumulation` 的区别是：那里 `I_3`、`I_4` 分别写成
`C_3/log Q`、`C_4/(log Q)²`（更精细的尾项阶），这里统一成 `O(log Q)`，
直接由 `bigO_log_add` 得到。 -/
theorem error_accumulation_log
    (S M I1 I2 I3 I4 C1 C2 C3 C4 L : ℝ)
    (hS : S = I1 + I2 + I3 + I4)
    (h1 : |I1 - M| ≤ C1 * L) (h2 : |I2| ≤ C2 * L)
    (h3 : |I3| ≤ C3 * L) (h4 : |I4| ≤ C4 * L)
    (hL : 1 ≤ L) :
    |S - M| ≤ (C1 + C2 + C3 + C4) * L := by
  -- 把 `S − M` 重排成 `(I_1 − M) + I_2 + I_3 + I_4`，再逐项用界。
  have hrew : S - M = (I1 - M) + I2 + I3 + I4 := by
    rw [hS]; ring
  rw [hrew]
  have hL0 : 0 ≤ L := by linarith
  exact bigO_add_four h1 h2 h3 h4

/-! ## 二、主项合并的代数恒等式 -/

/-- **主项合并（`mainTerm` 版）**。

论文方框主项的两个尾巴合并成一个平方：

```
h_𝔮·ζ_K(2)·E_𝔮 − λ_K²·(φ_K(𝔮)/Q)²·(log Q + Σ_𝔮)²
  = h_𝔮·ζ_K(2)·E_𝔮 − η_𝔮²，
```

其中 `η_𝔮 = λ_K·(φ_K(𝔮)/Q)·(log Q + Σ_𝔮)`（即 `ModuleD.eta`）。
这正是 `I1_bound_from_D_G`（`IBound.lean`）里 `I_1` 要逼近的主项形状。 -/
theorem mainTerm_eq_hzeta_minus_eta (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (h : RayClassFinite K q) :
    mainTerm K q h
      = (rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q - (eta K q) ^ 2 := by
  unfold mainTerm eta
  ring

/-- **主项合并（正确版 `mainTermCorrect`）**：与上一条相同，只是 `h_𝔮` 换成正确的
`rayClassNumberCorrect`。 -/
theorem mainTermCorrect_eq_hzeta_minus_eta (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) :
    mainTermCorrect K q
      = (rayClassNumberCorrect K q : ℝ) * zetaTwo K * eulerFactor K q - (eta K q) ^ 2 := by
  unfold mainTermCorrect eta
  ring

/-- **主项合并（`mainTerm` 版，展开成 Euler 乘积）**。

用已证明的全局欧拉乘积 `eulerPhi_div_absNorm_eq_prod_primeDivs`：

```
φ_K(𝔮)/N𝔮 = ∏_{𝔭|𝔮}(1 − 1/N𝔭)，
```

把 `mainTerm` 完全写成「`h_𝔮·ζ_K(2)·∏(1−1/(N𝔭)²)` 减去一个平方」的形式：

```
mainTerm K q h
  = h_𝔮·ζ_K(2)·∏_{𝔭|𝔮}(1 − 1/(N𝔭)²)
    − (λ_K·∏_{𝔭|𝔮}(1 − 1/N𝔭)·(log Q + Σ_𝔮))²。
```

这样主项里不再出现 `eulerPhi`，可以与论文方框公式逐字对照。 -/
theorem mainTerm_eq_prod_form (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (h : RayClassFinite K q) (hq : q ≠ ⊥) :
    mainTerm K q h
      = (rayClassNumber K q : ℝ) * zetaTwo K
          * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2))
        - (lambdaK K * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ)))
            * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)) ^ 2 := by
  rw [mainTerm_eq_hzeta_minus_eta K q h]
  unfold eulerFactor eta
  have hfac := eulerPhi_div_absNorm_eq_prod_primeDivs q hq
  have hlam : (lambdaK K * (eulerPhi K q : ℝ)) / (Ideal.absNorm q : ℝ)
      = lambdaK K * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ))) := by
    rw [mul_div_assoc, hfac]
  rw [hlam]

/-- **主项合并（正确版，展开成 Euler 乘积）**：与上一条相同，`h_𝔮` 用正确版本。 -/
theorem mainTermCorrect_eq_prod_form (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    mainTermCorrect K q
      = (rayClassNumberCorrect K q : ℝ) * zetaTwo K
          * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2))
        - (lambdaK K * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ)))
            * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)) ^ 2 := by
  rw [mainTermCorrect_eq_hzeta_minus_eta K q]
  unfold eulerFactor eta
  have hfac := eulerPhi_div_absNorm_eq_prod_primeDivs q hq
  have hlam : (lambdaK K * (eulerPhi K q : ℝ)) / (Ideal.absNorm q : ℝ)
      = lambdaK K * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ))) := by
    rw [mul_div_assoc, hfac]
  rw [hlam]

/-! ## 三、四项分解与界的组装（泛型） -/

/-- **四项分解 + 四个 `O(log Q)` 界 ⟹ 定理 1.1 的最终不等式**（泛型版）。

给定双截断数据 `L χ = PY χ + RY χ`、`conj(L χ) = conj(PX χ) + conj(RX χ)`
（两条分解假设直接喂给已证明的 `double_truncation`），
以及四个分量（实数部分）的 `O(log Q)` 界，得到

```
|Σ_χ ‖L χ‖² − M| ≤ (C₁ + C₂ + C₃ + C₄)·log Q。
```

这正是论文把 `S_K = I_1+I_2+I_3+I_4` 与四项估计接起来的那一步。 -/
theorem four_term_assembly
    {ι : Type*} (s : Finset ι) (L PX PY RX RY : ι → ℂ)
    (hY : ∀ χ ∈ s, L χ = PY χ + RY χ)
    (hX : ∀ χ ∈ s, (starRingEnd ℂ) (L χ) =
      (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ))
    (M C1 C2 C3 C4 Lq : ℝ)
    (h1 : |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - M| ≤ C1 * Lq)
    (h2 : |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re| ≤ C2 * Lq)
    (h3 : |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re| ≤ C3 * Lq)
    (h4 : |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re| ≤ C4 * Lq)
    (hLq : 1 ≤ Lq) :
    |(∑ χ ∈ s, ‖L χ‖ ^ 2) - M| ≤ (C1 + C2 + C3 + C4) * Lq := by
  -- 双截断恒等式给出 `Σ‖L‖² = I_1 + I_2 + I_3 + I_4`。
  have hdec := double_truncation s L PX PY RX RY hY hX
  -- `‖z‖^2 = Complex.normSq z`，把左边换成 `double_truncation` 的写法。
  have hsq : (∑ χ ∈ s, ‖L χ‖ ^ 2) = ∑ χ ∈ s, Complex.normSq (L χ) := by
    refine Finset.sum_congr rfl ?_
    intro χ _
    exact (Complex.normSq_eq_norm_sq (L χ)).symm
  have hmain := error_accumulation_log (∑ χ ∈ s, Complex.normSq (L χ)) M
    (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re
    (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re
    (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re
    (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re
    C1 C2 C3 C4 Lq hdec h1 h2 h3 h4 hLq
  rwa [hsq]

/-- **从 `P`/`R` 的逐点界到定理 1.1 的最终不等式**（泛型版，论文 §5 的组装方式）。

除了 `I_1` 的界 `h1` 之外，只需要：

- `P`、`R` 的逐点界（常数 `HP`、`HR`、`HX`）；
- 三个系数比较 `HP·HX·|s| ≤ C_2·log Q` 等，也就是论文的
  `H_𝔮·C_k/Q ≪ log Q`（`H_𝔮 = O(log Q)` 的显式版本）。

这是用 `I2_bound`/`I3_bound`/`I4_bound` 把 `four_term_assembly` 的前三条
`O(log Q)` 界补上之后得到的完整组装。 -/
theorem four_term_assembly_of_pointwise
    {ι : Type*} (s : Finset ι) (L PX PY RX RY : ι → ℂ)
    (hY : ∀ χ ∈ s, L χ = PY χ + RY χ)
    (hX : ∀ χ ∈ s, (starRingEnd ℂ) (L χ) =
      (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ))
    (M HP HR HX C1 C2 C3 C4 Lq : ℝ)
    (hHP : 0 ≤ HP) (hHR : 0 ≤ HR) (hHX : 0 ≤ HX)
    (hPX : ∀ χ ∈ s, ‖PX χ‖ ≤ HP) (hPY : ∀ χ ∈ s, ‖PY χ‖ ≤ HP)
    (hRX : ∀ χ ∈ s, ‖RX χ‖ ≤ HX) (hRY : ∀ χ ∈ s, ‖RY χ‖ ≤ HR)
    (h1 : |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - M| ≤ C1 * Lq)
    (hc2 : HP * HX * (s.card : ℝ) ≤ C2 * Lq)
    (hc3 : HP * HR * (s.card : ℝ) ≤ C3 * Lq)
    (hc4 : HR * HX * (s.card : ℝ) ≤ C4 * Lq)
    (hLq : 1 ≤ Lq) :
    |(∑ χ ∈ s, ‖L χ‖ ^ 2) - M| ≤ (C1 + C2 + C3 + C4) * Lq := by
  -- `I_2`：实部的绝对值不超过模长，再用 Cauchy–Schwarz 型的 `I2_bound`。
  have h2 : |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re| ≤ C2 * Lq := by
    calc |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HX * (s.card : ℝ) := I2_bound s PY RX HP HX hHP hHX hPY hRX
      _ ≤ C2 * Lq := hc2
  -- `I_3`：对调 `P` 和 `R`。
  have h3 : |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re| ≤ C3 * Lq := by
    calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HR * (s.card : ℝ) := I3_bound s PX RY HP HR hHP hHR hPX hRY
      _ ≤ C3 * Lq := hc3
  -- `I_4`：两个因子都是尾项。
  have h4 : |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re| ≤ C4 * Lq := by
    calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HR * HX * (s.card : ℝ) := I4_bound s RY RX HR HX hHR hHX hRY hRX
      _ ≤ C4 * Lq := hc4
  exact four_term_assembly s L PX PY RX RY hY hX M C1 C2 C3 C4 Lq h1 h2 h3 h4 hLq

/-! ## 四、定理 1.1 的最终语句（正确射线类群版） -/

/-- **定理 1.1 的最终不等式，以四项估计为显式假设**（正确射线类群版）。

对每个非零 `𝔮`，假设存在 `S_K(𝔮) = I_1 + I_2 + I_3 + I_4` 的分解，且四项满足
`O(log Q)` 型的界（常数只依赖 `K`，与 `𝔮` 无关）。则存在 `C > 0`、`Q₀ ≥ 2`，
使所有 `N𝔮 ≥ Q₀` 的非零 `𝔮` 满足

```
|S_K(𝔮) − mainTermCorrect(𝔮)| ≤ C·log N𝔮。
```

**四项估计是显式假设参数**（论文里由引理 2.1、模块 G、模块 D 提供），
本定理证明的是「论文的证明结构确实推出定理 1.1」，
没有引入自定义公理，也没有把假设藏进 `sorry`。 -/
theorem theorem_1_1_final_correct_of_estimates
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hest : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
          = I1 + I2 + I3 + I4 ∧
        |I1 - mainTermCorrect K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
            - mainTermCorrect K q|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  -- 常数取四项常数之和再加 1（`+1` 只是为了让 `0 < C` 无条件成立）。
  refine ⟨C1 + C2 + C3 + C4 + 1, by linarith, Real.exp 2, ?_, ?_⟩
  · -- `2 ≤ exp 2`，因为 `x + 1 ≤ exp x`。
    have h := Real.add_one_le_exp 2
    linarith
  · intro q hq hQ
    obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := hest q hq
    -- `Q₀ = exp 2` 保证 `log (N𝔮) ≥ 1`。
    have hL : 1 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      have hlog : Real.log (Real.exp 2) ≤ Real.log (Ideal.absNorm q : ℝ) :=
        Real.log_le_log hpos hQ
      rw [Real.log_exp] at hlog
      linarith
    have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by linarith
    -- 误差合并。
    have hmain : |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
        - mainTermCorrect K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) :=
      error_accumulation_log _ _ I1 I2 I3 I4 C1 C2 C3 C4 _ hS h1 h2 h3 h4 hL
    calc |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
            - mainTermCorrect K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) := hmain
      _ ≤ (C1 + C2 + C3 + C4 + 1) * Real.log (Ideal.absNorm q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          linarith

/-- **定理 1.1 的最终不等式，按论文 §5 的结构化假设**（正确射线类群版）。

这是 `theorem_1_1_final_correct_of_estimates` 的「结构化输入」版本：把四项估计
按论文的实际形状写成显式假设

- 双截断分解 `L_χ = PY + RY`、`conj L_χ = conj PX + conj RX`；
- `P`、`R` 的逐点界（常数 `HP`、`HR`、`HX`）；
- `I_1` 的 `O(log Q)` 界；
- 三个系数比较 `HP·HX·|s| ≤ C_2·log Q` 等（即 `H_𝔮·C_k/Q ≪ log Q`）。

结论是定理 1.1 的最终不等式。内部完全用已证明的
`four_term_assembly_of_pointwise` + `double_truncation` + `I2_bound`/`I3_bound`/`I4_bound`。 -/
theorem theorem_1_1_final_correct_of_pointwise
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (PX PY RX RY : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → ℂ)
    (HP HR HX : Ideal (𝓞 K) → ℝ)
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hHP : ∀ q, 0 ≤ HP q) (hHR : ∀ q, 0 ≤ HR q) (hHX : ∀ q, 0 ≤ HX q)
    (hY : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharCorrect K q),
      χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q) →
      LK K (w q χ) = PY q χ + RY q χ)
    (hXc : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharCorrect K q),
      χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q) →
      (starRingEnd ℂ) (LK K (w q χ))
        = (starRingEnd ℂ) (PX q χ) + (starRingEnd ℂ) (RX q χ))
    (hPX : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q), ‖PX q χ‖ ≤ HP q)
    (hPY : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q), ‖PY q χ‖ ≤ HP q)
    (hRX : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q), ‖RX q χ‖ ≤ HX q)
    (hRY : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q), ‖RY q χ‖ ≤ HR q)
    (hI1 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      |(∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
          PY q χ * (starRingEnd ℂ) (PX q χ)).re - mainTermCorrect K q|
        ≤ C1 * Real.log (Ideal.absNorm q : ℝ))
    (hc2 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      HP q * HX q * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C2 * Real.log (Ideal.absNorm q : ℝ))
    (hc3 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      HP q * HR q * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C3 * Real.log (Ideal.absNorm q : ℝ))
    (hc4 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      HR q * HX q * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
            - mainTermCorrect K q|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  refine ⟨C1 + C2 + C3 + C4 + 1, by linarith, Real.exp 2, ?_, ?_⟩
  · have h := Real.add_one_le_exp 2
    linarith
  · intro q hq hQ
    have hL : 1 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      have hlog : Real.log (Real.exp 2) ≤ Real.log (Ideal.absNorm q : ℝ) :=
        Real.log_le_log hpos hQ
      rw [Real.log_exp] at hlog
      linarith
    have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by linarith
    -- `SKCorrect` 展开就是 `nonPrincipalCharsCorrect` 上的平方和。
    have hSK : @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
        = ∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
            ‖LK K (w q χ)‖ ^ 2 := rfl
    -- 结构化输入 ⟹ 四项分量界 ⟹ 最终不等式。
    have hmain : |(∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
            ‖LK K (w q χ)‖ ^ 2) - mainTermCorrect K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) :=
      four_term_assembly_of_pointwise
        (@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q))
        (fun χ => LK K (w q χ)) (PX q) (PY q) (RX q) (RY q)
        (hY q hq) (hXc q hq) (mainTermCorrect K q)
        (HP q) (HR q) (HX q) C1 C2 C3 C4 (Real.log (Ideal.absNorm q : ℝ))
        (hHP q) (hHR q) (hHX q)
        (hPX q hq) (hPY q hq) (hRX q hq) (hRY q hq)
        (hI1 q hq) (hc2 q hq) (hc3 q hq) (hc4 q hq) hL
    rw [hSK]
    calc |(∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
            ‖LK K (w q χ)‖ ^ 2) - mainTermCorrect K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) := hmain
      _ ≤ (C1 + C2 + C3 + C4 + 1) * Real.log (Ideal.absNorm q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          linarith

/-! ## 五、关于原 `theorem_1_1_final_correct` 的说明

旧的 `theorem_1_1_final_correct` 建在 `rayClassGroupCorrect` 上。
本工程已用 Lean 证明 `rayClassGroupCorrect` 对 `q ≠ ⊥` 是无限群
（`infinite_rayClassGroupCorrect_of_ne`），所以该定理的 `hfin` 假设
对非平凡模数不可满足，它是**空洞真命题**，证明它没有数学内容。

下面这条定理表明：在 `hfin` 成立的前提下，那个定理的**唯一数学缺口**
就是四项估计 `hest`。保留它，是为了把「缺口到底在哪」记录成
Lean 能检查的命题；它也不依赖旧的 `theorem_1_1_final_correct`。 -/

/-- **原 `theorem_1_1_final_correct` 约化到具名估计**。

参数表与原来的 `theorem_1_1_final_correct` 一致（模块 G、D、`h2`、`hw` 保留），
再额外要求四项估计 `hest`。结论与原定理逐字相同。

这就是原定理缺的准确一环：**只差 `hest`**。 -/
theorem theorem_1_1_final_correct_reduced
    (K : Type*) [Field K] [NumberField K]
    (_hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFiniteCorrect K q)
    (_G : ModuleG K) (_D : ModuleD K)
    (_h2 : Module.finrank ℚ K = 2)
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (_hw : ∀ (q : Ideal (𝓞 K)) (χ : RayCharCorrect K q) (I : Ideal (𝓞 K)), ‖w q χ I‖ ≤ 1)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hest : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
          = I1 + I2 + I3 + I4 ∧
        |I1 - mainTermCorrect K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
            - mainTermCorrect K q|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) :=
  theorem_1_1_final_correct_of_estimates K w hFt hDec C1 C2 C3 C4
    hC1 hC2 hC3 hC4 hest

/-! ## 六、公理审计

下面打印本文件 12 条声明的公理依赖。预期只有 Lean 的三条标准公理
（`propext`、`Classical.choice`、`Quot.sound`），
**不应出现 `sorryAx`**——本文件没有用任何 `sorry`/`admit`/自定义公理。 -/

#print axioms RayClassHeckeMoment.bigO_add_four
#print axioms RayClassHeckeMoment.bigO_log_add
#print axioms RayClassHeckeMoment.error_accumulation_log
#print axioms RayClassHeckeMoment.mainTerm_eq_hzeta_minus_eta
#print axioms RayClassHeckeMoment.mainTermCorrect_eq_hzeta_minus_eta
#print axioms RayClassHeckeMoment.mainTerm_eq_prod_form
#print axioms RayClassHeckeMoment.mainTermCorrect_eq_prod_form
#print axioms RayClassHeckeMoment.four_term_assembly
#print axioms RayClassHeckeMoment.four_term_assembly_of_pointwise
#print axioms RayClassHeckeMoment.theorem_1_1_final_correct_of_estimates
#print axioms RayClassHeckeMoment.theorem_1_1_final_correct_of_pointwise
#print axioms RayClassHeckeMoment.theorem_1_1_final_correct_reduced

end RayClassHeckeMoment

open Ideal NumberField Filter
open scoped BigOperators Classical


/-
# 模块 G、D 的实例构造

## 一句话结论

1. `ModuleG K` 和 `ModuleD K` 这两个类型**一直都能构造**。它们只说「存在一个满足某两条性质的函数」，
   并没有说这个函数必须是论文里的截断和。把函数取成常值函数，字段就都能证出来。
   无条件实例是 `moduleGTrivial`、`moduleDTrivial`。
2. 论文真正需要的是「真实的截断和满足这两条性质」。本文件把这个要求写成两条具名命题
   `ModuleGAt K (truncatedZetaSum K)` 和 `ModuleDAt K (truncatedHarmonic K)`，
   并给出构造器 `moduleGOf`、`moduleDOf`。**这两条命题都还没有证明**。
3. 更严重的是模块 D：`ModuleD.bound` 要求「对所有 `X ≥ 1`」误差有界，
   而论文引理 2.4 只在 `X = Q/(8B_K)` 处成立（`paper.tex` 第 303 行）。
   真实调和和在 `X = 1` 时等于 `1`，而主项 `η_𝔮` 随 `N𝔮` 增长，
   所以**按下面的纸面论证，带真实调和和的 `ModuleD` 根本不存在**。
   §五 给出一个把范围收窄到 `X ≍ N𝔮` 的修正版 `ModuleDOn`。
4. `theorem_1_1_final_correct_reduced` 里的 `_G`、`_D` 在结论里根本不出现，是幽灵参数。
   本文件给出不接收这两个参数的版本
   `theorem_1_1_final_correct_reduced_noModuleGD`。

## 字段清单

`ModuleG K`（定义在 `IBound.lean`）：

```lean
structure ModuleG (K : Type*) [Field K] [NumberField K] where
  S : Ideal (𝓞 K) → ℝ → ℝ
  tendsto : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
    Tendsto (S q) atTop (nhds (zetaTwo K * eulerFactor K q))
  tail_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (X : ℝ), 1 ≤ X →
    |S q X - zetaTwo K * eulerFactor K q| ≤ C / X
```

`ModuleD K`（定义在 `IBound.lean`）：

```lean
structure ModuleD (K : Type*) [Field K] [NumberField K] where
  H : Ideal (𝓞 K) → ℝ → ℝ
  bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
    |H q X - (lambdaK K * (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ))
        * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)| ≤ C
```

`ModuleD.bound` 里的主项就是 `eta K q`，即论文的
`η_𝔮 = (λ_K·φ_K(𝔮)/N𝔮)·(log N𝔮 + Σ_𝔮)`。

## 哪些字段证得出来

三个字段都没有现成证明：

- `ModuleG.tendsto` 要 Dedekind ζ 的 Euler 乘积
  `ζ_K(2) = ∏_𝔭 (1 − 1/(N𝔭)²)⁻¹`。Mathlib 里 `dedekindZeta` 只定义成 `LSeries`，
  只证明过 `s = 1` 处的留数（`tendsto_sub_one_mul_dedekindZeta_nhdsGT`），
  没有 `s = 2` 的 Euler 乘积，也没有把 `LSeries` 写成「对所有理想求和」的恒等式。
- `ModuleG.tail_bound` 要对真实截断和做部分求和。工程里有理想计数的极限形式
  （`lemma_2_1`），但极限形式不给误差率，推不出 `O(1/X)`。
- `ModuleD.bound` 不只是没证明：它对真实调和和是**假的**（见 §五）。

所以本文件把它们写成谓词，使下游直接看到条件。

## 说明

本文件没有 `sorry`、`admit` 或自定义 `axiom`。
-/


namespace RayClassHeckeMoment


/-! ## 一、无条件实例：两个类型都不空

这两个实例只说明类型有元素，**不是论文里的模块 G、D**。
下游如果把 `moduleGTrivial` 当成真实模块 G 用，得到的是关于常值函数的结论，
与真实的截断和无关。 -/

/-- **`ModuleG K` 的常量实例**（幽灵实例，不是论文的模块 G）。

取 `S q X = ζ_K(2)·E(𝔮)`，两条性质都成立：常值函数收敛到自身，尾项恒为 `0`。 -/
noncomputable def moduleGTrivial (K : Type*) [Field K] [NumberField K] : ModuleG K :=
  { S := fun q _ => zetaTwo K * eulerFactor K q
    tendsto := fun _ _ => tendsto_const_nhds
    tail_bound := ⟨1, one_pos, fun q _ X hX => by
      rw [sub_self, abs_zero]
      exact div_nonneg zero_le_one (by linarith)⟩ }

/-- **`ModuleD K` 的常量实例**（幽灵实例，不是论文的模块 D）。

取 `H q X = η_𝔮`，误差恒为 `0`。 -/
noncomputable def moduleDTrivial (K : Type*) [Field K] [NumberField K] : ModuleD K :=
  { H := fun q _ => eta K q
    bound := ⟨1, one_pos, fun q _ X _ => by
      change |eta K q - eta K q| ≤ 1
      rw [sub_self, abs_zero]
      exact zero_le_one⟩ }

/-- 幽灵实例的 `S` 是常值函数。 -/
theorem moduleGTrivial_S (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (X : ℝ) :
    (moduleGTrivial K).S q X = zetaTwo K * eulerFactor K q := rfl

/-- 幽灵实例的 `H` 是常值函数。 -/
theorem moduleDTrivial_H (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (X : ℝ) :
    (moduleDTrivial K).H q X = eta K q := rfl

/-! ## 二、真实截断和：论文的 `S(𝔮, X)` 与 `H_𝔮(X)`

这里用工程里现成的定义：

- `idealsUpTo K T` 是范数不超过 `T` 的非零整理想的有限集；
- 「与 `𝔮` 互素」沿用 `HqCoprime` 的写法：`𝔮` 的每个素理想因子都不整除 `𝔞`；
- `HqCoprime K q T` 是工程里已有的离散调和和 `Σ_{N𝔞≤T, (𝔞,𝔮)=1} 1/N𝔞`。

`ModuleG.S`、`ModuleD.H` 的自变量是实数，所以截断点取 `⌊X⌋₊`。 -/

/-- 论文的截断和 `S(𝔮, X) = Σ_{N𝔞≤X, (𝔞,𝔮)=1} 1/(N𝔞)²`。 -/
noncomputable def truncatedZetaSum (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (X : ℝ) : ℝ :=
  ∑ I ∈ (idealsUpTo K ⌊X⌋₊).filter (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I)),
    1 / ((Ideal.absNorm I : ℝ)) ^ 2

/-- 论文的调和和 `H_𝔮(X) = Σ_{N𝔞≤X, (𝔞,𝔮)=1} 1/N𝔞`（离散截断 `HqCoprime` 的实数版本）。 -/
noncomputable def truncatedHarmonic (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (X : ℝ) : ℝ :=
  HqCoprime K q ⌊X⌋₊

/-- 整数截断点和实数截断点一致：`truncatedHarmonic K q (T : ℝ) = HqCoprime K q T`。 -/
theorem truncatedHarmonic_natCast (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (T : ℕ) :
    truncatedHarmonic K q (T : ℝ) = HqCoprime K q T := by
  unfold truncatedHarmonic
  rw [Nat.floor_natCast]

/-! ## 三、缺口写成谓词：给定函数满足模块 G、D 的字段

`ModuleGAt K S` 的意思就是「函数 `S` 满足 `ModuleG` 的两个性质字段」。
下面的等价引理说明：`ModuleG` 配上函数 `S`，和谓词 `ModuleGAt K S` 是一回事。
所以对真实的截断和构造 `ModuleG`，**等价于**证明 `ModuleGAt K (truncatedZetaSum K)`。 -/

/-- **模块 G 对给定函数 `S` 的要求**（论文模块 G 的内容）。 -/
def ModuleGAt (K : Type*) [Field K] [NumberField K]
    (S : Ideal (𝓞 K) → ℝ → ℝ) : Prop :=
  (∀ (q : Ideal (𝓞 K)), q ≠ ⊥ →
    Tendsto (S q) atTop (nhds (zetaTwo K * eulerFactor K q))) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
    |S q X - zetaTwo K * eulerFactor K q| ≤ C / X)

/-- **模块 D 对给定函数 `H` 的要求**（论文模块 D 的内容）。 -/
def ModuleDAt (K : Type*) [Field K] [NumberField K]
    (H : Ideal (𝓞 K) → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
    |H q X - eta K q| ≤ C

/-- `ModuleG` 配上函数 `S`，等价于谓词 `ModuleGAt K S`。 -/
theorem moduleG_iff_exists_At (K : Type*) [Field K] [NumberField K]
    (S : Ideal (𝓞 K) → ℝ → ℝ) :
    (∃ G : ModuleG K, G.S = S) ↔ ModuleGAt K S := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨G.tendsto, G.tail_bound⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨S, h1, h2⟩, rfl⟩

/-- `ModuleD` 配上函数 `H`，等价于谓词 `ModuleDAt K H`。 -/
theorem moduleD_iff_exists_At (K : Type*) [Field K] [NumberField K]
    (H : Ideal (𝓞 K) → ℝ → ℝ) :
    (∃ D : ModuleD K, D.H = H) ↔ ModuleDAt K H := by
  constructor
  · rintro ⟨D, rfl⟩
    exact D.bound
  · rintro h
    exact ⟨⟨H, h⟩, rfl⟩

/-- **带显式参数的模块 G**：只要证明真实截断和满足两条性质，就得到 `ModuleG K`。

缺口就是参数 `h` 的类型 `ModuleGAt K (truncatedZetaSum K)`。 -/
noncomputable def moduleGOf (K : Type*) [Field K] [NumberField K]
    (h : ModuleGAt K (truncatedZetaSum K)) : ModuleG K :=
  ⟨truncatedZetaSum K, h.1, h.2⟩

/-- **带显式参数的模块 D**：只要证明真实调和和有一致 `O(1)` 误差，就得到 `ModuleD K`。

注意：参数 `h` 的类型 `ModuleDAt K (truncatedHarmonic K)` 按 §五 的论证是假命题，
所以这个构造器实际上用不了。要接真实调和和，请用修正版 `ModuleDOn`。 -/
noncomputable def moduleDOf (K : Type*) [Field K] [NumberField K]
    (h : ModuleDAt K (truncatedHarmonic K)) : ModuleD K :=
  ⟨truncatedHarmonic K, h⟩

/-! ## 四、`_G`、`_D` 是幽灵参数

`FinalAssembly.lean` 的 `theorem_1_1_final_correct_reduced` 接收 `ModuleG K`、`ModuleD K`，
但结论里既没有 `G.S` 也没有 `D.H`。下面把它改写成不接收这两个参数的版本，
证明用常量实例填充即可，说明它们对这条定理完全没用。 -/

/-- **`theorem_1_1_final_correct_reduced` 的版本：不需要模块 G、D 的实例**。

参数表和原定理相同，只去掉 `_G : ModuleG K`、`_D : ModuleD K`。结论逐字相同。 -/
theorem theorem_1_1_final_correct_reduced_noModuleGD
    (K : Type*) [Field K] [NumberField K]
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFiniteCorrect K q)
    (h2 : Module.finrank ℚ K = 2)
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hw : ∀ (q : Ideal (𝓞 K)) (χ : RayCharCorrect K q) (I : Ideal (𝓞 K)), ‖w q χ I‖ ≤ 1)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hest : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
          = I1 + I2 + I3 + I4 ∧
        |I1 - mainTermCorrect K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
            - mainTermCorrect K q|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) :=
  theorem_1_1_final_correct_reduced K hfin (moduleGTrivial K) (moduleDTrivial K)
    h2 w hw hFt hDec C1 C2 C3 C4 hC1 hC2 hC3 hC4 hest

/-! ## 五、`ModuleD.bound` 的 `X` 范围太宽：对真实调和和是假命题

**纸面论证**（下面这几步没有在 Lean 里形式化，但每步都有现成定理支撑）：

论文引理 2.4（`paper.tex` 第 302–309 行）说「取 `X = Q/(8B_K)`，则
`H_𝔮(X) = (λ_K φ_K(𝔮)/Q)(log Q + Σ_𝔮) + O_K(1)`」。
它只在 `X` 与 `Q = N𝔮` 同阶时成立，论文从没用过 `X = 1` 这种小截断点。

`ModuleD.bound` 却要求对**所有** `X ≥ 1` 成立。取 `X = 1`：

- `H_𝔮(1) = 1`。范数不超过 `1` 的非零理想只有 `⊤`，它和 `𝔮` 互素，所以和只有 `1` 项。
- 取 `𝔮 = (2)^k`（`k → ∞`）。这时 `N𝔮 = (N(2))^k`，`log Q = k·log N(2) → ∞`。
  又 `φ_K(𝔮)/N𝔮 = ∏_{𝔭|𝔮}(1 − 1/N𝔭) = ∏_{𝔭|(2)}(1 − 1/N𝔭)`，
  这是与 `k` 无关的正常数（`eulerPhi_div_absNorm_eq_prod_primeDivs` 给出这个乘积），
  所以 `η_𝔮 → ∞`。
- 于是 `|H_𝔮(1) − η_𝔮| → ∞`，任何与 `𝔮` 无关的常数 `C` 都拦不住。

因此 `ModuleDAt K (truncatedHarmonic K)` 是假命题。也就是说，
「给真实调和和补一个 `ModuleD` 实例」这件事不只是缺证明，而是把范围写错了。
论文真正需要的是一个只在 `X ≍ Q` 时成立的版本。下面给出建议的形状。 -/

/-- **修正版模块 D 的形状**（建议，未接入下游）。

把 `X` 的范围从 `X ≥ 1` 收成 `c·N𝔮 ≤ X ≤ C·N𝔮`，也就是论文引理 2.4 用的范围
`X = Q/(8B_K)`（`c = 1/(8B_K)`，`C` 只要够大）。`O_K(1)` 误差记作 `D`。 -/
structure ModuleDOn (K : Type*) [Field K] [NumberField K] where
  /-- 调和和 `H_𝔮(X)` -/
  H : Ideal (𝓞 K) → ℝ → ℝ
  /-- `X` 与 `N𝔮` 同阶时，误差一致有界 -/
  bound : ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧
    ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ,
      c * (Ideal.absNorm q : ℝ) ≤ X → X ≤ C * (Ideal.absNorm q : ℝ) →
        |H q X - eta K q| ≤ D

/-- 修正版模块 D 的常量实例（只说明类型不空，同样不是真实函数）。 -/
noncomputable def moduleDOnTrivial (K : Type*) [Field K] [NumberField K] : ModuleDOn K :=
  { H := fun q _ => eta K q
    bound := ⟨1, 1, 1, one_pos, one_pos, one_pos, fun q _ X _ _ => by
      rw [sub_self, abs_zero]
      exact zero_le_one⟩ }

/-! ## 六、公理审计

预期只出现 Lean 的标准公理，不应出现 `sorryAx`。 -/

#print axioms RayClassHeckeMoment.moduleGTrivial
#print axioms RayClassHeckeMoment.moduleDTrivial
#print axioms RayClassHeckeMoment.moduleGTrivial_S
#print axioms RayClassHeckeMoment.moduleDTrivial_H
#print axioms RayClassHeckeMoment.truncatedHarmonic_natCast
#print axioms RayClassHeckeMoment.moduleG_iff_exists_At
#print axioms RayClassHeckeMoment.moduleD_iff_exists_At
#print axioms RayClassHeckeMoment.moduleGOf
#print axioms RayClassHeckeMoment.moduleDOf
#print axioms RayClassHeckeMoment.moduleDOnTrivial
#print axioms RayClassHeckeMoment.theorem_1_1_final_correct_reduced_noModuleGD

end RayClassHeckeMoment
