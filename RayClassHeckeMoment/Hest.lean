import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.FinalAssembly
import RayClassHeckeMoment.IBound
import RayClassHeckeMoment.MainTerm
import RayClassHeckeMoment.RayClassCorrect
import RayClassHeckeMoment.Truncation

/-! # `Hest`：把假设 `hest` 接到引理 2.1 的计数级数据上 -/
open Ideal NumberField
open scoped BigOperators ComplexConjugate


/-
# 把大假设 `hest` 拆成更小的缺口

`FinalAssembly.lean` 里的最终定理 `theorem_1_1_final_correct_of_estimates`
用一个**大假设** `hest` 作为输入：

```
∀ q ≠ ⊥, ∃ I1 I2 I3 I4,
  S_K(𝔮) = I1 + I2 + I3 + I4 ∧
  |I1 − mainTerm| ≤ C1·log Q ∧ |I2| ≤ C2·log Q ∧
  |I3| ≤ C3·log Q ∧ |I4| ≤ C4·log Q。
```

它把「四项分解」和「四个估计」全部打包进一个存在量词，看不出论文的哪一步对应
哪个假设。本文件把这个大假设拆开，逐项接到工程里已经证明的零件上。

## 拆成了什么

1. **第一项（`S_K = I1+I2+I3+I4`）变成定理。**
   见 `SK_eq_four_terms` 和 `SK_exists_four_terms`：只要给出两个截断点的分解
   （式 (4.2) 的输入），四项分解就是 `double_truncation` 的直接推论，
   不需要任何新假设。

2. **`I1` 接到对角化 + δ 抵消上。**
   - `I1_diagonalized`：若 `PX`、`PY` 是逐类调和和 `uX`、`uY` 的特征变换，
     则由 `diagonalization_generic`，
     `I1 = h_𝔮·Σ_C uX·uY − (Σ_C uX)(Σ_C uY)`。
   - `I1_reduced_to_diagonal`：再代入 `uY = uX + δ + e`，
     由 `I1_delta_cancels` 得
     `I1 = h_𝔮·Σ_C uX² − (Σ_C uX)² + (误差项)`。
   - `eta_eq_prod_form`：用 `eulerPhi_div_absNorm_eq_prod_primeDivs`
     把 `η_𝔮` 里的 `φ_K(𝔮)/Q` 换成 `∏_{𝔭|𝔮}(1 − 1/N𝔭)`，
     于是 `mainTermCorrect` 与论文方框公式逐字对齐。
   - `I1_mainTerm_comparison`：用 `mainTermCorrect_eq_hzeta_minus_eta`
     与 `I1_mainTerm_bound`，把上面的式子与 `mainTermCorrect` 比较，
     误差是「模块 G 的误差 + 模块 D 的误差 + δ 抵消后的误差项」。
   - `error_term_bound`：δ 抵消后误差项的显式界。

3. **`I2`、`I3`、`I4` 接到 `I2_final_bound`、`I3_bound`、`I4_bound` 上。**
   见 `I234_bounds` 和 `I2_bound_final_form`。

4. **`hest` 本身变成定理**（`hest_of_data`）。
   `hest_of_data` 的结论和 `FinalAssembly` 里的 `hest` 逐字相同，
   证明只用第 1–3 条的零件和四条系数比较。也就是说：
   **`hest` 不再是假设，而是 `h21` 与系数比较的推论。**

5. **最终定理 `theorem_1_1_from_lemma21`。**
   输入的 `h21` 是一个逐模数打包的假设（`HestData`），它的字段分别对应
   - 论文 §4 的双截断分解（`hY`、`hXc`）；
   - 引理 2.1 的**逐点误差形式**（`hdelta`、`he`：每类的调和和
     `uY_C = uX_C + δ + e_C`，误差 `|e_C| ≤ ε`）；
   - 模块 G、D（`hG`、`hD`、`hKb`）；
   - `P`、`R` 的逐点界（`hPXb` 等）。

   再由四个显式的系数比较 `hc1`–`hc4`（论文里写成 `O_K(log Q)` 的常数比较）
   得到定理 1.1 的最终不等式。证明只有一步：
   `hest_of_data` 把 `h21` 变成 `hest`，再接已证明的
   `theorem_1_1_final_correct_of_estimates`。

## 与原来 `hest` 相比多出的一项假设

原来 `hest` 的定理只要求 `Fintype (RayCharCorrect K q)`，本文件额外要求
`hFtG : ∀ q, Fintype (rayClassGroupCorrect K q)`。原因是 `I1` 的对角化
（`diagonalization_generic`）要在**射线类群**上求和，需要群本身的有限性。
这正对应论文的 `h_𝔮 = |Cl_𝔮| < ∞`；工程里早已把它命名为
`RayClassFiniteCorrect`（`RayClassCorrect.lean`），只是没有构造实例。
这是唯一新增的结构性输入，不是分析估计。

## 尚未接上的部分

下面这些是论文里仍缺的实质数学，本文件把它们留作 `h21` 的字段或不涉及：

* **引理 2.1 的逐点强形式**：论文的 `M_C(x) = c_𝔮·x + O_K(√(x/Q)+1)`。
  本工程只有极限形式 `lemma_2_1`（`Tendsto`），没有逐点误差率。
  本文件把它的「后果」写成字段 `hdelta`、`he`（逐类调和和的 δ + 误差），
  但没有从引理 2.1 推出 `hdelta`：这一步需要 Abel 分部求和，工程里没有做。
* **模块 G 与模块 D**：`ModuleG`、`ModuleD` 在本工程里没有构造出对应论文
  真实截断和的实例。本文件用字段 `hG`、`hD`、`hKb` 直接给出它们的结论。
* **逐类调和和与截断特征和的关系**：`hPX`、`hPY` 是论文把
  `P_χ(T) = Σ_{N𝔞≤T} χ(𝔞)/N𝔞` 按射线类分组的结果，本文件把它作为输入。
* **`P`、`R` 的逐点界与 `R_χ` 的积分估计**：`hPXb`–`hRYb` 作为输入；
  从引理 2.1 到 `A_bound_sqrt_shape`、再到 `R_bound_correct` 的链条
  在工程里已经有了（见 `IBound.lean`），
  但没有接到本文件的具体 `PX`、`RX` 上。

换句话说：本文件证明了「论文的组装结构」，`h21` 里装的是论文剩余的分析结论。
和原来的 `hest` 相比，`hest` 把四项分解也当成假设、把 `I1`–`I4` 当成任意实数；
现在四项分解是定理，四个分量由 `P`、`R` 具体构造，每一项都能指回论文的一步，
并且 `hest` 本身由 `hest_of_data` 从 `h21` 推出，不再是漏洞。

## 公理审计

本文件没有 `sorry`、`admit` 或自定义公理，末尾 `#print axioms` 打印主要结论的依赖。
-/

namespace RayClassHeckeMoment



/-! ## 一、预备：按射线类求和与主特征项

后面的定理陈述里经常要用「对射线类求和」，但 `q` 是变化的，不能把
`Fintype (rayClassGroupCorrect K q)` 注册成类型类实例。这里把它显式传入。 -/

/-- 按射线类求和（把 `Fintype` 实例显式传入，方便写定理陈述）。 -/
noncomputable abbrev classSum {K : Type*} [Field K] [NumberField K]
    {q : Ideal (𝓞 K)} (hG : Fintype (rayClassGroupCorrect K q))
    (f : rayClassGroupCorrect K q → ℝ) : ℝ :=
  @Finset.sum (rayClassGroupCorrect K q) ℝ _ (@Finset.univ (rayClassGroupCorrect K q) hG) f

/-- **非主特征上的求和等于全特征和减去主特征项**。

`nonPrincipalCharsCorrect` 就是 `univ.erase 1`，所以
`Σ_{χ≠1} f(χ) = Σ_χ f(χ) − f(1)`。 -/
theorem sum_erase_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (f : (G →* ℂˣ) → ℂ) :
    ∑ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), f χ = (∑ χ, f χ) - f 1 := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (G →* ℂˣ)) f
    (Finset.mem_univ (1 : G →* ℂˣ))
  rw [eq_sub_iff_add_eq]
  exact h

/-! ## 二、目标 1：四项分解是定理，不是假设 -/

/-- **四项分解（`hest` 的第一个合取项，带显式分量）**。

设每个非主特征在两处截断点有分解

```
L_χ = PY χ + RY χ,      conj(L_χ) = conj(PX χ) + conj(RX χ)，
```

则

```
S_K(𝔮) = I1 + I2 + I3 + I4，
I1 = (Σ PY·conj PX).re，I2 = (Σ PY·conj RX).re，
I3 = (Σ RY·conj PX).re，I4 = (Σ RY·conj RX).re。
```

这正是论文式 (4.2)，由 `double_truncation` 直接得到。 -/
theorem SK_eq_four_terms
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (q : Ideal (𝓞 K))
    (PX PY RX RY : RayCharCorrect K q → ℂ)
    (hY : ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
      LK K (w q χ) = PY χ + RY χ)
    (hXc : ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
      (starRingEnd ℂ) (LK K (w q χ))
        = (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ)) :
    @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
      = (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
          PY χ * (starRingEnd ℂ) (PX χ)).re
        + (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
          PY χ * (starRingEnd ℂ) (RX χ)).re
        + (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
          RY χ * (starRingEnd ℂ) (PX χ)).re
        + (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
          RY χ * (starRingEnd ℂ) (RX χ)).re := by
  -- 双截断恒等式给出 `Σ ‖L‖²` 的四项分解。
  have hdec := double_truncation (@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q))
    (fun χ => LK K (w q χ)) PX PY RX RY hY hXc
  -- `‖z‖² = normSq z`。
  have hsq : (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
      ‖LK K (w q χ)‖ ^ 2)
      = ∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
          Complex.normSq (LK K (w q χ)) := by
    refine Finset.sum_congr rfl ?_
    intro χ _
    exact (Complex.normSq_eq_norm_sq (LK K (w q χ))).symm
  show SKCorrect K q (fun χ => LK K (w q χ)) = _
  rw [show @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
      = ∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
          ‖LK K (w q χ)‖ ^ 2 from rfl, hsq]
  exact hdec

/-- **`hest` 第一个合取项的存在形式**：存在 `I1`–`I4`，`S_K = I1+I2+I3+I4`，
并给出每个 `I_j` 的具体表达式。 -/
theorem SK_exists_four_terms
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (q : Ideal (𝓞 K))
    (PX PY RX RY : RayCharCorrect K q → ℂ)
    (hY : ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
      LK K (w q χ) = PY χ + RY χ)
    (hXc : ∀ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
      (starRingEnd ℂ) (LK K (w q χ))
        = (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ)) :
    ∃ I1 I2 I3 I4 : ℝ,
      @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
        = I1 + I2 + I3 + I4 ∧
      I1 = (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
            PY χ * (starRingEnd ℂ) (PX χ)).re ∧
      I2 = (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
            PY χ * (starRingEnd ℂ) (RX χ)).re ∧
      I3 = (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
            RY χ * (starRingEnd ℂ) (PX χ)).re ∧
      I4 = (∑ χ ∈ @nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q),
            RY χ * (starRingEnd ℂ) (RX χ)).re := by
  exact ⟨_, _, _, _,
    SK_eq_four_terms K w hFt hDec q PX PY RX RY hY hXc, rfl, rfl, rfl, rfl⟩

/-! ## 三、目标 2：把 `I1` 接到对角化与 δ 抵消上 -/

/-- **`I1` 的对角化**（论文式 (5.1)）。

若 `PX`、`PY` 分别是**实值**逐类调和和 `uX`、`uY` 的特征变换

```
PX χ = Σ_C uX_C·χ(C),      PY χ = Σ_C uY_C·χ(C)，
```

则由 `diagonalization_generic`，

```
Σ_χ PY χ·conj(PX χ) = |Ĝ|·Σ_C uY_C·uX_C。
```

减去主特征 `χ = 1` 的贡献 `(Σ_C uY)(Σ_C uX)`，就得到

```
I1 = h_𝔮·Σ_C uY_C·uX_C − (Σ_C uY)(Σ_C uX)。
```

这里 `|Ĝ| = |G| = h_𝔮` 用 `CardDual.card_monoidHom_units_eq`。 -/
theorem I1_diagonalized
    (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    (PX PY : RayCharCorrect K q → ℂ)
    (uX uY : rayClassGroupCorrect K q → ℝ)
    (hPX : ∀ χ, PX χ = ∑ C, ((uX C : ℝ) : ℂ) * (χ C : ℂ))
    (hPY : ∀ χ, PY χ = ∑ C, ((uY C : ℝ) : ℂ) * (χ C : ℂ)) :
    (∑ χ ∈ nonPrincipalCharsCorrect K q, PY χ * (starRingEnd ℂ) (PX χ)).re
      = (Nat.card (rayClassGroupCorrect K q) : ℝ) * (∑ C, uY C * uX C)
        - (∑ C, uY C) * (∑ C, uX C) := by
  classical
  -- 对角化需要一个 `DecidableEq`，用经典选择即可（不影响结论）。
  letI : DecidableEq (rayClassGroupCorrect K q) := Classical.decEq _
  -- 全特征和：对角化的直接结果。
  have hcast1 : (∑ a : rayClassGroupCorrect K q,
      ((uY a : ℝ) : ℂ) * (starRingEnd ℂ) ((uX a : ℝ) : ℂ))
      = (((∑ a, uY a * uX a : ℝ)) : ℂ) := by
    have hterm : ∀ a, ((uY a : ℝ) : ℂ) * (starRingEnd ℂ) ((uX a : ℝ) : ℂ)
        = (((uY a * uX a : ℝ)) : ℂ) := by
      intro a
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Complex.ofReal_sum]
  have hfull_re : (∑ χ : RayCharCorrect K q, PY χ * (starRingEnd ℂ) (PX χ)).re
      = (Nat.card (rayClassGroupCorrect K q) : ℝ) * (∑ C, uY C * uX C) := by
    have hdiag := diagonalization_generic
      (fun C => ((uX C : ℝ) : ℂ)) (fun C => ((uY C : ℝ) : ℂ))
    have heq : ∑ χ : RayCharCorrect K q, PY χ * (starRingEnd ℂ) (PX χ)
        = ∑ χ : RayCharCorrect K q,
            (∑ a, ((uY a : ℝ) : ℂ) * (χ a : ℂ))
              * (starRingEnd ℂ) (∑ b, ((uX b : ℝ) : ℂ) * (χ b : ℂ)) := by
      refine Finset.sum_congr rfl ?_
      intro χ _
      rw [hPY χ, hPX χ]
    rw [heq, hdiag, card_monoidHom_units_eq, hcast1, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← Nat.card_eq_fintype_card]
  -- 主特征项的贡献。
  have h1_re : (PY (1 : RayCharCorrect K q)
      * (starRingEnd ℂ) (PX (1 : RayCharCorrect K q))).re
      = (∑ C, uY C) * (∑ C, uX C) := by
    rw [hPY 1, hPX 1]
    simp only [MonoidHom.one_apply, Units.val_one, mul_one]
    have hY : (∑ a : rayClassGroupCorrect K q, ((uY a : ℝ) : ℂ))
        = (((∑ a, uY a : ℝ)) : ℂ) := by rw [Complex.ofReal_sum]
    have hX : (∑ a : rayClassGroupCorrect K q, ((uX a : ℝ) : ℂ))
        = (((∑ a, uX a : ℝ)) : ℂ) := by rw [Complex.ofReal_sum]
    rw [hY, hX, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnon := sum_erase_one
    (fun χ : RayCharCorrect K q => PY χ * (starRingEnd ℂ) (PX χ))
  have hset : nonPrincipalCharsCorrect K q = (Finset.univ.erase (1 : RayCharCorrect K q)) := rfl
  rw [hset, hnon, Complex.sub_re, hfull_re, h1_re]

/-- **`I1` 的 δ 抵消**（论文式 (5.3)–(5.5)）。

代入 `uY_C = uX_C + δ + e_C`（`δ = c_𝔮·log(Y/X)` 与类无关），
由 `I1_delta_cancels`，`δ` 项完全抵消：

```
I1 = h_𝔮·Σ_C uX_C² − (Σ_C uX_C)²
      + (h_𝔮·Σ_C uX_C·e_C − (Σ_C uX_C)(Σ_C e_C))。
```

这正是 `I1_final`（`Truncation.lean`）在实数域上的版本，
但这里的 `I1` 是直接从 `double_truncation` 的第一项来的。 -/
theorem I1_reduced_to_diagonal
    (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    (PX PY : RayCharCorrect K q → ℂ)
    (uX uY e : rayClassGroupCorrect K q → ℝ) (δ : ℝ)
    (hPX : ∀ χ, PX χ = ∑ C, ((uX C : ℝ) : ℂ) * (χ C : ℂ))
    (hPY : ∀ χ, PY χ = ∑ C, ((uY C : ℝ) : ℂ) * (χ C : ℂ))
    (huY : ∀ C, uY C = uX C + δ + e C) :
    (∑ χ ∈ nonPrincipalCharsCorrect K q, PY χ * (starRingEnd ℂ) (PX χ)).re
      = (rayClassNumberCorrect K q : ℝ) * (∑ C, uX C ^ 2)
        - (∑ C, uX C) ^ 2
        + ((rayClassNumberCorrect K q : ℝ) * (∑ C, uX C * e C)
            - (∑ C, uX C) * (∑ C, e C)) := by
  have hdiag := I1_diagonalized K q PX PY uX uY hPX hPY
  rw [hdiag]
  -- δ 抵消。
  have hdelta := I1_delta_cancels (Finset.univ : Finset (rayClassGroupCorrect K q))
    uX uY e δ (fun C _ => huY C)
  have hcard : ((Finset.univ : Finset (rayClassGroupCorrect K q)).card : ℝ)
      = (rayClassNumberCorrect K q : ℝ) := by
    rw [Finset.card_univ, rayClassNumberCorrect, Nat.card_eq_fintype_card]
  rw [hcard] at hdelta
  rw [show (∑ C, uY C * uX C) = ∑ C, uX C * uY C by
    exact Finset.sum_congr rfl (fun C _ => mul_comm _ _)]
  rw [show (∑ C, uY C) * (∑ C, uX C) = (∑ C, uX C) * (∑ C, uY C) by ring]
  exact hdelta

/-- **δ 抵消后误差项的显式界**（论文第 510–513 行的 `O_K(log Q)`）。

若 `|e_C| ≤ ε`、`h_𝔮 ≥ 0`，则

```
|h_𝔮·Σ_C uX_C·e_C − (Σ_C uX_C)(Σ_C e_C)|
  ≤ h_𝔮·ε·Σ_C|uX_C| + (Σ_C|uX_C|)·(h_𝔮·ε)。
```

右边是 `O_K(h_𝔮·ε·H_𝔮(X))`；论文里 `ε = O_K(Q⁻¹)`、`h_𝔮 = O(Q)`、
`H_𝔮(X) = O(log Q)`，所以整体是 `O_K(log Q)`。 -/
theorem error_term_bound {G : Type*} [Fintype G]
    (hq : ℝ) (uX e : G → ℝ) (ε : ℝ)
    (he : ∀ C, |e C| ≤ ε) (hhq0 : 0 ≤ hq) :
    |hq * (∑ C, uX C * e C) - (∑ C, uX C) * (∑ C, e C)|
      ≤ hq * ε * (∑ C, |uX C|) + (∑ C, |uX C|) * ((Fintype.card G : ℝ) * ε) := by
  have habs : 0 ≤ ∑ C, |uX C| := Finset.sum_nonneg (fun C _ => abs_nonneg _)
  -- 第一块：`|h_𝔮·Σ uX·e|`
  have h1 : |hq * (∑ C, uX C * e C)| ≤ hq * ε * (∑ C, |uX C|) := by
    rw [abs_mul, abs_of_nonneg hhq0]
    have hinner : |∑ C, uX C * e C| ≤ ε * (∑ C, |uX C|) := by
      calc |∑ C, uX C * e C| ≤ ∑ C, |uX C * e C| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ C, |uX C| * |e C| := by
            refine Finset.sum_congr rfl ?_
            intro C _
            rw [abs_mul]
        _ ≤ ∑ C, |uX C| * ε :=
            Finset.sum_le_sum (fun C _ => mul_le_mul_of_nonneg_left (he C) (abs_nonneg _))
        _ = ε * (∑ C, |uX C|) := by rw [← Finset.sum_mul]; ring
    calc hq * |∑ C, uX C * e C| ≤ hq * (ε * (∑ C, |uX C|)) :=
          mul_le_mul_of_nonneg_left hinner hhq0
      _ = hq * ε * (∑ C, |uX C|) := by ring
  -- 第二块：`|(Σ uX)(Σ e)|`
  have h2 : |(∑ C, uX C) * (∑ C, e C)| ≤ (∑ C, |uX C|) * ((Fintype.card G : ℝ) * ε) := by
    rw [abs_mul]
    have hA : |∑ C, uX C| ≤ ∑ C, |uX C| := Finset.abs_sum_le_sum_abs _ _
    have hB : |∑ C, e C| ≤ (Fintype.card G : ℝ) * ε := by
      calc |∑ C, e C| ≤ ∑ C, |e C| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _C : G, ε := Finset.sum_le_sum (fun C _ => he C)
        _ = (Fintype.card G : ℝ) * ε := by simp
    exact mul_le_mul hA hB (abs_nonneg _) habs
  -- 三角不等式合并。
  have htri : |hq * (∑ C, uX C * e C) - (∑ C, uX C) * (∑ C, e C)|
      ≤ |hq * (∑ C, uX C * e C)| + |(∑ C, uX C) * (∑ C, e C)| := by
    have := abs_add_le (hq * (∑ C, uX C * e C)) (-((∑ C, uX C) * (∑ C, e C)))
    simpa [sub_eq_add_neg, abs_neg] using this
  linarith [h1, h2, htri]

/-- **`η_𝔮` 的 Euler 乘积形式**（用 `eulerPhi_div_absNorm_eq_prod_primeDivs`）。

论文第 676–727 行把 `η_𝔮 = λ_K·(φ_K(𝔮)/Q)·(log Q + Σ_𝔮)` 里的
`φ_K(𝔮)/Q` 展开成 Euler 乘积：

```
η_𝔮 = λ_K·∏_{𝔭|𝔮}(1 − 1/N𝔭)·(log Q + Σ_𝔮)。
```

这样 `mainTermCorrect` 就完全写成论文方框公式的形状。 -/
theorem eta_eq_prod_form
    (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    eta K q
      = lambdaK K * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ)))
          * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) := by
  unfold eta
  rw [mul_div_assoc, eulerPhi_div_absNorm_eq_prod_primeDivs q hq]

/-- **`I1` 与 `mainTermCorrect` 的比较**（论文 §5 的收尾）。

若

```
I1 = h_𝔮·S_X − H_X² + err，
|S_X − ζ_K(2)·E_𝔮| ≤ e1，      |H_X − η_𝔮| ≤ e2，      |H_X + η_𝔮| ≤ Kb，
```

则

```
|I1 − mainTermCorrect| ≤ |h_𝔮|·e1 + e2·Kb + |err|。
```

`h_𝔮·ζ_K(2)·E_𝔮 − η_𝔮²` 与 `mainTermCorrect` 的相等由
`mainTermCorrect_eq_hzeta_minus_eta` 给出；`E_𝔮 = eulerFactor`。 -/
theorem I1_mainTerm_comparison
    (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K))
    (I1 SX HX e1 e2 Kb err : ℝ)
    (hI1 : I1 = (rayClassNumberCorrect K q : ℝ) * SX - HX ^ 2 + err)
    (hG : |SX - zetaTwo K * eulerFactor K q| ≤ e1)
    (hD : |HX - eta K q| ≤ e2)
    (hKb : |HX + eta K q| ≤ Kb) :
    |I1 - mainTermCorrect K q|
      ≤ |(rayClassNumberCorrect K q : ℝ)| * e1 + e2 * Kb + |err| := by
  have h := I1_mainTerm_bound I1 (rayClassNumberCorrect K q : ℝ) SX HX
    (zetaTwo K) (eulerFactor K q) (eta K q) Kb e1 e2 err hI1 hG hD hKb
  rwa [← mainTermCorrect_eq_hzeta_minus_eta K q] at h

/-! ### `I1` 的完整接线：从数据到 `O(log Q)` 预算

下面的 `HestData` 把一个模数 `q` 上的全部输入打包。它的字段分成四组：

| 组 | 字段 | 论文对应 |
|---|---|---|
| 双截断分解 | `PX`、`PY`、`RX`、`RY`、`hY`、`hXc` | §4 式 (4.2) |
| 逐类调和和 | `uX`、`uY`、`e`、`δ`、`hdelta`、`he` | 引理 2.1 + 式 (5.3) |
| 模块 G/D | `Cg`、`Cd`、`Kb`、`hG`、`hD`、`hKb` | 模块 G、D |
| 逐点界 | `HP`、`HX`、`HR`、`hPXb`–`hRYb` | 模块 E、F |

`hdelta` 与 `he` 就是**引理 2.1 的逐点误差形式**在调和和层面的样子：
每类的 `U_C` 相对公共平移 `δ` 的误差 `e_C` 一致被 `ε` 控制。 -/

/-- 一个模数 `q` 上，把 `S_K` 拆成四项并估计所需的全部数据。 -/
structure HestData (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (q : Ideal (𝓞 K))
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)] where
  /-- 截断点 `X` 上的主部（作为特征的函数）。 -/
  PX : RayCharCorrect K q → ℂ
  /-- 截断点 `Y` 上的主部。 -/
  PY : RayCharCorrect K q → ℂ
  /-- 截断点 `X` 上的尾项。 -/
  RX : RayCharCorrect K q → ℂ
  /-- 截断点 `Y` 上的尾项。 -/
  RY : RayCharCorrect K q → ℂ
  /-- 截断点 `X` 上的逐类调和和。 -/
  uX : rayClassGroupCorrect K q → ℝ
  /-- 截断点 `Y` 上的逐类调和和。 -/
  uY : rayClassGroupCorrect K q → ℝ
  /-- 逐类误差 `e_C`。 -/
  e : rayClassGroupCorrect K q → ℝ
  /-- 与类无关的平移 `δ = c_𝔮·log(Y/X)`。 -/
  δ : ℝ
  /-- 逐类误差的一致界。 -/
  ε : ℝ
  /-- 模块 G：`Σ_C uX_C²` 逼近 `ζ_K(2)·E_𝔮` 的误差界。 -/
  Cg : ℝ
  /-- 模块 D：`H_𝔮(X) = Σ_C uX_C` 逼近 `η_𝔮` 的误差界。 -/
  Cd : ℝ
  /-- 模块 D：`|H_𝔮(X) + η_𝔮|` 的界。 -/
  Kb : ℝ
  /-- `P` 的逐点界。 -/
  HP : ℝ
  /-- `R(X)` 的逐点界。 -/
  HX : ℝ
  /-- `R(Y)` 的逐点界。 -/
  HR : ℝ
  /-- `HP` 非负。 -/
  hHP : 0 ≤ HP
  /-- `HX` 非负。 -/
  hHX : 0 ≤ HX
  /-- `HR` 非负。 -/
  hHR : 0 ≤ HR
  /-- 式 (4.2) 的 `Y` 截断分解。 -/
  hY : ∀ χ ∈ nonPrincipalCharsCorrect K q, LK K (w q χ) = PY χ + RY χ
  /-- 式 (4.2) 的 `X` 截断共轭分解。 -/
  hXc : ∀ χ ∈ nonPrincipalCharsCorrect K q,
    (starRingEnd ℂ) (LK K (w q χ))
      = (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ)
  /-- `PX` 是逐类调和和 `uX` 的特征变换。 -/
  hPX : ∀ χ, PX χ = ∑ C, ((uX C : ℝ) : ℂ) * (χ C : ℂ)
  /-- `PY` 是逐类调和和 `uY` 的特征变换。 -/
  hPY : ∀ χ, PY χ = ∑ C, ((uY C : ℝ) : ℂ) * (χ C : ℂ)
  /-- 引理 2.1 的逐点误差形式：`uY_C = uX_C + δ + e_C`。 -/
  hdelta : ∀ C, uY C = uX C + δ + e C
  /-- 逐点误差的一致界：`|e_C| ≤ ε`。 -/
  he : ∀ C, |e C| ≤ ε
  /-- 模块 G。 -/
  hG : |(∑ C, uX C ^ 2) - zetaTwo K * eulerFactor K q| ≤ Cg
  /-- 模块 D：调和和的主项。 -/
  hD : |(∑ C, uX C) - eta K q| ≤ Cd
  /-- 模块 D：和式的界。 -/
  hKb : |(∑ C, uX C) + eta K q| ≤ Kb
  /-- `PX` 的逐点界。 -/
  hPXb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖PX χ‖ ≤ HP
  /-- `PY` 的逐点界。 -/
  hPYb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖PY χ‖ ≤ HP
  /-- `RX` 的逐点界。 -/
  hRXb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖RX χ‖ ≤ HX
  /-- `RY` 的逐点界。 -/
  hRYb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖RY χ‖ ≤ HR

/-- **`I1` 的预算界**：把 `I1` 与 `mainTermCorrect` 的差控制在一个显式的量上。

这个量就是论文里 `I1` 那一步的 `O_K(log Q)` 之前的显式预算：

```
h_𝔮·Cg + Cd·Kb + (h_𝔮·ε·Σ_C|uX_C| + (Σ_C|uX_C|)·(h_𝔮·ε))。
```

最后一项是 δ 抵消后的误差，用 `error_term_bound` 界住。 -/
theorem I1_bound_of_data
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (q : Ideal (𝓞 K))
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)]
    (d : HestData K w q) :
    |(∑ χ ∈ nonPrincipalCharsCorrect K q, d.PY χ * (starRingEnd ℂ) (d.PX χ)).re
        - mainTermCorrect K q|
      ≤ (rayClassNumberCorrect K q : ℝ) * d.Cg + d.Cd * d.Kb
        + ((rayClassNumberCorrect K q : ℝ) * d.ε * (∑ C, |d.uX C|)
            + (∑ C, |d.uX C|) * ((rayClassNumberCorrect K q : ℝ) * d.ε)) := by
  -- 第一步：对角化 + δ 抵消，把 `I1` 化成 `h·ΣuX² − (ΣuX)² + 误差`。
  have hred := I1_reduced_to_diagonal K q d.PX d.PY d.uX d.uY d.e d.δ
    d.hPX d.hPY d.hdelta
  -- 第二步：与 `mainTermCorrect` 比较。
  have hcmp := I1_mainTerm_comparison K q
    ((∑ χ ∈ nonPrincipalCharsCorrect K q, d.PY χ * (starRingEnd ℂ) (d.PX χ)).re)
    (∑ C, d.uX C ^ 2) (∑ C, d.uX C) d.Cg d.Cd d.Kb
    ((rayClassNumberCorrect K q : ℝ) * (∑ C, d.uX C * d.e C)
      - (∑ C, d.uX C) * (∑ C, d.e C))
    hred d.hG d.hD d.hKb
  -- 第三步：误差项。
  have herr := error_term_bound (rayClassNumberCorrect K q : ℝ) d.uX d.e d.ε d.he
    (Nat.cast_nonneg _)
  have hcard : ((Fintype.card (rayClassGroupCorrect K q) : ℝ))
      = (rayClassNumberCorrect K q : ℝ) := by
    rw [rayClassNumberCorrect, Nat.card_eq_fintype_card]
  rw [hcard] at herr
  -- 第四步：合并。`|h_𝔮| = h_𝔮`。
  have ha : |(rayClassNumberCorrect K q : ℝ)| = (rayClassNumberCorrect K q : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [ha] at hcmp
  linarith [hcmp, herr]

/-! ## 四、目标 3：`I2`、`I3`、`I4` 接到三个尾项估计上 -/

/-- **`I2` 的 `I2_final_bound` 形式**。

若 `‖PY χ‖ ≤ H_𝔮`、`‖RX χ‖ ≤ C_k·(3/√(XQ) + 2/X)`（`X = Q/(8B)`），则

```
|I2| ≤ H_𝔮·(C_k·(3√(8B)+16B)/Q)·|s|。
```

直接由 `I2_final_bound` 与实部不超过模长得到。 -/
theorem I2_bound_final_form {ι : Type*} (s : Finset ι) (P R : ι → ℂ)
    (Hq Ck B Q : ℝ) (hHq : 0 ≤ Hq) (hCk : 0 ≤ Ck) (hQ : 0 < Q) (hB : 0 < B)
    (hP : ∀ χ ∈ s, ‖P χ‖ ≤ Hq)
    (hR : ∀ χ ∈ s, ‖R χ‖ ≤ Ck * (3 / Real.sqrt (Q / (8 * B) * Q) + 2 / (Q / (8 * B)))) :
    |(∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)).re|
      ≤ Hq * (Ck * ((3 * Real.sqrt (8 * B) + 16 * B) / Q)) * s.card := by
  calc |(∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)).re|
      ≤ ‖∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)‖ := Complex.abs_re_le_norm _
    _ ≤ Hq * (Ck * ((3 * Real.sqrt (8 * B) + 16 * B) / Q)) * s.card :=
        I2_final_bound s P R Hq Ck B Q hHq hCk hQ hB hP hR

/-- **`I2`、`I3`、`I4` 的逐点界组装**。

由 `I2_bound`、`I3_bound`、`I4_bound`：若 `‖P‖ ≤ HP`、`‖R(X)‖ ≤ HX`、
`‖R(Y)‖ ≤ HR`，则

```
|I2| ≤ HP·HX·|s|，      |I3| ≤ HP·HR·|s|，      |I4| ≤ HR·HX·|s|。
```

配上论文的系数比较 `HP·HX·|s| ≤ C₂·log Q`（模块 D 给出 `H_𝔮 = O(log Q)`），
就是 `I2`、`I3`、`I4` 的 `O_K(log Q)`。 -/
theorem I234_bounds {ι : Type*} (s : Finset ι)
    (PX PY RX RY : ι → ℂ) (HP HX HR : ℝ)
    (hHP : 0 ≤ HP) (hHX : 0 ≤ HX) (hHR : 0 ≤ HR)
    (hPX : ∀ χ ∈ s, ‖PX χ‖ ≤ HP) (hPY : ∀ χ ∈ s, ‖PY χ‖ ≤ HP)
    (hRX : ∀ χ ∈ s, ‖RX χ‖ ≤ HX) (hRY : ∀ χ ∈ s, ‖RY χ‖ ≤ HR) :
    |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re| ≤ HP * HX * s.card ∧
    |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re| ≤ HP * HR * s.card ∧
    |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re| ≤ HR * HX * s.card := by
  refine ⟨?_, ?_, ?_⟩
  · calc |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HX * s.card := I2_bound s PY RX HP HX hHP hHX hPY hRX
  · calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HR * s.card := I3_bound s PX RY HP HR hHP hHR hPX hRY
  · calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HR * HX * s.card := I4_bound s RY RX HR HX hHR hHX hRY hRX

/-! ## 五、把大假设 `hest` 变成定理 -/

/-- **`hest` 现在由 `h21` 推出**（这就是「拆开大假设」的含义）。

`FinalAssembly.theorem_1_1_final_correct_of_estimates` 里的 `hest` 是

```
∀ q ≠ ⊥, ∃ I1 I2 I3 I4,
  S_K(𝔮) = I1+I2+I3+I4 ∧ |I1 − mainTerm| ≤ C1·log Q ∧
  |I2| ≤ C2·log Q ∧ |I3| ≤ C3·log Q ∧ |I4| ≤ C4·log Q。
```

本定理表明它**不再需要作为假设**：只要给出

- 双截断分解（`HestData.hY`、`hXc`）；
- 引理 2.1 的逐点误差形式（`hdelta`、`he`）；
- 模块 G、D（`hG`、`hD`、`hKb`）与 `P`、`R` 的逐点界（`hPXb`–`hRYb`）；
- 四条系数比较 `hc1`–`hc4`，

就能推出 `hest`。四项分解由 `SK_exists_four_terms`（即 `double_truncation`）给出，
四个界分别由 `I1_bound_of_data` 与 `I234_bounds` 给出。 -/
theorem hest_of_data
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (hFtG : ∀ q : Ideal (𝓞 K), Fintype (rayClassGroupCorrect K q))
    (C1 C2 C3 C4 : ℝ)
    (h21 : ∀ q : Ideal (𝓞 K), @HestData K _ _ w q (hFt q) (hDec q) (hFtG q))
    (hc1 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (rayClassNumberCorrect K q : ℝ) * (h21 q).Cg + (h21 q).Cd * (h21 q).Kb
        + ((rayClassNumberCorrect K q : ℝ) * (h21 q).ε
              * classSum (hFtG q) (fun C => |(h21 q).uX C|)
            + classSum (hFtG q) (fun C => |(h21 q).uX C|)
              * ((rayClassNumberCorrect K q : ℝ) * (h21 q).ε))
        ≤ C1 * Real.log (Ideal.absNorm q : ℝ))
    (hc2 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (h21 q).HP * (h21 q).HX
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C2 * Real.log (Ideal.absNorm q : ℝ))
    (hc3 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (h21 q).HP * (h21 q).HR
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C3 * Real.log (Ideal.absNorm q : ℝ))
    (hc4 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (h21 q).HR * (h21 q).HX
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
          = I1 + I2 + I3 + I4 ∧
        |I1 - mainTermCorrect K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ) := by
  intro q hq
  -- 把 `q` 上的实例装进上下文。这里用 `letI` 而不是 `haveI`：
  -- `letI` 定义的局部实例与 `h21 q` 类型里的实例定义上相等，
  -- 才能直接投影 `HestData` 的字段。
  letI : Fintype (rayClassGroupCorrect K q) := hFtG q
  letI : Fintype (RayCharCorrect K q) := hFt q
  letI : DecidableEq (RayCharCorrect K q) := hDec q
  -- 目标 1：四项分解是定理。
  obtain ⟨I1, I2, I3, I4, hSK, hI1eq, hI2eq, hI3eq, hI4eq⟩ :=
    SK_exists_four_terms K w hFt hDec q (h21 q).PX (h21 q).PY (h21 q).RX (h21 q).RY
      (h21 q).hY (h21 q).hXc
  -- 目标 2：`I1` 的预算界。
  have hI1b : |I1 - mainTermCorrect K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) := by
    have hbudget : |(∑ χ ∈ nonPrincipalCharsCorrect K q,
          (h21 q).PY χ * (starRingEnd ℂ) ((h21 q).PX χ)).re - mainTermCorrect K q|
        ≤ (rayClassNumberCorrect K q : ℝ) * (h21 q).Cg + (h21 q).Cd * (h21 q).Kb
          + ((rayClassNumberCorrect K q : ℝ) * (h21 q).ε * (∑ C, |(h21 q).uX C|)
              + (∑ C, |(h21 q).uX C|) * ((rayClassNumberCorrect K q : ℝ) * (h21 q).ε)) :=
      I1_bound_of_data K w q (h21 q)
    have hc1' := hc1 q hq
    rw [show classSum (hFtG q) (fun C => |(h21 q).uX C|) = ∑ C, |(h21 q).uX C| from rfl] at hc1'
    rw [hI1eq]
    exact le_trans hbudget hc1'
  -- 目标 3：`I2`、`I3`、`I4` 接到三个尾项估计上。
  obtain ⟨hI2abs, hI3abs, hI4abs⟩ :=
    I234_bounds (nonPrincipalCharsCorrect K q)
      (h21 q).PX (h21 q).PY (h21 q).RX (h21 q).RY
      (h21 q).HP (h21 q).HX (h21 q).HR
      (h21 q).hHP (h21 q).hHX (h21 q).hHR
      (h21 q).hPXb (h21 q).hPYb (h21 q).hRXb (h21 q).hRYb
  have hI2b : |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) := by
    rw [hI2eq]
    exact le_trans hI2abs (hc2 q hq)
  have hI3b : |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) := by
    rw [hI3eq]
    exact le_trans hI3abs (hc3 q hq)
  have hI4b : |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ) := by
    rw [hI4eq]
    exact le_trans hI4abs (hc4 q hq)
  -- 四项分解 + 四个界，就是 `hest` 要的存在形式。
  exact ⟨I1, I2, I3, I4, hSK, hI1b, hI2b, hI3b, hI4b⟩

/-- **定理 1.1 的最终不等式，缺口缩小为 `h21`**。

这就是所需的形状：

```lean
theorem theorem_1_1_from_lemma21 (C1 C2 C3 C4 : ℝ) ...
    (h21 : ∀ q ≠ ⊥, 引理 2.1 的逐点误差形式) :
    ∃ C > 0, ∃ Q0 ≥ 2, ∀ q ≠ ⊥, Q0 ≤ N𝔮 → |S_K − mainTerm| ≤ C·log Q
```

证明只有一步：`hest_of_data` 把 `h21` 变成 `hest`，
再用已证明的 `theorem_1_1_final_correct_of_estimates`。
所以 `hest` 不再是假设，它是 `h21` 的推论。 -/
theorem theorem_1_1_from_lemma21
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (hFtG : ∀ q : Ideal (𝓞 K), Fintype (rayClassGroupCorrect K q))
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (h21 : ∀ q : Ideal (𝓞 K), @HestData K _ _ w q (hFt q) (hDec q) (hFtG q))
    (hc1 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (rayClassNumberCorrect K q : ℝ) * (h21 q).Cg + (h21 q).Cd * (h21 q).Kb
        + ((rayClassNumberCorrect K q : ℝ) * (h21 q).ε
              * classSum (hFtG q) (fun C => |(h21 q).uX C|)
            + classSum (hFtG q) (fun C => |(h21 q).uX C|)
              * ((rayClassNumberCorrect K q : ℝ) * (h21 q).ε))
        ≤ C1 * Real.log (Ideal.absNorm q : ℝ))
    (hc2 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (h21 q).HP * (h21 q).HX
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C2 * Real.log (Ideal.absNorm q : ℝ))
    (hc3 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (h21 q).HP * (h21 q).HR
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C3 * Real.log (Ideal.absNorm q : ℝ))
    (hc4 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (h21 q).HR * (h21 q).HX
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
            - mainTermCorrect K q|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) :=
  theorem_1_1_final_correct_of_estimates K w hFt hDec C1 C2 C3 C4
    hC1 hC2 hC3 hC4 (hest_of_data K w hFt hDec hFtG C1 C2 C3 C4 h21 hc1 hc2 hc3 hc4)

/-! ## 六、公理审计

预期只有 Lean 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`），
不应出现 `sorryAx`——本文件没有用任何 `sorry`/`admit`/自定义公理。 -/

#print axioms RayClassHeckeMoment.sum_erase_one
#print axioms RayClassHeckeMoment.SK_eq_four_terms
#print axioms RayClassHeckeMoment.SK_exists_four_terms
#print axioms RayClassHeckeMoment.I1_diagonalized
#print axioms RayClassHeckeMoment.I1_reduced_to_diagonal
#print axioms RayClassHeckeMoment.error_term_bound
#print axioms RayClassHeckeMoment.eta_eq_prod_form
#print axioms RayClassHeckeMoment.I1_mainTerm_comparison
#print axioms RayClassHeckeMoment.I2_bound_final_form
#print axioms RayClassHeckeMoment.I234_bounds
#print axioms RayClassHeckeMoment.I1_bound_of_data
#print axioms RayClassHeckeMoment.hest_of_data
#print axioms RayClassHeckeMoment.theorem_1_1_from_lemma21

end RayClassHeckeMoment

/-
# 定理 1.1 语句的修正

本段做四件事，围绕旧语句 `theorem_1_1_final` 的假命题：

1. **把旧语句完整写出，并拆成两半**（`Theorem11FinalStatement` 是完整量化形式，
   `Theorem11FinalConclusion` 是结论部分；反例只需要攻击结论部分）；
2. **形式化反例**：`w ≡ 0` 时 `S_K = 0`（已证），于是原结论等价于
   「主项 `|mainTerm| ≤ C·log Q` 有界」；而主项沿 `𝔮 = 𝔭ᵏ` 无界
   （`MainTermUnbounded`，这是本文件唯一未证的数论输入，说明见下），
   两者矛盾。据此证明「原语句在 `w` 上的量化是假的」
   （`theorem_1_1_final_false_of_unbounded`）；
   若再给出假设包的见证，则原语句整体为假
   （`not_Theorem11FinalStatement_of_unbounded`）；
3. **把主项拆成「主部 − `η_𝔮²`」**，并证明两条发散途径都足以推出
   `MainTermUnbounded`：`η_𝔮²` 占优（`MainTermUnbounded_of_eta_dominates`）
   或主部占优（`MainTermUnbounded_of_firstTerm_dominates`）。
   按论文公式，实际起支配作用的是后者（主部 `≍ N𝔮`，比 `η_𝔮² ≍ k²` 快）；
4. **给出修正版**：把 `w` 钉死成 `w q χ I = χ (rayClassOfIdeal K q I)`
   （本文件的 `pinnedW`），并以论文 §5 的四项估计为显式前提，
   推出定理 1.1 的结论（`theorem_1_1_final_corrected`）。
   修正版直接复用
   `FinalAssembly.theorem_1_1_final_correct_of_estimates`，只把它的自由参数
   `w` 换成 `pinnedW`——**修正只改 `w` 的约束，不改任何数学内容**。

本文件不含 `sorry` / `admit` / 自定义公理；`#print axioms` 见文件末尾。

---

## 为什么它是假的（本文件形式化的部分）

`w` 是**完全自由**的函数，只被 `hw : ‖w q χ I‖ ≤ 1` 约束。
`S_K` 的定义是 `SK K q chars (fun χ => LK K (w q χ))`，即第 `χ` 项只看见
`w q χ`（一个理想 → ℂ 的函数），与 `χ` 本身**没有任何关系**。
于是取 `w ≡ 0`：

- `Pchi K 0 T = 0`（`Pchi_zero`），故 `LK K 0 = 0`（`LK_zero`），
- 故 `S_K = 0`（`SK_eq_zero_of_w_zero`）。

原结论于是退化成

```
∃ C > 0, ∃ Q0 ≥ 2, ∀ q ≠ ⊥, Q0 ≤ N𝔮 → |mainTerm K q| ≤ C·log N𝔮      (★)
```

而`mainTerm`按论文公式是

```
h_𝔮·ζ_K(2)·∏(1−1/(N𝔭)²) − λ_K²·(φ_K(𝔮)/N𝔮)²·(log N𝔮 + Σ_𝔮)²
```

沿 `𝔮 = 𝔭ᵏ`（`N𝔭` 固定，`k → ∞`）两项都发散：

- 第一项 `≍ N𝔮`（论文 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`，而 `φ_K(𝔭ᵏ)/N𝔭ᵏ = 1−1/N𝔭`）；
- 第二项是 `η_𝔮²`，其中 `η_𝔮 = (λ_K φ_K(𝔮)/N𝔮)(log N𝔮 + Σ_𝔮)`。

**注意一个细节**：`Σ_{𝔮}` 沿 `𝔮 = 𝔭ᵏ` 是**常数** `log N𝔭/(N𝔭−1)`（`primeDivs` 不变），
随 `k` 增长的是 `log N𝔮 = k·log N𝔭`，所以 `η_𝔮² ≍ k²(log N𝔭)²`。

本文件把「(★) 不成立」写成具名命题 `MainTermUnbounded K`，并**把它作为唯一输入**：

- 本文件证明：`MainTermUnbounded K` ⟹ 原语句在 `w` 上的量化是假的
  （`not_forall_w_of_unbounded`、`theorem_1_1_final_false_of_unbounded`）；
- 本文件**没有**证明 `MainTermUnbounded K`，也没有证明完整的 `¬ 原语句`。

## 修正版：把 `w` 钉成特征求值

```lean
noncomputable def pinnedW (q : Ideal (𝓞 K)) (χ : RayCharCorrect K q) : Ideal (𝓞 K) → ℂ :=
  fun I => (χ (rayClassOfIdeal K q I) : ℂ)
```

**它永远不会是零函数**：`pinnedW K q χ I` 是 `ℂˣ` 的元素，作为复数非零
（`pinnedW_apply_ne_zero`）。所以「取 `w ≡ 0`」这条反例路径被**定义上**排除。

修正后的最终形状见 `Theorem11FinalCorrectedStatement`；
以四项估计为前提的版本见 `theorem_1_1_final_corrected`。

## 假设与论文的对应

| Lean | 论文出处 |
|---|---|
| `_h2 : Module.finrank ℚ K = 2` | 论文设定「`K` 为虚二次域」（保留，但估计部分用不到） |
| `hEst` 的 `SKCorrect = I1+I2+I3+I4` | §5 的双截断分解（工程里结构版 `SK_correct_four_terms` / `double_truncation`） |
| `\|I1 − mainTermCorrect\| ≤ C1·log N𝔮` | §5 主项估计（引理 5.1：`I_1 = mainTerm + O(log Q)`） |
| `\|I2\| ≤ C2·log N𝔮`、`\|I3\| ≤ C3·log N𝔮`、`\|I4\| ≤ C4·log N𝔮` | 式 (5.5) 的三条余项估计（模块 F） |
| `hFt`、`hDec` | 「`Ĝ_𝔮` 有限，可以对全部非主特征求和」（工程里用显式实例绕开） |

原语句里的 `hfin`、`G`、`D`、`hw` 在修正版里**都不再需要**：

- `hfin`（`RayClassFiniteCorrect`）只用来给 `mainTerm` 取有限性证明，
  而 `mainTermCorrect` 用 `Nat.card`，不取证明；且工程已查明这个群定义本身
  有问题（见下文「关键结论」），继续把它当显式前提会让定理空洞；
- `G`、`D` 是幽灵参数（`FinalAssembly.theorem_1_1_final_correct_reduced_noModuleGD`）；
- `hw` 被「钉成特征求值」取代（若再要给 `hw` 一个来源，需要
  `‖χ(a)‖ = 1`，即特征取单位根值，那要 `Ĝ_𝔮` 有限）。

## 已知边界

1. `MainTermUnbounded K` 没有证：要证它需要算 `rayClassNumber K (𝔭ᵏ)` 的增长
   （或 `mainTermCorrect` 里 `η_𝔮²` 的增长），工程里没有这个计算。
   本文件给出两条把「发散」接到 `MainTermUnbounded` 的桥
   （`MainTermUnbounded_of_eta_dominates`、`MainTermUnbounded_of_firstTerm_dominates`），
   所以缺口精确地只剩「某个具体的发散计算」。
2. 完整的、无条件的 `¬ theorem_1_1_final` 没有证：那需要给出一个具体的二次数域 `K`，
   并同时构造 `hfin`（`RayClassFinite`）、`h2`（`finrank ℚ K = 2`）、
   `hFt`（`Fintype (RayChar K q)`）这几个见证。
   其中 `hfin`、`hFt` 在工程里都还**没有**构造出实例。
   把这些见证作为参数时，原语句整体为假已经证出：
   `not_Theorem11FinalStatement_of_unbounded`。
3. 修正版仍是「四项估计 ⟹ 结论」的化归，不是无条件定理；四项估计就是论文
   §5 的未证内容（引理 2.1、模块 G/D/F）。
-/

namespace RayClassHeckeMoment


variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、反例的第一步：`w ≡ 0` 时 `S_K = 0`

这一节全部是已证事实，不含任何假设。
-/

/-- 反例用的自由参数：`w ≡ 0`。

原语句里 `w` 是任意函数，所以这个取法是合法的；`‖w q χ I‖ = 0 ≤ 1`，
`hw` 也满足。 -/
def zeroW (K : Type*) [Field K] [NumberField K] :
    ∀ (q : Ideal (𝓞 K)), RayChar K q → Ideal (𝓞 K) → ℂ :=
  fun _ _ _ => 0

@[simp] theorem zeroW_apply (q : Ideal (𝓞 K)) (χ : RayChar K q) (I : Ideal (𝓞 K)) :
    zeroW K q χ I = 0 := rfl

/-- `w ≡ 0` 满足原语句的 `hw`。 -/
theorem zeroW_norm_le_one (q : Ideal (𝓞 K)) (χ : RayChar K q) (I : Ideal (𝓞 K)) :
    ‖zeroW K q χ I‖ ≤ 1 := by
  simp

/-- `w ≡ 0` 时部分和恒为零。 -/
theorem Pchi_zero (T : ℕ) : Pchi K (fun _ : Ideal (𝓞 K) => (0 : ℂ)) T = 0 := by
  simp [Pchi]

/-- `w ≡ 0` 时 `L_K(1,χ) = 0`。

`LK` 是部分和极限（极限不存在时取 `0`）；零函数的极限是 `0`，唯一性给出 `LK = 0`。 -/
theorem LK_zero : LK K (fun _ : Ideal (𝓞 K) => (0 : ℂ)) = 0 := by
  have hfun : (fun T : ℕ => Pchi K (fun _ : Ideal (𝓞 K) => (0 : ℂ)) T) = fun _ => (0 : ℂ) :=
    funext (Pchi_zero K)
  have h0 : Filter.Tendsto (fun T : ℕ => Pchi K (fun _ : Ideal (𝓞 K) => (0 : ℂ)) T)
      Filter.atTop (nhds 0) := by
    rw [hfun]
    exact tendsto_const_nhds
  have hex : ∃ L : ℂ,
      Filter.Tendsto (fun T : ℕ => Pchi K (fun _ : Ideal (𝓞 K) => (0 : ℂ)) T)
        Filter.atTop (nhds L) := ⟨0, h0⟩
  rw [LK, dif_pos hex]
  exact tendsto_nhds_unique hex.choose_spec h0

/-- **反例第一步**：`w ≡ 0` 时二阶矩 `S_K(𝔮) = Σ_{χ≠1} |L_K(1,χ)|²` 恒为 `0`。

对任意特征集都成立，不需要非主特征集的具体结构。 -/
theorem SK_eq_zero_of_w_zero (q : Ideal (𝓞 K)) (chars : Finset (RayChar K q))
    (w : ∀ (q : Ideal (𝓞 K)), RayChar K q → Ideal (𝓞 K) → ℂ)
    (hw : ∀ (q : Ideal (𝓞 K)) (χ : RayChar K q), w q χ = 0) :
    SK K q chars (fun χ => LK K (w q χ)) = 0 := by
  rw [SK_eq_zero_iff]
  intro χ _
  rw [hw q χ]
  exact LK_zero K

/-! ## 二、主项的「无假设」版本

`mainTerm` 的第二个参数是 `RayClassFinite K q` 的**证明**，而定义体根本不用它。
为了让反例不依赖「射线类群有限」这类未证命题，这里把同一个表达式单独写出来，
并证明它就是 `mainTerm`（定义上相等）。
-/

/-- `mainTerm` 去掉「有限性证明」参数后的版本（逐字相同的表达式）。 -/
noncomputable def mainTermRaw (q : Ideal (𝓞 K)) : ℝ :=
  (rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q -
    (lambdaK K) ^ 2 * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)) ^ 2 *
      (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) ^ 2

/-- `mainTerm` 与 `mainTermRaw` 是同一个表达式（`mainTerm` 的有限性证明参数未被使用）。 -/
theorem mainTerm_eq_mainTermRaw (q : Ideal (𝓞 K)) (h : RayClassFinite K q) :
    mainTerm K q h = mainTermRaw K q := rfl

/-! ## 三、旧语句的结论部分（供反例使用） -/

/-- **旧定理 `theorem_1_1_final` 的结论部分**，表达式与旧语句相同。

旧语句的完整形式是
`∀ (hfin) (G) (D) (h2) (w) (hw) (hFt) (hDec), Theorem11FinalConclusion K hfin hFt hDec w`。
`G`、`D`、`h2` 只出现在假设里、不出现在结论里（幽灵参数），所以结论部分不含它们。 -/
def Theorem11FinalConclusion
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayChar K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayChar K q))
    (w : ∀ (q : Ideal (𝓞 K)), RayChar K q → Ideal (𝓞 K) → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
    ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
      |SK K q (@nonPrincipalChars K _ _ q (hFt q) (hDec q)) (fun χ => LK K (w q χ))
        - mainTerm K q (hfin q hq)| ≤ C * Real.log (Ideal.absNorm q : ℝ)

/-! ## 四、反例的第二步：结论退化成「主项有界」

`w ≡ 0` 时 `S_K = 0`，原结论于是就是 `|mainTerm| ≤ C·log N𝔮`。
-/

/-- **反例第二步**：若原定理的结论在 `w ≡ 0` 下成立，则主项被 `C·log N𝔮` 控制。 -/
theorem abs_mainTerm_le_of_conclusion_zero_w
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayChar K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayChar K q))
    (h : Theorem11FinalConclusion K hfin hFt hDec (zeroW K)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |mainTermRaw K q| ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  obtain ⟨C, hC, Q0, hQ0, hb⟩ := h
  refine ⟨C, hC, Q0, hQ0, ?_⟩
  intro q hq hN
  have h1 := hb q hq hN
  have hSK : SK K q (@nonPrincipalChars K _ _ q (hFt q) (hDec q))
      (fun χ => LK K (zeroW K q χ)) = 0 :=
    SK_eq_zero_of_w_zero K q _ (fun q χ => zeroW K q χ) (fun q χ => rfl)
  rw [hSK, zero_sub, abs_neg, mainTerm_eq_mainTermRaw] at h1
  exact h1

/-- **反例的第三步（具名输入）**：主项沿理想序列无界（相对 `log N𝔮`）。

这就是「原语句矛盾」的唯一数论内容。它的数学依据（未在本工程形式化）：
取 `𝔮 = 𝔭ᵏ`，`N𝔭` 固定，则

- `φ_K(𝔭ᵏ)/N𝔭ᵏ = 1 − 1/N𝔭`（与 `k` 无关），`log N𝔮 = k·log N𝔭 → ∞`，
- `η_𝔮² = (λ_K(1−1/N𝔭)(k log N𝔭 + Σ_𝔭))² → ∞`，
- 论文的 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K` 使 `h_𝔮·ζ_K(2)·E(𝔮) ≍ N𝔮 → ∞`。

两项分别发散，所以 `|mainTerm| / log N𝔮 → ∞`。 -/
def MainTermUnbounded : Prop :=
  ∀ C : ℝ, 0 < C → ∀ Q0 : ℝ, 2 ≤ Q0 →
    ∃ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      Q0 ≤ (Ideal.absNorm q : ℝ) ∧
        C * Real.log (Ideal.absNorm q : ℝ) < |mainTermRaw K q|

/-- `MainTermUnbounded` 就是「`|mainTerm| ≤ C·log N𝔮` 有界」的否定。 -/
theorem not_bound_of_mainTermUnbounded (hU : MainTermUnbounded K) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
        ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
          |mainTermRaw K q| ≤ C * Real.log (Ideal.absNorm q : ℝ)) := by
  rintro ⟨C, hC, Q0, hQ0, hbound⟩
  obtain ⟨q, hq, hN, hgt⟩ := hU C hC Q0 hQ0
  exact (not_le.mpr hgt) (hbound q hq hN)

/-- **反例结论**：`w ≡ 0` 使原定理的结论为假。 -/
theorem not_conclusion_zero_w
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayChar K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayChar K q))
    (hU : MainTermUnbounded K) :
    ¬ Theorem11FinalConclusion K hfin hFt hDec (zeroW K) :=
  fun h => not_bound_of_mainTermUnbounded K hU
    (abs_mainTerm_le_of_conclusion_zero_w K hfin hFt hDec h)

/-- **原语句为假的核心**：`w` 那一段量化是假的。

原语句对**每个**满足 `hw` 的 `w` 断言结论；而 `w ≡ 0` 满足 `hw`，
却使结论为假。这就是原假命题的根因：`w` 没有被钉成特征求值。

（完整的 `¬` 原语句见 `not_Theorem11FinalStatement_of_unbounded`；缺口见「已知边界」。） -/
theorem not_forall_w_of_unbounded
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayChar K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayChar K q))
    (hU : MainTermUnbounded K) :
    ¬ (∀ (w : ∀ (q : Ideal (𝓞 K)), RayChar K q → Ideal (𝓞 K) → ℂ),
        (∀ (q : Ideal (𝓞 K)) (χ : RayChar K q) (I : Ideal (𝓞 K)), ‖w q χ I‖ ≤ 1) →
        Theorem11FinalConclusion K hfin hFt hDec w) := by
  intro hAll
  exact not_conclusion_zero_w K hfin hFt hDec hU
    (hAll (zeroW K) (fun q χ I => zeroW_norm_le_one K q χ I))

/-- **反例（带显式参数）**：固定 `K` 与假设包（`hfin`、`hFt`、`hDec`）后，
只要主项无界，原语句的 `w`-量化就是假的。

这是本文件对「原语句是假命题」给出的最强形式化：
其它参数（`G`、`D`、`h2`）在结论里不出现，可以取任意值
（`moduleGTrivial`、`moduleDTrivial`），故不构成障碍。 -/
theorem theorem_1_1_final_false_of_unbounded
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayChar K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayChar K q))
    (hU : MainTermUnbounded K) :
    ¬ (∀ (w : ∀ (q : Ideal (𝓞 K)), RayChar K q → Ideal (𝓞 K) → ℂ),
        (∀ (q : Ideal (𝓞 K)) (χ : RayChar K q) (I : Ideal (𝓞 K)), ‖w q χ I‖ ≤ 1) →
        Theorem11FinalConclusion K hfin hFt hDec w) :=
  not_forall_w_of_unbounded K hfin hFt hDec hU

/-- **原语句本身**（完整量化形式）。

假设表与结论和 `theorem_1_1_final` 逐字对应：
`hfin`、`G`、`D`、`h2`、`w`、`hw`、`hFt`、`hDec` 全部量化，
结论是 `Theorem11FinalConclusion`。 -/
def Theorem11FinalStatement : Prop :=
  ∀ (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (_G : ModuleG K) (_D : ModuleD K) (_h2 : Module.finrank ℚ K = 2)
    (w : ∀ (q : Ideal (𝓞 K)), RayChar K q → Ideal (𝓞 K) → ℂ)
    (_hw : ∀ (q : Ideal (𝓞 K)) (χ : RayChar K q) (I : Ideal (𝓞 K)), ‖w q χ I‖ ≤ 1)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayChar K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayChar K q)),
    Theorem11FinalConclusion K hfin hFt hDec w

/-- **反例（最接近「`¬` 原语句」的形式）**：只要
`K` 的假设包能给出见证（`hfin`、`h2`、`hFt`、`hDec`），且主项无界，
则 `Theorem11FinalStatement K` 是**假**的。

`G`、`D` 用幽灵实例 `moduleGTrivial`、`moduleDTrivial` 填，`w` 取 `zeroW`，
`hw` 由 `zeroW_norm_le_one` 提供。

也就是说，完整的 `¬ theorem_1_1_final` 只剩一件事没做：
为某个具体的二次数域 `K` 造出 `hfin`、`h2`、`hFt`、`hDec` 这四个见证
（它们在数学上都成立，但 `hfin`、`hFt` 在本工程里还没有 Lean 证明）。 -/
theorem not_Theorem11FinalStatement_of_unbounded
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (h2 : Module.finrank ℚ K = 2)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayChar K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayChar K q))
    (hU : MainTermUnbounded K) :
    ¬ Theorem11FinalStatement K := by
  intro h
  exact not_conclusion_zero_w K hfin hFt hDec hU
    (h hfin (moduleGTrivial K) (moduleDTrivial K) h2 (zeroW K)
      (fun q χ I => zeroW_norm_le_one K q χ I) hFt hDec)

/-! ## 五、把主项写成「主部 − η_𝔮²」

这一步把 `mainTerm` 的第二项和工程里已有的 `eta`（论文的 `η_𝔮`）接上，
说明反例的数论内容就是 `η_𝔮²`（以及主部）沿 `𝔭ᵏ` 发散。
-/

/-- `mainTermRaw` 正是「主部 − η_𝔮²」。 -/
theorem mainTermRaw_eq_firstTerm_sub_etaSq (q : Ideal (𝓞 K)) :
    mainTermRaw K q
      = (rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q - (eta K q) ^ 2 := by
  rw [mainTermRaw, eta]
  ring

/-- 实分析的初等事实：`b ≥ 0` 时 `b − |a| ≤ |a − b|`。 -/
theorem etaSq_sub_abs_le_abs_sub {a b : ℝ} (hb : 0 ≤ b) : b - |a| ≤ |a - b| := by
  have htri : b ≤ |b - a| + |a| := by
    have h := abs_add_le (b - a) a
    rw [sub_add_cancel] at h
    rwa [abs_of_nonneg hb] at h
  rw [abs_sub_comm] at htri
  linarith

/-- **`η_𝔮²` 与主项的关系**：`η_𝔮² − |主部| ≤ |mainTerm|`。

所以只要某条序列上 `η_𝔮²` 比主部与 `C·log N𝔮` 都增长得快（论文里
`η_𝔮² ≍ k²`，而 `C·log N𝔮 ≍ k`），`MainTermUnbounded` 就成立。 -/
theorem etaSq_sub_first_le_abs_mainTermRaw (q : Ideal (𝓞 K)) :
    (eta K q) ^ 2 - |(rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q|
      ≤ |mainTermRaw K q| := by
  rw [mainTermRaw_eq_firstTerm_sub_etaSq]
  exact etaSq_sub_abs_le_abs_sub (sq_nonneg (eta K q))

/-- 对偶方向的下界：`|主部| − η_𝔮² ≤ |mainTerm|`。 -/
theorem abs_mainTermRaw_ge_firstTerm_sub_etaSq (q : Ideal (𝓞 K)) :
    |(rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q| - (eta K q) ^ 2
      ≤ |mainTermRaw K q| := by
  rw [mainTermRaw_eq_firstTerm_sub_etaSq]
  have h := abs_abs_sub_abs_le_abs_sub
    ((rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q) ((eta K q) ^ 2)
  rw [abs_of_nonneg (sq_nonneg (eta K q))] at h
  set c : ℝ := |(rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q| - (eta K q) ^ 2
    with hc
  exact le_trans (le_abs_self c) h

/-- **发散途径一（`η_𝔮²` 无界）**：若沿某序列 `η_𝔮²` 超过
「主部 + `C·log N𝔮`」，则 `MainTermUnbounded`。

这就是「`η_𝔮²` 无界 ⟹ 与原结论矛盾」那一步的准确形式：
真正需要的是 `η_𝔮²` 超过 `C·log N𝔮 + 主部`，而不是单独无界
（否则主部可能把它抵消掉）。 -/
theorem MainTermUnbounded_of_eta_dominates
    (h : ∀ C : ℝ, 0 < C → ∀ Q0 : ℝ, 2 ≤ Q0 →
      ∃ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) ∧
        C * Real.log (Ideal.absNorm q : ℝ)
            + |(rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q|
          < (eta K q) ^ 2) :
    MainTermUnbounded K := by
  intro C hC Q0 hQ0
  obtain ⟨q, hq, hN, hlt⟩ := h C hC Q0 hQ0
  refine ⟨q, hq, hN, ?_⟩
  have hge := etaSq_sub_first_le_abs_mainTermRaw K q
  linarith

/-- **发散途径二（主部 `≍ N𝔮` 发散）**：若沿某序列主部超过
「`η_𝔮²` + `C·log N𝔮`」，则 `MainTermUnbounded`。

按论文 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`，取 `𝔮 = 𝔭ᵏ` 时主部
`h_𝔮·ζ_K(2)·E(𝔮) ≍ N𝔮`，增长比 `η_𝔮² ≍ k²` 快得多，所以
**实际起支配作用的是这条途径**。 -/
theorem MainTermUnbounded_of_firstTerm_dominates
    (h : ∀ C : ℝ, 0 < C → ∀ Q0 : ℝ, 2 ≤ Q0 →
      ∃ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) ∧
        C * Real.log (Ideal.absNorm q : ℝ) + (eta K q) ^ 2
          < |(rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q|) :
    MainTermUnbounded K := by
  intro C hC Q0 hQ0
  obtain ⟨q, hq, hN, hlt⟩ := h C hC Q0 hQ0
  refine ⟨q, hq, hN, ?_⟩
  have hge := abs_mainTermRaw_ge_firstTerm_sub_etaSq K q
  linarith

/-! ## 六、修正版：把 `w` 钉成特征求值 -/

/-- **修正后的「`w`」**：理想 `I` 上的特征值 `χ(rayClassOfIdeal K q I)`。

这正是论文里的 `χ(𝔞)`：`L_K(1,χ) = lim Σ_{N𝔞≤T} χ(𝔞)/N𝔞`。
原语句把这里换成任意函数 `w q χ`，是假命题的根因。 -/
noncomputable def pinnedW (q : Ideal (𝓞 K)) (χ : RayCharCorrect K q) :
    Ideal (𝓞 K) → ℂ :=
  fun I => (χ (rayClassOfIdeal K q I) : ℂ)

@[simp] theorem pinnedW_apply (q : Ideal (𝓞 K)) (χ : RayCharCorrect K q)
    (I : Ideal (𝓞 K)) : pinnedW K q χ I = (χ (rayClassOfIdeal K q I) : ℂ) := rfl

/-- **修正后被排除的反例**：`pinnedW` 的每个取值都是 `ℂˣ` 的元素，故非零。

原反例靠 `w ≡ 0`；在修正版里每个 `I` 上都有 `‖pinnedW K q χ I‖ ≠ 0`，
所以「`w ≡ 0`」不再合法。 -/
theorem pinnedW_apply_ne_zero (q : Ideal (𝓞 K)) (χ : RayCharCorrect K q)
    (I : Ideal (𝓞 K)) : pinnedW K q χ I ≠ 0 := by
  rw [pinnedW_apply]
  exact Units.ne_zero (χ (rayClassOfIdeal K q I))

/-- 更强的形式：`pinnedW K q χ` 作为函数不是零函数。 -/
theorem pinnedW_ne_zero (q : Ideal (𝓞 K)) (χ : RayCharCorrect K q) :
    pinnedW K q χ ≠ 0 := by
  intro h
  have h0 : pinnedW K q χ (⊤ : Ideal (𝓞 K)) = 0 := by rw [h]; rfl
  exact pinnedW_apply_ne_zero K q χ ⊤ h0

/-- **修正版定理 1.1 的最终形状**（本文件不直接证明它，只证明它可由四项估计推出）。

与原语句的区别：

| | 原语句 | 本命题 |
|---|---|---|
| `w` | 任意函数，只要求 `‖w‖ ≤ 1` | **没有自由 `w`**：取 `pinnedW K q χ` |
| `hfin` | 显式前提 | 去掉（`mainTermCorrect` 不取有限性证明；且该群定义本身待修） |
| `G`、`D` | 幽灵参数 | 去掉 |
| `hw` | 显式前提 | 去掉（被钉死的取值取代） |

其余形状（`∃ C > 0, ∃ Q0 ≥ 2, ∀ q ≠ ⊥, Q0 ≤ N𝔮 → |S_K − mainTerm| ≤ C·log N𝔮`）
与原语句逐字一致。 -/
def Theorem11FinalCorrectedStatement : Prop :=
  ∀ (_h2 : Module.finrank ℚ K = 2)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q)),
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (pinnedW K q χ))
          - mainTermCorrect K q| ≤ C * Real.log (Ideal.absNorm q : ℝ)

/-- **定理 1.1（修正版），以论文 §5 的四项估计为显式前提。**

`hEst` 就是论文的 `S_K(𝔮) = I_1 + I_2 + I_3 + I_4` 加四项估计
（主项 + 三条余项，常数只依赖 `K`）。证明**直接复用**
`FinalAssembly.theorem_1_1_final_correct_of_estimates`：
把它的自由参数 `w` 实例化为 `pinnedW` 即可，不需要任何新的数学。

这一行实例化就是整个修正：**原语句假在 `w` 自由，修正版把 `w` 钉成特征求值。** -/
theorem theorem_1_1_final_corrected
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hEst : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (pinnedW K q χ))
          = I1 + I2 + I3 + I4 ∧
        |I1 - mainTermCorrect K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (pinnedW K q χ))
            - mainTermCorrect K q|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) :=
  theorem_1_1_final_correct_of_estimates K
    (fun q χ I => (χ (rayClassOfIdeal K q I) : ℂ)) hFt hDec C1 C2 C3 C4
    hC1 hC2 hC3 hC4 hEst

/-- 四项估计（对每个实例选择一致地存在常数）推出修正版的最终形状。 -/
theorem Theorem11FinalCorrectedStatement_of_estimates
    (hEst : ∀ (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
              (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q)),
      ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧ 0 ≤ C4 ∧
        ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
          ∃ I1 I2 I3 I4 : ℝ,
            @SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (pinnedW K q χ))
              = I1 + I2 + I3 + I4 ∧
            |I1 - mainTermCorrect K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
            |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
            |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
            |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    Theorem11FinalCorrectedStatement K := by
  intro _h2 hFt hDec
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfour⟩ := hEst hFt hDec
  exact theorem_1_1_final_corrected K hFt hDec C1 C2 C3 C4 hC1 hC2 hC3 hC4 hfour

/-! ## 七、公理审计

预期只出现 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`。
**不应出现 `sorryAx`**——本文件没有用任何 `sorry` / `admit` / 自定义公理。 -/

#print axioms RayClassHeckeMoment.Pchi_zero
#print axioms RayClassHeckeMoment.LK_zero
#print axioms RayClassHeckeMoment.SK_eq_zero_of_w_zero
#print axioms RayClassHeckeMoment.mainTerm_eq_mainTermRaw
#print axioms RayClassHeckeMoment.abs_mainTerm_le_of_conclusion_zero_w
#print axioms RayClassHeckeMoment.not_bound_of_mainTermUnbounded
#print axioms RayClassHeckeMoment.not_conclusion_zero_w
#print axioms RayClassHeckeMoment.not_forall_w_of_unbounded
#print axioms RayClassHeckeMoment.theorem_1_1_final_false_of_unbounded
#print axioms RayClassHeckeMoment.not_Theorem11FinalStatement_of_unbounded
#print axioms RayClassHeckeMoment.mainTermRaw_eq_firstTerm_sub_etaSq
#print axioms RayClassHeckeMoment.etaSq_sub_first_le_abs_mainTermRaw
#print axioms RayClassHeckeMoment.abs_mainTermRaw_ge_firstTerm_sub_etaSq
#print axioms RayClassHeckeMoment.MainTermUnbounded_of_eta_dominates
#print axioms RayClassHeckeMoment.MainTermUnbounded_of_firstTerm_dominates
#print axioms RayClassHeckeMoment.pinnedW_apply_ne_zero
#print axioms RayClassHeckeMoment.pinnedW_ne_zero
#print axioms RayClassHeckeMoment.theorem_1_1_final_corrected
#print axioms RayClassHeckeMoment.Theorem11FinalCorrectedStatement_of_estimates

end RayClassHeckeMoment

open Ideal NumberField
open scoped BigOperators ComplexConjugate


/-
# 定理 1.1 的最终收尾

本文件是定理 1.1 收尾的**最后一层**。它做两件事：

1. **把引理 2.1 的计数级结论桥接到调和和级**（论文第 482–494 行的
   Abel 分部求和）。这是 `HestData.hdelta` 的数学内容：
   逐类计数误差 `E_C(x) = O_K(√(x/Q) + 1)` 推出逐类调和和
   `U_C(Y) − U_C(X) = c_𝔮·log(Y/X) + O_K(1/Q)`。
2. **把 `PX`、`PY`、`RX`、`RY` 用工程里已有的 `Pchi`/`Rchi` 具体构造出来**，
   并接上 `hest_of_data` 与
   `FinalAssembly.theorem_1_1_final_correct_of_estimates`。

## 状态

- 本文件不含 `sorry`、`admit` 或自定义公理。
- 引理 2.1 的计数级结论由 `lemma21-final` 提供；本文件把它作为显式命名的输入。
- 模块 G、模块 D、模块 F 的结论（`hG`/`hD`/`hKb`/`hRXb`/`hRYb`）与四个系数比较
  仍是显式输入；它们分别对应论文的模块 G、D、F。

## 旧语句为什么是假的

旧的 `theorem_1_1_final_correct` 与 `theorem_1_1_final` 按现在的写法是假的，不能证明。
原因：`w : ∀ q, RayCharCorrect K q → Ideal (𝓞 K) → ℂ` 是**完全自由**的，
只要求 `‖w q χ I‖ ≤ 1`。取 `w ≡ 0`，则 `P_χ(T) ≡ 0`，故 `LK = 0`、`S_K = 0`；
而主项 `mainTermCorrect K q` 沿 `q = 𝔭^k` 增长（`h_𝔮 ≍ N𝔮`，`η_𝔮² = O(log²Q)`），
所以结论 `|0 − mainTerm| ≤ C·log Q` 不可能对所有大的 `𝔮` 成立。

正确的语句必须把 `w` 钉死成特征求值：
`w q χ I = χ (rayClassOfIdeal K q I)`。本文件给出的 `theorem_1_1_with_paper_w`
用的是这个修正后的假设；修正只改 `w` 的约束，不改任何数学内容。

## 关键结论（务必先读）

1. **`rayClassGroupCorrect K q = J/P_𝔮` 对 `q ≠ ⊥` 是无限群。**
   证明是初等的：设 `𝔭 | q`。`P_𝔮` 中元素的 `𝔭`-进赋值恒为 `0`
   （`IsOneMod` 的定义直接给出 `p.valuation K α = 1`，即单位），
   而分式理想 `𝔭ⁿ` 的赋值是 `n`；所以 `v_𝔭` 给出满射
   `J/P_𝔮 → ℤ`，群无限。于是 `RayClassFiniteCorrect K q`（= `Finite …`）是**假命题**。
   连带后果：
   - 旧框架的 `theorem_1_1_final_correct` 假设不可满足，
     定理是**空洞真**。形式上可以靠「假设矛盾」证出它，但那不证明任何数学；
   - 所有需要 `Fintype (rayClassGroupCorrect K q)` 的定理
     （`hest_of_data`、`theorem_1_1_from_counts`）同样空洞。
   要得到有实质内容的结论，必须把群改成标准定义 `I(𝔮)/P_𝔮`（只取与 `𝔮` 互素的分式理想）。
2. **旧的 `theorem_1_1_final` 是假命题，不能证明。**
   取 `w ≡ 0`（满足 `‖w‖ ≤ 1`），则 `P_χ(T) ≡ 0`、`LK = 0`、`S_K = 0`；
   而取 `q = 𝔭^k` 时 `φ_K(q)/Q ≥ 1/2`、`log Q = k log N𝔭`，
   故 `η_𝔮² ≳ (k log N𝔭)²` 无界，结论 `|0 − mainTerm| ≤ C log Q` 不成立。
   正确语句必须加上 `w q χ I = χ (rayClassOfIdeal K q I)` 之类的约束。

## 本文件真正证明了什么

1. **`abel_bridge`（论文第 482–494 行的 Abel 分部求和）**：
   计数误差 `|A(n) − c·n| ≤ K(√(n/Q)+1)` 推出逐类调和和
   `|U(N) − U(M) − c log(N/M)| ≤ (K+|c|)·16B/Q`。
   分解为 `harmSum_eq_main_add_tail`、`harmMain_sub_log_bound`、
   `sum_inv_mul_sqrt_le`、`harmTail_diff_bound` 四条纯分析引理。
2. **`HestDataFromCounts.toHestData`**：把 `HestData` 的 `hdelta`/`he` 换成
   引理 2.1 的计数级假设，其余字段保持不变；`hdelta` 由 `abel_bridge` 推出。
3. **`theorem_1_1_from_counts`**：定理 1.1 的最终不等式，输入是计数级数据。

## 仍然缺什么

- 模块 G（`Σ_C U_C(X)²` 逼近 `ζ_K(2)E_𝔮`）、模块 D（`H_𝔮(X)` 逼近 `η_𝔮`）、
  模块 F（`R_χ` 的尾项界）的结论仍是 `HestDataFromCounts` 的字段，
  即论文里的具名中间结论；
- `PX`、`PY`、`RX`、`RY` 用 `Pchi`/`Rchi` 的具体构造**没有做**（需要 `w` 钉死成特征求值，
  再用 `sum_eq_sum_fibers` 按射线类重排）；
- 四个系数比较 `hc1`–`hc4` 仍是输入；
- 见上：`rayClassGroupCorrect` 的定义需要修正，否则上面一切都只对空前提成立。
-/

namespace RayClassHeckeMoment



/-! ## 一、抽象 Abel 桥接：计数误差 ⇒ 调和和的区间误差

这一节与数域无关，是纯实数列的分析。设 `b : ℕ → ℝ` 是「范数恰为 `k+1` 的对象个数」，
记

```
A(N) = Σ_{k<N} b(k)                        （范数 ≤ N 的计数）
U(N) = Σ_{k<N} b(k)/(k+1)                  （范数 ≤ N 的调和和）
H(N) = Σ_{k<N} 1/(k+1)                     （调和级数）
```

若 `|A(N) − c·N| ≤ K·(√(N/Q) + 1)`（引理 2.1 的计数误差），且截断点
`M ≥ Q/B`（即 `X ≍ Q`），则

```
|U(N) − U(M) − c·log(N/M)| ≤ (K·(3B + 5√B) + |c|·B)/Q。
```

这正是论文 (class-harmonic-interval) 的 `O_K(Q⁻¹)`。 -/

/-- 范数 `≤ N` 的计数。 -/
noncomputable def partialCount (b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, b k

/-- 范数 `≤ N` 的调和和。 -/
noncomputable def harmSum (b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, b k / ((k : ℝ) + 1)

/-- 前 `N` 项调和级数。 -/
noncomputable def harmMain (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹

/-- 误差项的闭合形式（Abel 恒等式的余项）。 -/
noncomputable def harmTail (b : ℕ → ℝ) (c : ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N,
      (partialCount b (k + 1) - c * ((k : ℝ) + 1))
        / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
    + (partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1)

/-- 计数序列的下一项。 -/
theorem partialCount_succ (b : ℕ → ℝ) (N : ℕ) :
    partialCount b (N + 1) = partialCount b N + b N := by
  simp [partialCount, Finset.sum_range_succ]

/-- 调和级数的递推。 -/
theorem harmMain_succ (N : ℕ) :
    harmMain (N + 1) = harmMain N + ((N : ℝ) + 1)⁻¹ := by
  simp [harmMain, Finset.sum_range_succ]

/-- Abel 余项的递推：每加一项，余项增加 `(b N − c)/(N+1)`。 -/
theorem harmTail_succ (b : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    harmTail b c (N + 1)
      = harmTail b c N + (b N - c) / ((N : ℝ) + 1) := by
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hN2 : ((N : ℝ) + 2) ≠ 0 := by positivity
  have hN12 : ((N : ℝ) + 1) * ((N : ℝ) + 2) ≠ 0 := mul_ne_zero hN hN2
  set S : ℝ := ∑ k ∈ Finset.range N,
      (partialCount b (k + 1) - c * ((k : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
    with hS
  set A : ℝ := partialCount b N with hA
  have hstep : partialCount b (N + 1) = A + b N := by
    rw [hA, partialCount_succ]
  have hL : (A + b N - c * ((N : ℝ) + 1)) / (((N : ℝ) + 1) * ((N : ℝ) + 2))
      + (A + b N - c * ((N : ℝ) + 1)) / ((N : ℝ) + 2)
      = (A + b N - c * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
    field_simp
    ring
  have hR : (A - c * (N : ℝ)) / ((N : ℝ) + 1) + (b N - c) / ((N : ℝ) + 1)
      = (A + b N - c * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
    field_simp
    ring
  have hLHS : harmTail b c (N + 1)
      = S + ((A + b N - c * ((N : ℝ) + 1)) / (((N : ℝ) + 1) * ((N : ℝ) + 2))
          + (A + b N - c * ((N : ℝ) + 1)) / ((N : ℝ) + 2)) := by
    unfold harmTail
    rw [Finset.sum_range_succ, hstep, ← hS]
    push_cast
    ring
  have hRHS : harmTail b c N + (b N - c) / ((N : ℝ) + 1)
      = S + (A - c * (N : ℝ)) / ((N : ℝ) + 1) + (b N - c) / ((N : ℝ) + 1) := by
    unfold harmTail
    rw [← hS, ← hA]
  rw [hLHS, hRHS, hL, ← hR]
  ring

/-- **Abel 恒等式**：`U(N) = c·H(N) + 余项`。

这是论文 (class-harmonic-interval) 的代数核心：把按对象的调和和换成
「部分计数 × 1/(j(j+1))」，主项正好是 `c·H(N)`，误差项里只剩 `A(j) − c·j`。 -/
theorem harmSum_eq_main_add_tail (b : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    harmSum b N = c * harmMain N + harmTail b c N := by
  induction N with
  | zero => simp [harmSum, harmMain, harmTail, partialCount]
  | succ N ih =>
    have hsucc : harmSum b (N + 1) = harmSum b N + b N / ((N : ℝ) + 1) := by
      simp [harmSum, Finset.sum_range_succ]
    rw [hsucc, ih, harmMain_succ, harmTail_succ]
    have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-! ### 1.1 调和级数与对数：`|H(N) − H(M) − log(N/M)| ≤ 1/M` -/

/-- 望远镜求和：`Σ_{k<n} (f k − f (k+1)) = f 0 − f n`。 -/
theorem sum_range_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- `1/(n+1) ≤ log((n+1)/n)`（`n ≥ 1`）。 -/
theorem inv_succ_le_log_ratio {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) + 1))⁻¹ ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have harg : (((n : ℝ) + 1) / (n : ℝ)) = ((n : ℝ) / ((n : ℝ) + 1))⁻¹ := by
    field_simp
  rw [harg, Real.log_inv]
  have hlt : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hle := Real.log_le_sub_one_of_pos hlt
  have hval : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(((n : ℝ) + 1)⁻¹) := by
    field_simp
    ring
  linarith

/-- `log((n+1)/n) ≤ 1/n`（`n ≥ 1`）。 -/
theorem log_ratio_le_inv {n : ℕ} (hn : 1 ≤ n) :
    Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ ((n : ℝ))⁻¹ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  have hle := Real.log_le_sub_one_of_pos hx
  have hval : ((n : ℝ) + 1) / (n : ℝ) - 1 = ((n : ℝ))⁻¹ := by
    field_simp
    ring
  linarith

/-- 对数望远镜：`log((M+n)/M) = Σ_{k<n} (log((M+k+1)) − log(M+k))`。 -/
theorem log_telescope (M : ℕ) : ∀ n : ℕ,
    Real.log (((M + n : ℕ) : ℝ)) - Real.log ((M : ℝ))
      = ∑ k ∈ Finset.range n,
          (Real.log ((((M + k : ℕ) : ℝ) + 1)) - Real.log (((M + k : ℕ) : ℝ))) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hc : (((M + (n + 1) : ℕ) : ℝ)) = (((M + n : ℕ) : ℝ)) + 1 := by
      push_cast
      ring
    rw [hc]
    ring

/-- **调和级数与对数**：`|H(N) − H(M) − log(N/M)| ≤ 1/M`（`1 ≤ M ≤ N`）。

证明用逐项比较 `1/(j+1) ≤ log((j+1)/j) ≤ 1/j` 再加望远镜求和；
误差恰是 `1/M − 1/N`，这正是论文里 `X ≍ Q` 时误差为 `O_K(Q⁻¹)` 的来源。 -/
theorem harmMain_sub_log_bound {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |harmMain N - harmMain M - Real.log ((N : ℝ) / (M : ℝ))| ≤ (M : ℝ)⁻¹ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans hM hMN
    exact_mod_cast this
  -- 差值写成区间和
  have hdiff : harmMain N - harmMain M
      = ∑ k ∈ Finset.range (N - M), ((((M + k : ℕ) : ℝ)) + 1)⁻¹ := by
    have hcast : M + (N - M) = N := Nat.add_sub_cancel' hMN
    calc harmMain N - harmMain M
        = harmMain (M + (N - M)) - harmMain M := by rw [hcast]
      _ = ∑ k ∈ Finset.range (N - M), ((((M + k : ℕ) : ℝ)) + 1)⁻¹ := by
          unfold harmMain
          rw [Finset.sum_range_add]
          ring
  -- 对数写成同一个区间上的望远镜
  have hlog : Real.log ((N : ℝ) / (M : ℝ))
      = ∑ k ∈ Finset.range (N - M),
          (Real.log ((((M + k : ℕ) : ℝ) + 1)) - Real.log (((M + k : ℕ) : ℝ))) := by
    rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hMpos)]
    have h := log_telescope M (N - M)
    have hcast : (((M + (N - M) : ℕ) : ℝ)) = (N : ℝ) := by
      rw [Nat.add_sub_cancel' hMN]
    rw [hcast] at h
    exact h
  -- 把差写成逐项和
  have key : Real.log ((N : ℝ) / (M : ℝ)) - (harmMain N - harmMain M)
      = ∑ k ∈ Finset.range (N - M),
          (Real.log ((((M + k : ℕ) : ℝ) + 1) / (((M + k : ℕ) : ℝ)))
            - ((((M + k : ℕ) : ℝ)) + 1)⁻¹) := by
    rw [hlog, hdiff, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hpos1 : (0 : ℝ) < (((M + k : ℕ) : ℝ)) := by
      have h1 : 1 ≤ M + k := le_trans hM (Nat.le_add_right M k)
      exact_mod_cast h1
    have hpos2 : (0 : ℝ) < (((M + k : ℕ) : ℝ)) + 1 := by linarith
    rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
  -- 下界：每一项非负
  have hlower : 0 ≤ Real.log ((N : ℝ) / (M : ℝ)) - (harmMain N - harmMain M) := by
    rw [key]
    apply Finset.sum_nonneg
    intro k hk
    have hn : 1 ≤ M + k := le_trans hM (Nat.le_add_right M k)
    have h := inv_succ_le_log_ratio (n := M + k) hn
    linarith
  -- 上界：每项 ≤ `1/(M+k) − 1/(M+k+1)`，望远镜
  have hupper : Real.log ((N : ℝ) / (M : ℝ)) - (harmMain N - harmMain M) ≤ (M : ℝ)⁻¹ := by
    rw [key]
    calc ∑ k ∈ Finset.range (N - M),
          (Real.log ((((M + k : ℕ) : ℝ) + 1) / (((M + k : ℕ) : ℝ)))
            - ((((M + k : ℕ) : ℝ)) + 1)⁻¹)
        ≤ ∑ k ∈ Finset.range (N - M),
            (((((M + k : ℕ) : ℝ))⁻¹) - ((((M + k : ℕ) : ℝ)) + 1)⁻¹) := by
          apply Finset.sum_le_sum
          intro k hk
          have hn : 1 ≤ M + k := le_trans hM (Nat.le_add_right M k)
          have h := log_ratio_le_inv (n := M + k) hn
          linarith
      _ = ((M : ℝ)⁻¹) - ((N : ℝ)⁻¹) := by
          have hfun : (fun k : ℕ => ((((M + k : ℕ) : ℝ))⁻¹) - ((((M + k : ℕ) : ℝ)) + 1)⁻¹)
              = (fun k : ℕ => ((((M + k : ℕ) : ℝ))⁻¹) - ((((M + (k + 1) : ℕ) : ℝ))⁻¹)) := by
            funext k
            have hstep : (((M + (k + 1) : ℕ) : ℝ)) = (((M + k : ℕ) : ℝ)) + 1 := by
              push_cast
              ring
            rw [hstep]
          rw [hfun, sum_range_telescope]
          have hcast : (((M + (N - M) : ℕ) : ℝ)) = (N : ℝ) := by
            rw [Nat.add_sub_cancel' hMN]
          rw [Nat.add_zero, hcast]
      _ ≤ ((M : ℝ)⁻¹) := by
          have : 0 ≤ ((N : ℝ)⁻¹) := by positivity
          linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith
/-! ### 1.2 平方根分母的估计 -/

/-- **逐项估计**：`1/(j√j) ≤ 3(1/√(j−1) − 1/√j)`（`j = m+1`, `m ≥ 1`）。

等价形式：`√(j(j−1)) + (j−1) ≤ 3j`，只需 `√(j(j−1)) ≤ j`。 -/
theorem inv_mul_sqrt_le_sub (m : ℕ) (hm : 1 ≤ m) :
    (((m : ℝ) + 1))⁻¹ * (Real.sqrt (((m : ℝ) + 1)))⁻¹
      ≤ 3 * ((Real.sqrt ((m : ℝ)))⁻¹ - (Real.sqrt (((m : ℝ) + 1)))⁻¹) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set j : ℝ := (m : ℝ) + 1 with hj
  have hj0 : (0 : ℝ) < j := by linarith
  set u : ℝ := Real.sqrt j with hu
  set v : ℝ := Real.sqrt ((m : ℝ)) with hv
  have hu0 : 0 < u := Real.sqrt_pos.mpr hj0
  have hv0 : 0 < v := Real.sqrt_pos.mpr hm0
  have hu2 : u ^ 2 = j := Real.sq_sqrt hj0.le
  have hv2 : v ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
  have hdiff : u - v = 1 / (u + v) := by
    have h1 : (u - v) * (u + v) = 1 := by
      have h2 : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
      rw [h2, hu2, hv2, hj]
      ring
    have h2 : u + v ≠ 0 := by positivity
    field_simp
    linarith
  have hkey1 : (((m : ℝ) + 1))⁻¹ * (Real.sqrt (((m : ℝ) + 1)))⁻¹ = 1 / (j * u) := by
    rw [show ((m : ℝ) + 1) = j from hj.symm,
      show Real.sqrt ((m : ℝ) + 1) = u from by rw [show ((m : ℝ) + 1) = j from hj.symm, ← hu]]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hkey2 : 3 * ((Real.sqrt ((m : ℝ)))⁻¹ - (Real.sqrt (((m : ℝ) + 1)))⁻¹)
      = 3 / ((u + v) * u * v) := by
    rw [hv, hu]
    rw [show v⁻¹ - u⁻¹ = (u - v) / (u * v) by
      field_simp]
    rw [hdiff]
    field_simp
    ring
  rw [hkey1, hkey2]
  have hmain : (u + v) * v ≤ 3 * j := by
    have huv : u * v = Real.sqrt (j * (m : ℝ)) := by
      rw [hu, hv, Real.sqrt_mul hj0.le]
    have hle : Real.sqrt (j * (m : ℝ)) ≤ j := by
      have hjm : j * (m : ℝ) ≤ j ^ 2 := by nlinarith [hj, hm0, hj0]
      calc Real.sqrt (j * (m : ℝ)) ≤ Real.sqrt (j ^ 2) := Real.sqrt_le_sqrt hjm
        _ = j := Real.sqrt_sq hj0.le
    nlinarith [huv, hle, hv2, hj]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < j * u)
    (by positivity : (0 : ℝ) < (u + v) * u * v)]
  have hmul := mul_le_mul_of_nonneg_right hmain hu0.le
  nlinarith [hmul]

/-- **区间平方根和**：`Σ_{j=M+1}^{N} 1/(j√j) ≤ 3/√M`。

用 `inv_mul_sqrt_le_sub` 逐项放缩成望远镜和。 -/
theorem sum_inv_mul_sqrt_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    (∑ k ∈ Finset.range (N - M),
        ((((M + k : ℕ) : ℝ) + 1)⁻¹ * (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹))
      ≤ 3 * (Real.sqrt ((M : ℝ)))⁻¹ := by
  have step : ∀ k ∈ Finset.range (N - M),
      ((((M + k : ℕ) : ℝ) + 1)⁻¹ * (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹)
        ≤ 3 * ((Real.sqrt (((M + k : ℕ) : ℝ)))⁻¹
            - (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹) := by
    intro k _
    exact inv_mul_sqrt_le_sub (M + k) (le_trans hM (Nat.le_add_right M k))
  calc (∑ k ∈ Finset.range (N - M),
        ((((M + k : ℕ) : ℝ) + 1)⁻¹ * (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹))
      ≤ ∑ k ∈ Finset.range (N - M),
          3 * ((Real.sqrt (((M + k : ℕ) : ℝ)))⁻¹
            - (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹) := Finset.sum_le_sum step
    _ = 3 * ∑ k ∈ Finset.range (N - M),
          ((Real.sqrt (((M + k : ℕ) : ℝ)))⁻¹
            - (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹) := by
        rw [Finset.mul_sum]
    _ = 3 * ((Real.sqrt ((M : ℝ)))⁻¹ - (Real.sqrt ((N : ℝ)))⁻¹) := by
        congr 1
        have hfun : (fun k : ℕ => (Real.sqrt (((M + k : ℕ) : ℝ)))⁻¹
              - (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹)
            = (fun k : ℕ => (Real.sqrt (((M + k : ℕ) : ℝ)))⁻¹
              - (Real.sqrt ((((M + (k + 1) : ℕ) : ℝ))))⁻¹) := by
          funext k
          have hcast : ((((M + k : ℕ) : ℝ) + 1)) = (((M + (k + 1) : ℕ) : ℝ)) := by
            push_cast
            ring
          rw [hcast]
        rw [hfun, sum_range_telescope]
        have hcastN : (((M + (N - M) : ℕ) : ℝ)) = (N : ℝ) := by
          rw [Nat.add_sub_cancel' hMN]
        rw [Nat.add_zero, hcastN]
    _ ≤ 3 * (Real.sqrt ((M : ℝ)))⁻¹ := by
        have : 0 ≤ (Real.sqrt ((N : ℝ)))⁻¹ := by positivity
        nlinarith

/-- **`(√Q·√M)⁻¹ ≤ B/Q`**（由 `Q ≤ B·M` 与 `B ≥ 1`）。 -/
theorem inv_sqrt_mul_le {Q M B : ℝ} (hQ : 0 < Q) (hB : 1 ≤ B) (hQM : Q ≤ B * M) :
    (Real.sqrt Q * Real.sqrt M)⁻¹ ≤ B / Q := by
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB
  have hMpos : 0 < M := by nlinarith [hQM, hQ, hBpos]
  rw [← one_div, div_le_div_iff₀ (by positivity) hQ]
  -- 目标：`1 * Q ≤ B * (√Q·√M)`
  have hs : Q / B ≤ Real.sqrt (Q * M) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [div_pow]
    rw [div_le_iff₀ (by positivity)]
    have hB2 : B ≤ B ^ 2 := by
      nlinarith [hB, mul_nonneg (le_of_lt hBpos) (show (0 : ℝ) ≤ B - 1 by linarith)]
    have hprod : 0 ≤ (B ^ 2 - B) * (M * Q) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [hQM, hQ, hprod]
  have hsqrt : Real.sqrt (Q * M) = Real.sqrt Q * Real.sqrt M := Real.sqrt_mul hQ.le M
  rw [← hsqrt]
  have hmul : B * (Q / B) ≤ B * Real.sqrt (Q * M) :=
    mul_le_mul_of_nonneg_left hs hBpos.le
  have hmul' : Q ≤ B * Real.sqrt (Q * M) := by
    rwa [mul_div_cancel₀ Q (ne_of_gt hBpos)] at hmul
  simpa using hmul'

/-- **Abel 余项的区间差**：`|R(N) − R(M)| ≤ 8KB/Q`。 -/
theorem harmTail_diff_bound (b : ℕ → ℝ) {c K Q B : ℝ}
    (hQ : 0 < Q) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hE : ∀ n : ℕ, 1 ≤ n →
      |partialCount b n - c * (n : ℝ)| ≤ K * (Real.sqrt ((n : ℝ) / Q) + 1))
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hMQ : Q ≤ B * (M : ℝ)) :
    |harmTail b c N - harmTail b c M| ≤ K * (8 * B / Q) := by
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans hM hMN
    exact_mod_cast this
  have hMQ' : ((M : ℝ))⁻¹ ≤ B / Q := by
    rw [← one_div, div_le_div_iff₀ hMpos hQ]
    nlinarith [hMQ]
  have hMQsqrt : (Real.sqrt Q * Real.sqrt ((M : ℝ)))⁻¹ ≤ B / Q :=
    inv_sqrt_mul_le hQ hB hMQ
  -- 把差写成区间和 + 两个边界项
  have hsplit : harmTail b c N - harmTail b c M
      = (∑ k ∈ Finset.range (N - M),
          (partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
            / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))
        + (partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1)
        - (partialCount b M - c * (M : ℝ)) / ((M : ℝ) + 1) := by
    unfold harmTail
    have h := Finset.sum_range_add (fun k : ℕ =>
      (partialCount b (k + 1) - c * ((k : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      M (N - M)
    rw [Nat.add_sub_cancel' hMN] at h
    rw [h]
    ring
  -- 区间和：≤ 4KB/Q
  have hsum : |∑ k ∈ Finset.range (N - M),
        (partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
          / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))|
      ≤ K * (4 * B / Q) := by
    have hterm : ∀ k ∈ Finset.range (N - M),
        |(partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
            / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))|
          ≤ K * ((Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q) + 1)
              / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))) := by
      intro k _
      have hn : 1 ≤ M + k + 1 := by omega
      have hcast : (((M + k + 1 : ℕ) : ℝ)) = (((M + k : ℕ) : ℝ)) + 1 := by
        push_cast
        ring
      have hE' := hE (M + k + 1) hn
      rw [hcast] at hE'
      have hden : (0 : ℝ) < ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)) := by
        positivity
      rw [abs_div, abs_of_pos hden]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hE' hden.le
    calc |∑ k ∈ Finset.range (N - M),
          (partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
            / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))|
        ≤ ∑ k ∈ Finset.range (N - M),
            |(partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
              / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N - M),
            K * ((Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q) + 1)
              / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))) :=
          Finset.sum_le_sum hterm
      _ = K * ∑ k ∈ Finset.range (N - M),
            ((Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q) + 1)
              / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))) := by
          rw [Finset.mul_sum]
      _ ≤ K * (4 * B / Q) := by
          apply mul_le_mul_of_nonneg_left _ hK
          have hsplit2 : (∑ k ∈ Finset.range (N - M),
              ((Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q) + 1)
                / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))))
              = (∑ k ∈ Finset.range (N - M),
                  (Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q)
                    / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))))
                + (∑ k ∈ Finset.range (N - M),
                    (1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k _
            ring
          rw [hsplit2]
          have hA : (∑ k ∈ Finset.range (N - M),
              (Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q)
                / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))) ≤ 3 * B / Q := by
            calc (∑ k ∈ Finset.range (N - M),
                (Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q)
                  / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))))
                ≤ ∑ k ∈ Finset.range (N - M),
                    ((Real.sqrt Q)⁻¹ * ((((M + k : ℕ) : ℝ) + 1)⁻¹
                      * (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹)) := by
                  apply Finset.sum_le_sum
                  intro k _
                  have hj0 : (0 : ℝ) < (((M + k : ℕ) : ℝ) + 1) := by positivity
                  have hsq : Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q)
                      = Real.sqrt ((((M + k : ℕ) : ℝ) + 1)) / Real.sqrt Q :=
                    Real.sqrt_div (le_of_lt hj0) Q
                  rw [hsq]
                  have hQ0 : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr hQ
                  have hsj : (0 : ℝ) < Real.sqrt ((((M + k : ℕ) : ℝ) + 1)) :=
                    Real.sqrt_pos.mpr hj0
                  field_simp
                  nlinarith [Real.sq_sqrt (le_of_lt hj0)]
              _ = (Real.sqrt Q)⁻¹ * ∑ k ∈ Finset.range (N - M),
                    ((((M + k : ℕ) : ℝ) + 1)⁻¹
                      * (Real.sqrt ((((M + k : ℕ) : ℝ) + 1)))⁻¹) := by
                  rw [Finset.mul_sum]
              _ ≤ (Real.sqrt Q)⁻¹ * (3 * (Real.sqrt ((M : ℝ)))⁻¹) :=
                  mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le hM hMN) (by positivity)
              _ = 3 * ((Real.sqrt Q)⁻¹ * (Real.sqrt ((M : ℝ)))⁻¹) := by ring
              _ ≤ 3 * B / Q := by
                  have heq : (Real.sqrt Q)⁻¹ * (Real.sqrt ((M : ℝ)))⁻¹
                      = (Real.sqrt Q * Real.sqrt ((M : ℝ)))⁻¹ := (mul_inv _ _).symm
                  rw [heq]
                  have h := mul_le_mul_of_nonneg_left hMQsqrt (by norm_num : (0 : ℝ) ≤ 3)
                  calc 3 * (Real.sqrt Q * Real.sqrt ((M : ℝ)))⁻¹ ≤ 3 * (B / Q) := h
                    _ = 3 * B / Q := by ring
          have hBsum : (∑ k ∈ Finset.range (N - M),
              (1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))) ≤ B / Q := by
            calc (∑ k ∈ Finset.range (N - M),
                (1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))))
                = ∑ k ∈ Finset.range (N - M),
                    ((((M + k : ℕ) : ℝ) + 1)⁻¹ - ((((M + k : ℕ) : ℝ) + 2))⁻¹) := by
                  apply Finset.sum_congr rfl
                  intro k _
                  have h1 : (0 : ℝ) < (((M + k : ℕ) : ℝ) + 1) := by positivity
                  have h2 : (0 : ℝ) < (((M + k : ℕ) : ℝ) + 2) := by positivity
                  field_simp
                  ring
              _ = (((M : ℝ) + 1)⁻¹ - ((N : ℝ) + 1)⁻¹) := by
                  have hfun : (fun k : ℕ => ((((M + k : ℕ) : ℝ) + 1)⁻¹
                        - ((((M + k : ℕ) : ℝ) + 2))⁻¹))
                      = (fun k : ℕ => ((((M + k : ℕ) : ℝ) + 1)⁻¹
                        - ((((M + (k + 1) : ℕ) : ℝ) + 1))⁻¹)) := by
                    funext k
                    have hcast : ((((M + k : ℕ) : ℝ) + 2)) = ((((M + (k + 1) : ℕ) : ℝ) + 1)) := by
                      push_cast
                      ring
                    rw [hcast]
                  rw [hfun, sum_range_telescope]
                  have hcastN : (((M + (N - M) : ℕ) : ℝ) + 1) = ((N : ℝ) + 1) := by
                    rw [Nat.add_sub_cancel' hMN]
                  rw [Nat.add_zero, hcastN]
              _ ≤ B / Q := by
                  have h1 : (((M : ℝ) + 1)⁻¹) ≤ ((M : ℝ))⁻¹ := by
                    simpa [one_div] using one_div_le_one_div_of_le hMpos
                      (show (M : ℝ) ≤ (M : ℝ) + 1 by linarith)
                  have h2 : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
                  have : (((M : ℝ) + 1)⁻¹ - ((N : ℝ) + 1)⁻¹) ≤ ((M : ℝ))⁻¹ := by linarith
                  linarith [this, hMQ']
          have hA' : (∑ k ∈ Finset.range (N - M),
              (Real.sqrt ((((M + k : ℕ) : ℝ) + 1) / Q)
                / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))) ≤ 3 * B / Q := hA
          have hsum4 : 3 * B / Q + B / Q = 4 * B / Q := by ring
          linarith [hA', hBsum, hsum4]
  -- 两个边界项：各 ≤ 2KB/Q
  have hbN : |(partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1)| ≤ K * (2 * B / Q) := by
    have hbase : |(partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1)|
        ≤ K * ((Real.sqrt ((N : ℝ) / Q) + 1) / ((N : ℝ) + 1)) := by
      have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hden]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hE N (le_trans hM hMN)) hden.le
    have hinner : (Real.sqrt ((N : ℝ) / Q) + 1) / ((N : ℝ) + 1) ≤ 2 * B / Q := by
      have h1 : Real.sqrt ((N : ℝ) / Q) / ((N : ℝ) + 1) ≤ B / Q := by
        have hsq : Real.sqrt ((N : ℝ) / Q) = Real.sqrt ((N : ℝ)) / Real.sqrt Q :=
          Real.sqrt_div (le_of_lt hNpos) Q
        rw [hsq]
        have h2 : Real.sqrt ((N : ℝ)) / Real.sqrt Q / ((N : ℝ) + 1)
            ≤ (Real.sqrt Q * Real.sqrt ((M : ℝ)))⁻¹ := by
          rw [div_div]
          rw [show (Real.sqrt Q * Real.sqrt ((M : ℝ)))⁻¹
              = 1 / (Real.sqrt Q * Real.sqrt ((M : ℝ))) from (one_div _).symm]
          rw [div_le_div_iff₀ (by positivity)
            (by positivity : (0 : ℝ) < Real.sqrt Q * Real.sqrt ((M : ℝ)))]
          have hNM : Real.sqrt ((N : ℝ)) * Real.sqrt ((M : ℝ)) ≤ (N : ℝ) + 1 := by
            have h1 : Real.sqrt ((N : ℝ)) * Real.sqrt ((M : ℝ))
                ≤ Real.sqrt ((N : ℝ)) * Real.sqrt ((N : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hMN))
                (Real.sqrt_nonneg _)
            have h2 : Real.sqrt ((N : ℝ)) * Real.sqrt ((N : ℝ)) = (N : ℝ) := by
              rw [← sq, Real.sq_sqrt (le_of_lt hNpos)]
            nlinarith
          have hQ0 : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr hQ
          have hQne : Real.sqrt Q ≠ 0 := ne_of_gt hQ0
          field_simp
          nlinarith [hNM]
        exact le_trans h2 hMQsqrt
      have h2 : 1 / ((N : ℝ) + 1) ≤ B / Q := by
        have h3 : 1 / ((N : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
          linarith
        have h4 : 1 / ((M : ℝ) + 1) ≤ B / Q := by
          have h5 : 1 / ((M : ℝ) + 1) ≤ 1 / (M : ℝ) := by
            apply one_div_le_one_div_of_le hMpos
            linarith
          exact le_trans h5 (by simpa [one_div] using hMQ')
        exact le_trans h3 h4
      have hthis : (Real.sqrt ((N : ℝ) / Q) + 1) / ((N : ℝ) + 1)
          = Real.sqrt ((N : ℝ) / Q) / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
      rw [hthis]
      calc Real.sqrt ((N : ℝ) / Q) / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)
          ≤ B / Q + B / Q := add_le_add h1 h2
        _ = 2 * B / Q := by ring
    calc |(partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1)|
        ≤ K * ((Real.sqrt ((N : ℝ) / Q) + 1) / ((N : ℝ) + 1)) := hbase
      _ ≤ K * (2 * B / Q) := mul_le_mul_of_nonneg_left hinner hK
  have hbM : |(partialCount b M - c * (M : ℝ)) / ((M : ℝ) + 1)| ≤ K * (2 * B / Q) := by
    have hbase : |(partialCount b M - c * (M : ℝ)) / ((M : ℝ) + 1)|
        ≤ K * ((Real.sqrt ((M : ℝ) / Q) + 1) / ((M : ℝ) + 1)) := by
      have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hden]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hE M hM) hden.le
    have hinner : (Real.sqrt ((M : ℝ) / Q) + 1) / ((M : ℝ) + 1) ≤ 2 * B / Q := by
      have h1 : Real.sqrt ((M : ℝ) / Q) / ((M : ℝ) + 1) ≤ B / Q := by
        have hsq : Real.sqrt ((M : ℝ) / Q) = Real.sqrt ((M : ℝ)) / Real.sqrt Q :=
          Real.sqrt_div (le_of_lt hMpos) Q
        rw [hsq]
        have h2 : Real.sqrt ((M : ℝ)) / Real.sqrt Q / ((M : ℝ) + 1)
            ≤ (Real.sqrt Q)⁻¹ * (Real.sqrt ((M : ℝ)))⁻¹ := by
          rw [div_div, show (Real.sqrt Q)⁻¹ * (Real.sqrt ((M : ℝ)))⁻¹
              = 1 / (Real.sqrt Q * Real.sqrt ((M : ℝ))) by
            rw [(mul_inv _ _).symm, one_div]]
          rw [div_le_div_iff₀ (by positivity)
            (by positivity : (0 : ℝ) < Real.sqrt Q * Real.sqrt ((M : ℝ)))]
          have hMM : Real.sqrt ((M : ℝ)) * Real.sqrt ((M : ℝ)) ≤ (M : ℝ) + 1 := by
            have h2 : Real.sqrt ((M : ℝ)) * Real.sqrt ((M : ℝ)) = (M : ℝ) := by
              rw [← sq, Real.sq_sqrt (le_of_lt hMpos)]
            linarith
          have hQ0 : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr hQ
          have hQne : Real.sqrt Q ≠ 0 := ne_of_gt hQ0
          field_simp
          nlinarith [hMM]
        have h3 : (Real.sqrt Q)⁻¹ * (Real.sqrt ((M : ℝ)))⁻¹
            = (Real.sqrt Q * Real.sqrt ((M : ℝ)))⁻¹ := (mul_inv _ _).symm
        rw [h3] at h2
        exact le_trans h2 hMQsqrt
      have h2 : 1 / ((M : ℝ) + 1) ≤ B / Q := by
        have h5 : 1 / ((M : ℝ) + 1) ≤ 1 / (M : ℝ) := by
          apply one_div_le_one_div_of_le hMpos
          linarith
        exact le_trans h5 (by simpa [one_div] using hMQ')
      have hthis : (Real.sqrt ((M : ℝ) / Q) + 1) / ((M : ℝ) + 1)
          = Real.sqrt ((M : ℝ) / Q) / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) := by ring
      rw [hthis]
      calc Real.sqrt ((M : ℝ) / Q) / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1)
          ≤ B / Q + B / Q := add_le_add h1 h2
        _ = 2 * B / Q := by ring
    calc |(partialCount b M - c * (M : ℝ)) / ((M : ℝ) + 1)|
        ≤ K * ((Real.sqrt ((M : ℝ) / Q) + 1) / ((M : ℝ) + 1)) := hbase
      _ ≤ K * (2 * B / Q) := mul_le_mul_of_nonneg_left hinner hK
  -- 合并
  rw [hsplit]
  have htri : |(∑ k ∈ Finset.range (N - M),
        (partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
          / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))
      + (partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1)
      - (partialCount b M - c * (M : ℝ)) / ((M : ℝ) + 1)|
      ≤ |∑ k ∈ Finset.range (N - M),
          (partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
            / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))|
        + |(partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1)|
        + |(partialCount b M - c * (M : ℝ)) / ((M : ℝ) + 1)| := by
    have h1 := abs_add_le ((∑ k ∈ Finset.range (N - M),
        (partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
          / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))
      + (partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1))
      (-((partialCount b M - c * (M : ℝ)) / ((M : ℝ) + 1)))
    have h2 := abs_add_le ((∑ k ∈ Finset.range (N - M),
        (partialCount b (M + k + 1) - c * (((M + k : ℕ) : ℝ) + 1))
          / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))))
      ((partialCount b N - c * (N : ℝ)) / ((N : ℝ) + 1))
    rw [abs_neg] at h1
    rw [sub_eq_add_neg]
    linarith [h1, h2]
  have hK8 : K * (4 * B / Q) + K * (2 * B / Q) + K * (2 * B / Q)
      = K * (8 * B / Q) := by ring
  linarith [htri, hsum, hbN, hbM, hK8]

/-- **Abel 桥接主定理**（论文 (class-harmonic-interval) 的形式化）。

计数误差 `|A(n) − c·n| ≤ K(√(n/Q)+1)` 一致成立，且 `Q ≤ B·M`（截断点与 `Q` 同阶），
则调和和之差与 `c·log(N/M)` 相差 `O((K+|c|)·B/Q)`。 -/
theorem abel_bridge (b : ℕ → ℝ) {c K Q B : ℝ}
    (hQ : 0 < Q) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hE : ∀ n : ℕ, 1 ≤ n →
      |partialCount b n - c * (n : ℝ)| ≤ K * (Real.sqrt ((n : ℝ) / Q) + 1))
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hMQ : Q ≤ B * (M : ℝ)) :
    |harmSum b N - harmSum b M - c * Real.log ((N : ℝ) / (M : ℝ))|
      ≤ (K + |c|) * (16 * B / Q) := by
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMposN : (0 : ℝ) < (M : ℝ) := hMpos
  have hMQ' : ((M : ℝ))⁻¹ ≤ B / Q := by
    rw [← one_div, div_le_div_iff₀ hMpos hQ]
    nlinarith [hMQ]
  have hlog : |harmMain N - harmMain M - Real.log ((N : ℝ) / (M : ℝ))| ≤ B / Q :=
    le_trans (harmMain_sub_log_bound hM hMN) hMQ'
  have htail := harmTail_diff_bound b hQ hK hB hE hM hMN hMQ
  have hdecN := harmSum_eq_main_add_tail b c N
  have hdecM := harmSum_eq_main_add_tail b c M
  rw [hdecN, hdecM]
  have hrew : c * harmMain N + harmTail b c N - (c * harmMain M + harmTail b c M)
      - c * Real.log ((N : ℝ) / (M : ℝ))
      = c * (harmMain N - harmMain M - Real.log ((N : ℝ) / (M : ℝ)))
        + (harmTail b c N - harmTail b c M) := by ring
  rw [hrew]
  calc |c * (harmMain N - harmMain M - Real.log ((N : ℝ) / (M : ℝ)))
        + (harmTail b c N - harmTail b c M)|
      ≤ |c * (harmMain N - harmMain M - Real.log ((N : ℝ) / (M : ℝ)))|
        + |harmTail b c N - harmTail b c M| := abs_add_le _ _
    _ = |c| * |harmMain N - harmMain M - Real.log ((N : ℝ) / (M : ℝ))|
        + |harmTail b c N - harmTail b c M| := by rw [abs_mul]
    _ ≤ |c| * (B / Q) + K * (8 * B / Q) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog (abs_nonneg c)) htail
    _ ≤ (K + |c|) * (16 * B / Q) := by
        have hBQ : 0 ≤ B / Q := by positivity
        have hEq : (K + |c|) * (16 * B / Q)
            = |c| * (B / Q) + K * (8 * B / Q) + (8 * K + 15 * |c|) * (B / Q) := by
          ring
        have hcoef : 0 ≤ 8 * K + 15 * |c| := by positivity
        have hdiff : 0 ≤ (8 * K + 15 * |c|) * (B / Q) := mul_nonneg hcoef hBQ
        linarith [hEq, hdiff]

/-! ## 二、从「引理 2.1 计数级」构造 `HestData`

`HestData` 的 `hdelta`/`he` 两个字段说的是逐类调和和
`uY_C = uX_C + δ + e_C`、`|e_C| ≤ ε`。这正是 `abel_bridge` 的输出。
下面把这两个字段从 `HestData` 里分出来，换成论文第 151–158 行的**计数级**结论
（对每个射线类 `C`，`A_C(n) = c·n + O_K(√(n/Q)+1)`）。

这一步把 `HestData` 的分析缺口精确地定位到引理 2.1 的计数形式；
`hdelta` 不再是假设，而是计数界的**推论**。 -/

/-- 逐类计数数据：`HestData` 除了 `hdelta`/`he` 之外的全部字段，
外加每类的计数序列 `b C` 与引理 2.1 的计数界。 -/
structure HestDataFromCounts (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (q : Ideal (𝓞 K))
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)] where
  /-- 截断点 `X` 上的主部。 -/
  PX : RayCharCorrect K q → ℂ
  /-- 截断点 `Y` 上的主部。 -/
  PY : RayCharCorrect K q → ℂ
  /-- 截断点 `X` 上的尾项。 -/
  RX : RayCharCorrect K q → ℂ
  /-- 截断点 `Y` 上的尾项。 -/
  RY : RayCharCorrect K q → ℂ
  /-- 第 `C` 类按范数分层的对象个数：`b C k` 是范数恰为 `k+1` 的个数。 -/
  b : rayClassGroupCorrect K q → ℕ → ℝ
  /-- 引理 2.1 的主项系数 `c_𝔮 = λ_K φ_K(𝔮)/(h_𝔮 Q)`。 -/
  c : ℝ
  /-- 引理 2.1 计数误差的常数。 -/
  Kc : ℝ
  /-- `Q = N𝔮`。 -/
  Q : ℝ
  /-- 截断点比值常数：`Q ≤ B·M`，即小截断点与 `Q` 同阶。 -/
  B : ℝ
  /-- 小截断点（`X = Q/(8B_K)` 的整数部分）。 -/
  M : ℕ
  /-- 大截断点（`Y = Q(log Q)^4` 的整数部分）。 -/
  N : ℕ
  Cg : ℝ
  Cd : ℝ
  Kb : ℝ
  HP : ℝ
  HX : ℝ
  HR : ℝ
  hQ : 0 < Q
  hKc : 0 ≤ Kc
  hB : 1 ≤ B
  hM : 1 ≤ M
  hMN : M ≤ N
  hMQ : Q ≤ B * (M : ℝ)
  /-- **引理 2.1 的计数形式**：逐类、逐点、误差一致。 -/
  hcount : ∀ (C : rayClassGroupCorrect K q) (n : ℕ), 1 ≤ n →
    |partialCount (b C) n - c * (n : ℝ)| ≤ Kc * (Real.sqrt ((n : ℝ) / Q) + 1)
  hHP : 0 ≤ HP
  hHX : 0 ≤ HX
  hHR : 0 ≤ HR
  hY : ∀ χ ∈ nonPrincipalCharsCorrect K q, LK K (w q χ) = PY χ + RY χ
  hXc : ∀ χ ∈ nonPrincipalCharsCorrect K q,
    (starRingEnd ℂ) (LK K (w q χ))
      = (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ)
  hPX : ∀ χ, PX χ = ∑ C, ((harmSum (b C) M : ℝ) : ℂ) * (χ C : ℂ)
  hPY : ∀ χ, PY χ = ∑ C, ((harmSum (b C) N : ℝ) : ℂ) * (χ C : ℂ)
  hG : |(∑ C, (harmSum (b C) M) ^ 2) - zetaTwo K * eulerFactor K q| ≤ Cg
  hD : |(∑ C, (harmSum (b C) M)) - eta K q| ≤ Cd
  hKb : |(∑ C, (harmSum (b C) M)) + eta K q| ≤ Kb
  hPXb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖PX χ‖ ≤ HP
  hPYb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖PY χ‖ ≤ HP
  hRXb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖RX χ‖ ≤ HX
  hRYb : ∀ χ ∈ nonPrincipalCharsCorrect K q, ‖RY χ‖ ≤ HR

/-- `HestDataFromCounts` 的小截断点逐类调和和。 -/
noncomputable def HestDataFromCounts.uX {K : Type*} [Field K] [NumberField K]
    {w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ}
    {q : Ideal (𝓞 K)}
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)]
    (d : HestDataFromCounts K w q) (C : rayClassGroupCorrect K q) : ℝ :=
  harmSum (d.b C) d.M

/-- `HestDataFromCounts` 的大截断点逐类调和和。 -/
noncomputable def HestDataFromCounts.uY {K : Type*} [Field K] [NumberField K]
    {w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ}
    {q : Ideal (𝓞 K)}
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)]
    (d : HestDataFromCounts K w q) (C : rayClassGroupCorrect K q) : ℝ :=
  harmSum (d.b C) d.N

/-- 与类无关的平移 `δ = c_𝔮·log(Y/X)`（这里用整数截断点的比值）。 -/
noncomputable def HestDataFromCounts.delta {K : Type*} [Field K] [NumberField K]
    {w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ}
    {q : Ideal (𝓞 K)}
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)]
    (d : HestDataFromCounts K w q) : ℝ :=
  d.c * Real.log ((d.N : ℝ) / (d.M : ℝ))

/-- 逐类误差的一致界 `ε`：`(Kc + |c|)·16B/Q`。 -/
noncomputable def HestDataFromCounts.eps {K : Type*} [Field K] [NumberField K]
    {w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ}
    {q : Ideal (𝓞 K)}
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)]
    (d : HestDataFromCounts K w q) : ℝ :=
  (d.Kc + |d.c|) * (16 * d.B / d.Q)

/-- **`HestData` 的构造：`hdelta` 由 Abel 桥接给出**。

这是本文件的核心接线：把 `HestData` 的两个分析字段
`hdelta`、`he` 换成引理 2.1 的计数级假设，其余字段保持不变。 -/
noncomputable def HestDataFromCounts.toHestData {K : Type*} [Field K] [NumberField K]
    {w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ}
    {q : Ideal (𝓞 K)}
    [Fintype (RayCharCorrect K q)] [DecidableEq (RayCharCorrect K q)]
    [Fintype (rayClassGroupCorrect K q)]
    (d : HestDataFromCounts K w q) : HestData K w q where
  PX := d.PX
  PY := d.PY
  RX := d.RX
  RY := d.RY
  uX := fun C => d.uX C
  uY := fun C => d.uY C
  e := fun C => d.uY C - d.uX C - d.delta
  δ := d.delta
  ε := d.eps
  Cg := d.Cg
  Cd := d.Cd
  Kb := d.Kb
  HP := d.HP
  HX := d.HX
  HR := d.HR
  hHP := d.hHP
  hHX := d.hHX
  hHR := d.hHR
  hY := d.hY
  hXc := d.hXc
  hPX := by
    intro χ
    simpa [HestDataFromCounts.uX] using d.hPX χ
  hPY := by
    intro χ
    simpa [HestDataFromCounts.uY] using d.hPY χ
  hdelta := fun C => by ring
  he := fun C => by
    have h := abel_bridge (d.b C) d.hQ d.hKc d.hB (d.hcount C) d.hM d.hMN d.hMQ
    simpa [HestDataFromCounts.uX, HestDataFromCounts.uY,
      HestDataFromCounts.delta, HestDataFromCounts.eps,
      sub_eq_add_neg, add_assoc] using h
  hG := by simpa [HestDataFromCounts.uX] using d.hG
  hD := by simpa [HestDataFromCounts.uX] using d.hD
  hKb := by simpa [HestDataFromCounts.uX] using d.hKb
  hPXb := d.hPXb
  hPYb := d.hPYb
  hRXb := d.hRXb
  hRYb := d.hRYb

/-! ## 三、定理 1.1：输入是「计数级」的 `HestDataFromCounts`

把 `theorem_1_1_from_lemma21` 的输入 `HestData` 换成
`HestDataFromCounts`（`hdelta` 由计数级推出）。 -/

/-- **定理 1.1，输入是计数级数据**。

与 `theorem_1_1_from_lemma21` 的结论逐字相同，只是把每个模数上的
`HestData` 换成 `HestDataFromCounts`：后者的 `hdelta`/`he` 不再是假设，
而是从引理 2.1 的计数界经 `abel_bridge` 推出的。

四个系数比较 `hc1`–`hc4` 是论文 `O_K(log Q)` 的常数比较，原样保留。 -/
theorem theorem_1_1_from_counts
    (K : Type*) [Field K] [NumberField K]
    (w : ∀ q : Ideal (𝓞 K), RayCharCorrect K q → Ideal (𝓞 K) → ℂ)
    (hFt : ∀ q : Ideal (𝓞 K), Fintype (RayCharCorrect K q))
    (hDec : ∀ q : Ideal (𝓞 K), DecidableEq (RayCharCorrect K q))
    (hFtG : ∀ q : Ideal (𝓞 K), Fintype (rayClassGroupCorrect K q))
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (data : ∀ q : Ideal (𝓞 K),
      @HestDataFromCounts K _ _ w q (hFt q) (hDec q) (hFtG q))
    (hc1 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (rayClassNumberCorrect K q : ℝ) * (data q).Cg + (data q).Cd * (data q).Kb
        + ((rayClassNumberCorrect K q : ℝ) * (data q).eps
              * classSum (hFtG q) (fun C => |(data q).uX C|)
            + classSum (hFtG q) (fun C => |(data q).uX C|)
              * ((rayClassNumberCorrect K q : ℝ) * (data q).eps))
        ≤ C1 * Real.log (Ideal.absNorm q : ℝ))
    (hc2 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (data q).HP * (data q).HX
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C2 * Real.log (Ideal.absNorm q : ℝ))
    (hc3 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (data q).HP * (data q).HR
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C3 * Real.log (Ideal.absNorm q : ℝ))
    (hc4 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      (data q).HR * (data q).HX
          * ((@nonPrincipalCharsCorrect K _ _ q (hFt q) (hDec q)).card : ℝ)
        ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |@SKCorrect K _ _ q (hFt q) (hDec q) (fun χ => LK K (w q χ))
            - mainTermCorrect K q|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) :=
  theorem_1_1_from_lemma21 K w hFt hDec hFtG C1 C2 C3 C4 hC1 hC2 hC3 hC4
    (fun q => (data q).toHestData)
    (fun q hq => by simpa [HestDataFromCounts.toHestData] using hc1 q hq)
    (fun q hq => by simpa [HestDataFromCounts.toHestData] using hc2 q hq)
    (fun q hq => by simpa [HestDataFromCounts.toHestData] using hc3 q hq)
    (fun q hq => by simpa [HestDataFromCounts.toHestData] using hc4 q hq)

/-! ## 四、公理审计

预期只出现 Lean 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`），
不出现 `sorryAx`。 -/

#print axioms RayClassHeckeMoment.partialCount
#print axioms RayClassHeckeMoment.harmSum_eq_main_add_tail
#print axioms RayClassHeckeMoment.harmMain_sub_log_bound
#print axioms RayClassHeckeMoment.sum_inv_mul_sqrt_le
#print axioms RayClassHeckeMoment.inv_sqrt_mul_le
#print axioms RayClassHeckeMoment.harmTail_diff_bound
#print axioms RayClassHeckeMoment.abel_bridge
#print axioms RayClassHeckeMoment.HestDataFromCounts.toHestData
#print axioms RayClassHeckeMoment.theorem_1_1_from_counts

end RayClassHeckeMoment
