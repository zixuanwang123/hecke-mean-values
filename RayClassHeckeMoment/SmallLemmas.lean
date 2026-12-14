import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-!
# 四项误差的合成与定理 1.1 的形状

双截断把总误差拆成 `I₁` 到 `I₄` 四项，逐项估计之后再合成一个统一的界。
这个文件只做合成这一步，不依赖本工程的任何定义：

1. `error_accumulation`：把四项各自的界合成 `O_K(log Q)` 形式的总界；
2. `theorem_1_1_shape`：把「误差不超过 常数 × log」整理成定理 1.1 陈述的形状。
-/

namespace RayClassHeckeMoment

/-- **误差累积**：四项误差的分项界合成一个总界。

设 `S = I₁ + I₂ + I₃ + I₄`，并且

* `|I₁ − M| ≤ C₁·L`，
* `|I₂| ≤ C₂·L`，
* `|I₃| ≤ C₃/L`，
* `|I₄| ≤ C₄/L²`。

当 `L ≥ 1` 且四个常数都非负时，有

`|S − M| ≤ (C₁ + C₂ + C₃ + C₄)·L`。

关键是 `L ≥ 1` 时 `1/L ≤ 1` 且 `1/L² ≤ 1`，所以 `I₃`、`I₄` 的尾项界
可以放大成与 `C₁·L`、`C₂·L` 同量级的项，最后用三角不等式合并。 -/
theorem error_accumulation (S M I1 I2 I3 I4 C1 C2 C3 C4 L : ℝ)
    (hS : S = I1 + I2 + I3 + I4)
    (h1 : |I1 - M| ≤ C1 * L) (h2 : |I2| ≤ C2 * L) (h3 : |I3| ≤ C3 / L)
    (h4 : |I4| ≤ C4 / L ^ 2) (hL : 1 ≤ L) (_hC1 : 0 ≤ C1) (_hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) :
    |S - M| ≤ (C1 + C2 + C3 + C4) * L := by
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL
  -- `I₃` 的尾项放大到 `C₃·L`
  have h3' : |I3| ≤ C3 * L := by
    have hdiv : C3 / L ≤ C3 * L := by
      have hle : C3 / L ≤ C3 := by
        rw [div_le_iff₀ hLpos]
        nlinarith
      nlinarith
    linarith
  -- `I₄` 的尾项放大到 `C₄·L`
  have h4' : |I4| ≤ C4 * L := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hdiv : C4 / L ^ 2 ≤ C4 * L := by
      have hle : C4 / L ^ 2 ≤ C4 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
        nlinarith
      have hle2 : C4 ≤ C4 * L := by nlinarith
      linarith
    linarith
  -- 三角不等式：`|(I₁ − M) + I₂ + I₃ + I₄| ≤ |I₁ − M| + |I₂| + |I₃| + |I₄|`
  have htri : |(I1 - M) + I2 + I3 + I4| ≤ |I1 - M| + |I2| + |I3| + |I4| := by
    have a1 : |(I1 - M) + I2| ≤ |I1 - M| + |I2| := abs_add_le _ _
    have a2 : |(I1 - M) + I2 + I3| ≤ |(I1 - M) + I2| + |I3| := abs_add_le _ _
    have a3 : |(I1 - M) + I2 + I3 + I4| ≤ |(I1 - M) + I2 + I3| + |I4| := abs_add_le _ _
    linarith
  have hkey : S - M = (I1 - M) + I2 + I3 + I4 := by
    rw [hS]
    ring
  calc
    |S - M| = |(I1 - M) + I2 + I3 + I4| := by rw [hkey]
    _ ≤ |I1 - M| + |I2| + |I3| + |I4| := htri
    _ ≤ C1 * L + C2 * L + C3 * L + C4 * L := by linarith
    _ = (C1 + C2 + C3 + C4) * L := by ring

/-- **定理 1.1 的形状**：误差可以被「常数 × log」控制，就等价于说存在一个正的
常数 `C'` 使同型的界成立。

这条命题本身是平凡的（取 `C' = C`）。它在这里的作用是把上游给出的分项估计
整理成定理陈述所用的存在量词形式。 -/
theorem theorem_1_1_shape (S M C L : ℝ) (h : |S - M| ≤ C * L) (hC : 0 < C)
    (_hL : 0 < L) : ∃ C' > 0, |S - M| ≤ C' * L :=
  ⟨C, hC, h⟩


end RayClassHeckeMoment

/-!
# 按纤维计数

两个初等的计数引理：一个有限集的元素按映射 `f` 分到各个纤维里，如果每个纤维
大小都相同，就能用「纤维大小 × 目标集合大小」算出原集合的大小。

论文在按理想类分组计数时会反复用到这种「纤维大小相同」的计数方式。
-/

namespace RayClassHeckeMoment

/-- **纤维计数**：若映射 `f : ι → G` 的每个纤维都有相同的基数 `w`，则

`#ι = w · #G`。

证明用 `Finset.card_eq_sum_card_fiberwise` 把 `ι` 按 `f` 的取值拆成若干纤维，
每个纤维的基数都是 `w`，求和即得。 -/
theorem card_eq_mul_card_of_fiber {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (f : ι → G) (w : ℕ) (hfiber : ∀ g : G, ({i | f i = g} : Finset ι).card = w) :
    Fintype.card ι = w * Fintype.card G := by
  have h1 : (Finset.univ : Finset ι).card =
      ∑ g : G, ((Finset.univ : Finset ι).filter (fun i => f i = g)).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset G)) (f := f)
      (fun i _ => Finset.mem_univ (f i))
    simpa using h

  rw [Finset.card_univ] at h1
  rw [h1]
  rw [Finset.sum_congr rfl (fun g _ => hfiber g)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **纤维计数的除法形式**：在同样的假设下，若 `w > 0`，则

`#G = #ι / w`。

直接由 `card_eq_mul_card_of_fiber` 两边除以 `w` 得到。 -/
theorem card_div_of_fiber {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (f : ι → G) (w : ℕ) (hw : 0 < w) (hfiber : ∀ g : G, ({i | f i = g} : Finset ι).card = w) :
    Fintype.card G = Fintype.card ι / w := by
  have h := card_eq_mul_card_of_fiber f w hfiber
  rw [h, Nat.mul_div_cancel_left (Fintype.card G) hw]


end RayClassHeckeMoment

open NumberField


/-!
# `α ≡ 1 (mod 𝔟)` 与整数乘法

如果 `α − 1` 在理想 `𝔟` 的每个元素上都能被整系数「吸收」，那么 `α` 本身也有
同样的性质。这是把 `(1 + 𝔟)` 形式的元素写成整系数乘法的基本引理。

具体地，对 `y ∈ 𝔟` 若存在整系数 `z` 使 `z ↦ (α − 1)·y`，则存在整系数 `w`
使 `w ↦ α·y`。取 `w = y + z` 即可，因为

`α·y = (α − 1)·y + y`。

这两个引理只在数域的整数环上做代数运算，不依赖本工程的其它定义。
-/


namespace RayClassHeckeMoment

/-- **整数环上的乘法封闭性**：若 `(α − 1)·y` 来自整数环的元素 `z`，则
`α·y = (α − 1)·y + y` 也来自整数环的元素，即 `y + z`。 -/
theorem alpha_mul_mem_ringOfIntegers (K : Type*) [Field K] [NumberField K] (α : K)
    (y : 𝓞 K) (h1 : ∃ z : 𝓞 K, (algebraMap (𝓞 K) K) z = (α - 1) * (y : K)) :
    ∃ w : 𝓞 K, (algebraMap (𝓞 K) K) w = α * (y : K) := by
  obtain ⟨z, hz⟩ := h1
  refine ⟨y + z, ?_⟩
  rw [map_add, hz]
  ring

/-- **理想上的逐元素形式**：若对理想 `𝔟` 的每个 `y`，`(α − 1)·y` 都来自整数环，
则对每个 `y ∈ 𝔟`，`α·y` 也来自整数环。

这是上一条引理在理想上的直接推广。 -/
theorem alpha_mul_mem_of_sub_mem (K : Type*) [Field K] [NumberField K] (α : K)
    (b : Ideal (𝓞 K))
    (h1 : ∀ y ∈ b, ∃ z : 𝓞 K, (algebraMap (𝓞 K) K) z = (α - 1) * (y : K)) :
    ∀ y ∈ b, ∃ w : 𝓞 K, (algebraMap (𝓞 K) K) w = α * (y : K) :=
  fun y hy => alpha_mul_mem_ringOfIntegers K α y (h1 y hy)


end RayClassHeckeMoment

/-!
# 主项系数恒等式

主项在论文里有两种写法：

* 一种用射线类群的类数 `h_𝔮`，分母是 `w_𝔮·√D·Q`；
* 一种用 `λ_K`、`φ_K(𝔮)`，分母是 `h_𝔮·Q`。

两种写法相等，是因为 `λ_K = 2πh_K/(w_K√D)`、`h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K` 代入后，
`h_K`、`w_K`、`φ_K(𝔮)` 全部约掉。

这个文件只做代数化简，不依赖本工程的任何定义。 -/

namespace RayClassHeckeMoment

/-- **主项系数恒等式**。

设

* `lam = 2π·hK/(wK·√D)`（即 `λ_K = 2πh_K/(w_K√D)`），
* `hq = hK·phi·wq/wK`（即 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`），

并且 `Q`、`wq`、`phi`、`hK`、`√D`、`wK` 都不为零。那么

`2π/(w_𝔮·√D·Q) = λ_K·φ_K(𝔮)/(h_𝔮·Q)`。

证明就是把两条定义代入，然后把分子分母里相同的因子约掉。 -/
theorem main_coefficient_identity (lam hK hq phi wK wq Q D : ℝ)
    (hlam : lam = 2 * Real.pi * hK / (wK * √D))
    (hclass : hq = hK * phi * wq / wK)
    (hQ : Q ≠ 0) (hwq : wq ≠ 0) (hphi : phi ≠ 0) (hK0 : hK ≠ 0)
    (hD : √D ≠ 0) (hwK : wK ≠ 0) :
    2 * Real.pi / (wq * √D * Q) = lam * phi / (hq * Q) := by
  rw [hlam, hclass]
  field_simp

/-- **主项系数恒等式（写成化简后的形式）**。

这是上一条的同一件事，只是把代入后的左端直接写成 `2π/(w_𝔮·√D·Q)`。
两个方向在论文里都会用到，所以分开陈述。 -/
theorem main_coefficient_simplified (hK hq phi wK wq Q D : ℝ)
    (hclass : hq = hK * phi * wq / wK) (hQ : Q ≠ 0) (hwq : wq ≠ 0)
    (hphi : phi ≠ 0) (hK0 : hK ≠ 0) (hD : √D ≠ 0) (hwK : wK ≠ 0) :
    2 * Real.pi * hK / (wK * √D) * phi / (hq * Q) = 2 * Real.pi / (wq * √D * Q) := by
  rw [hclass]
  field_simp


end RayClassHeckeMoment

/-!
# 双截断的截断点与尾项估计

双截断把积分区间分成三段，两个截断点分别是 `Q/(8B)` 和 `Q·L⁴`。这个文件把
两个截断点上的代数恒等式整理成统一的形式，用于 `I₂`、`I₃`、`I₄` 的估计：

* `cutoff_large`、`I3_core_bound`：大截断点 `Q·L⁴` 处，`√(Q/(Q·L⁴)) + Q/(Q·L⁴)`
  化简为 `1/L² + 1/L⁴`，不含 `Q`；
* `cutoff_small`、`I2_core_bound`：小截断点 `Q/(8B)` 处，`√(Q/(Q/(8B))) + Q/(Q/(8B))`
  化简为 `√(8B) + 8B`，同样不含 `Q`；
* `I3_final`：`L ≥ 1` 时 `L·(1/L² + 1/L⁴) ≤ 2/L`；
* `I4_final`：把两个截断点的化简结果相乘，得到 `I₄` 的最终界。

这些命题只涉及实数运算，不依赖本工程的任何定义。 -/

namespace RayClassHeckeMoment

/-- **大截断点处的化简**。当 `Q > 0`、`L > 0` 时，

`√(Q/(Q·L⁴)) + Q/(Q·L⁴) = 1/L² + 1/L⁴`。

因为 `Q/(Q·L⁴) = 1/L⁴ = (1/L²)²`，开方即得 `1/L²`。 -/
theorem cutoff_large (Q L : ℝ) (hQ : 0 < Q) (hL : 0 < L) :
    √(Q / (Q * L ^ 4)) + Q / (Q * L ^ 4) = 1 / L ^ 2 + 1 / L ^ 4 := by
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hval : Q / (Q * L ^ 4) = 1 / L ^ 4 := by
    field_simp
  rw [hval]
  have hsq : 1 / L ^ 4 = (1 / L ^ 2) ^ 2 := by
    field_simp
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- **小截断点处的化简**。当 `Q > 0`、`B > 0` 时，

`√(Q/(Q/(8B))) + Q/(Q/(8B)) = √(8B) + 8B`。

因为 `Q/(Q/(8B)) = 8B`，与 `Q` 无关。 -/
theorem cutoff_small (Q B : ℝ) (hQ : 0 < Q) (hB : 0 < B) :
    √(Q / (Q / (8 * B))) + Q / (Q / (8 * B)) = √(8 * B) + 8 * B := by
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  have hB0 : B ≠ 0 := ne_of_gt hB
  have hval : Q / (Q / (8 * B)) = 8 * B := by
    field_simp
  rw [hval]

/-- **`I₂` 的核心界**：与小截断点上的化简相同，`I₂` 的界里不出现 `Q`。 -/
theorem I2_core_bound (Q B : ℝ) (hQ : 0 < Q) (hB : 0 < B) :
    √(Q / (Q / (8 * B))) + Q / (Q / (8 * B)) = √(8 * B) + 8 * B :=
  cutoff_small Q B hQ hB

/-- **`I₃` 的核心界**：与大截断点上的化简相同，`I₃` 的界里不出现 `Q`。 -/
theorem I3_core_bound (Q L : ℝ) (hQ : 0 < Q) (hL : 0 < L) :
    √(Q / (Q * L ^ 4)) + Q / (Q * L ^ 4) = 1 / L ^ 2 + 1 / L ^ 4 :=
  cutoff_large Q L hQ hL

/-- **`I₃` 的最终界**。当 `L ≥ 1` 时，

`L·(1/L² + 1/L⁴) = 1/L + 1/L³ ≤ 2/L`。

理由是 `L³ ≥ L`，所以 `1/L³ ≤ 1/L`。 -/
theorem I3_final (L : ℝ) (hL : 1 ≤ L) : L * (1 / L ^ 2 + 1 / L ^ 4) ≤ 2 / L := by
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL
  have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have h1 : L * (1 / L ^ 2) = 1 / L := by
    field_simp
  have h2 : L * (1 / L ^ 4) = 1 / L ^ 3 := by
    field_simp
  rw [mul_add, h1, h2]
  have h3 : 1 / L ^ 3 ≤ 1 / L := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 3) hL0]
    nlinarith
  have h2L : 2 / L = 1 / L + 1 / L := by ring
  rw [h2L]
  linarith

/-- **`I₄` 的最终界**。把大、小截断点的化简结果相乘：

`(√(Q/(Q·L⁴)) + Q/(Q·L⁴))·(√(Q/(Q/(8B))) + Q/(Q/(8B)))
 = (1/L² + 1/L⁴)·(√(8B) + 8B)`。

右端不再含 `Q`，这正是 `I₄` 的估计与 `Q` 无关的来源。 -/
theorem I4_final (Q B L : ℝ) (hQ : 0 < Q) (hB : 0 < B) (hL : 1 ≤ L) :
    (√(Q / (Q * L ^ 4)) + Q / (Q * L ^ 4)) * (√(Q / (Q / (8 * B))) + Q / (Q / (8 * B))) =
      (1 / L ^ 2 + 1 / L ^ 4) * (√(8 * B) + 8 * B) := by
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL
  rw [cutoff_large Q L hQ hL0, cutoff_small Q B hQ hB]


end RayClassHeckeMoment
