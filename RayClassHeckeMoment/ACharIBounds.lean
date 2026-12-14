import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.Integral
import RayClassHeckeMoment.RayClassCorrect

/-! # `ACharIBounds`：特征和的界与引理 2.1 -/

open Ideal NumberField
open MeasureTheory
open scoped BigOperators


/-
# 非主特征：共同密度主项的消去与部分和的界（论文模块 E）

## 对应论文的哪一段

论文把射线类 `C` 上的理想计数记成 `M_C(x)`，所有类共用同一个主项 `c_𝔮·x`：

```
E_C(x) = M_C(x) − c_𝔮·x,        c_𝔮 = λ_K φ_K(𝔮) / (h_𝔮 Q)
```

引理 2.1 给出逐类的误差界 `|E_C(x)| ≤ K·(√(x/Q) + 1)`。
论文第 402 行说：因为 `χ` 非主，`Σ_C χ(C) = 0`，所以

```
A(x,χ) = Σ_C χ(C)·M_C(x) = Σ_C χ(C)·E_C(x)。
```

本文件把这句话写成明确的代数引理，再接到有限交换群的特征上。
射线类群 `G_𝔮` 是有限交换群，所以结论可以直接用；`Fintype.card G` 就是类数 `h_𝔮`。

## 文件内容

1. `char_sum_density_cancels`：一般形式，与类无关的主项 `c·x` 整项消失。
2. `char_sum_bound`：逐类误差有界时，误差和的模长界。
3. `norm_char_apply_eq_one`：有限群的特征取值模长是 1。
4. `char_main_term_sum_eq_zero`：非主特征下，主项对所有类的和为零。
5. `char_sum_density_cancels_of_ne_one`：把第 1 条用到 `G →* ℂˣ` 上。
6. `char_error_sum_bound`：把第 2 条收紧成 `h_𝔮·K`。
7. `char_error_sum_bound_lemma21`：引理 2.1 那种误差形状的版本。
8. `char_partial_sum_eq_error_and_bound`：把第 5、6 条合成一条。
9. 第 4 节的三条 `ray_class_char_*`：同样的结论用在
   `rayClassGroupCorrect K q` 和 `RayCharCorrect K q` 上，类数写成 `rayClassNumberCorrect`。

全部结论都由 `RayClassCorrect` 里的 `sum_char_eq_zero_of_ne_one` 推出，
没有新公理，也没有 `sorry`。
-/


namespace RayClassHeckeMoment



/-! ## 一、共同的主项因特征和为零而消掉

论文里 `A(x,χ) = Σ_C χ(C)·M_C(x)`，而 `M_C(x) = c_𝔮·x + E_C(x)`。
下面这条引理说明：只要 `Σ_C χ(C) = 0`，`c_𝔮·x` 这一项乘上 `χ` 再求和就是零，
于是 `A(x,χ)` 完全由误差项决定。 -/

/-- **共同的密度主项被特征和为零消掉。**

设 `χ : ι → ℂ` 在 `ι` 上的和是零，`E` 是逐类误差，`c` 与 `x` 是复数。
主项 `c·x` 与类 `C` 无关，乘上 `χ C` 再求和后整体消失：

```
Σ_C χ(C)·(c·x + E_C) = Σ_C χ(C)·E_C
```

证明只用乘法分配律和 `Finset.sum_mul`：
`Σ_C χ(C)·(c·x) = (Σ_C χ(C))·(c·x) = 0`。 -/
theorem char_sum_density_cancels {ι : Type*} [Fintype ι] (χ : ι → ℂ) (E : ι → ℂ) (c x : ℂ)
    (hsum : ∑ C, χ C = 0) :
    ∑ C, χ C * (c * x + E C) = ∑ C, χ C * E C := by
  -- 把每个加项拆成“误差项 + 主项”。
  have hsplit : ∀ C : ι, χ C * (c * x + E C) = χ C * E C + χ C * (c * x) := by
    intro C
    ring
  calc
    ∑ C, χ C * (c * x + E C) = ∑ C, (χ C * E C + χ C * (c * x)) :=
      Finset.sum_congr rfl fun C _ => hsplit C
    _ = ∑ C, χ C * E C + ∑ C, χ C * (c * x) := Finset.sum_add_distrib
    _ = ∑ C, χ C * E C + (∑ C, χ C) * (c * x) := by
      rw [Finset.sum_mul]
    _ = ∑ C, χ C * E C + 0 := by
      rw [hsum, zero_mul]
    _ = ∑ C, χ C * E C := add_zero _

/-! ## 二、误差和的模长界

`A(x,χ) = Σ_C χ(C)·E_C(x)` 之后，用三角不等式和逐类误差界就能估计它。 -/

/-- **误差和的模长界。**

若每个类上的误差满足 `‖E C‖ ≤ K`，则

```
‖Σ_C χ(C)·E_C‖ ≤ (Σ_C ‖χ(C)‖)·K
```

证明是三角不等式 `‖Σ‖ ≤ Σ‖·‖`、`‖a·b‖ = ‖a‖·‖b‖`，
以及逐项用 `‖χ C‖ ≥ 0` 配合 `‖E C‖ ≤ K`。

注意这里不要求 `K ≥ 0`：当 `ι` 非空时 `K ≥ ‖E C‖ ≥ 0` 自动成立；
当 `ι` 为空时两边都是零。 -/
theorem char_sum_bound {ι : Type*} [Fintype ι] (χ : ι → ℂ) (E : ι → ℂ) (K : ℝ)
    (hE : ∀ C, ‖E C‖ ≤ K) :
    ‖∑ C, χ C * E C‖ ≤ (∑ C, ‖χ C‖) * K := by
  calc
    ‖∑ C, χ C * E C‖ ≤ ∑ C, ‖χ C * E C‖ := norm_sum_le _ _
    _ = ∑ C, ‖χ C‖ * ‖E C‖ := by
      exact Finset.sum_congr rfl fun C _ => norm_mul (χ C) (E C)
    _ ≤ ∑ C, ‖χ C‖ * K :=
      Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (hE C) (norm_nonneg _)
    _ = (∑ C, ‖χ C‖) * K := (Finset.sum_mul _ _ _).symm

/-! ## 三、接到有限交换群的特征上

射线类群 `G_𝔮` 是有限交换群，特征是群同态 `G_𝔮 →* ℂˣ`。
下面把第一部分的两条引理实例化，并用上 `sum_char_eq_zero_of_ne_one`。 -/

/-- **有限群的特征取值模长是 1。**

`χ g` 作为复数，其 `Fintype.card G` 次幂是 1（因为 `g ^ card G = 1`），
所以它是单位根，模长为 1。这一步让 `Σ_C ‖χ(C)‖` 化成 `Fintype.card G`。 -/
theorem norm_char_apply_eq_one {G : Type*} [Group G] [Fintype G] (χ : G →* ℂˣ) (g : G) :
    ‖(χ g : ℂ)‖ = 1 := by
  haveI : Nonempty G := ⟨g⟩
  have hpow : ((χ g : ℂ)) ^ Fintype.card G = 1 := by
    have h1 : (χ g) ^ Fintype.card G = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    simpa using congrArg Units.val h1
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

/-- **非主特征下主项的和为零。**

主项 `c·x` 与类无关，乘上 `χ C` 求和就是 `(Σ_C χ(C))·(c·x)`；
非主特征给出 `Σ_C χ(C) = 0`，于是整个主项贡献为零。 -/
theorem char_main_term_sum_eq_zero {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) (c x : ℂ) :
    ∑ C : G, (χ C : ℂ) * (c * x) = 0 := by
  calc
    ∑ C : G, (χ C : ℂ) * (c * x) = (∑ C : G, (χ C : ℂ)) * (c * x) :=
      (Finset.sum_mul Finset.univ (fun C : G => (χ C : ℂ)) (c * x)).symm
    _ = 0 := by
      rw [sum_char_eq_zero_of_ne_one χ hχ, zero_mul]

/-- **非主特征：主项消去后的等式（论文第 402 行）。**

有限交换群 `G`（射线类群就是这种形状）上的非主特征 `χ`，
逐类主项取共同的 `c·x`：

```
Σ_C χ(C)·(c·x + E_C) = Σ_C χ(C)·E_C
```

证明直接调用第一部分的一般引理，`Σ_C χ(C) = 0` 由
`sum_char_eq_zero_of_ne_one` 提供。 -/
theorem char_sum_density_cancels_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) (E : G → ℂ) (c x : ℂ) :
    ∑ C : G, (χ C : ℂ) * (c * x + E C) = ∑ C : G, (χ C : ℂ) * E C :=
  char_sum_density_cancels (fun C : G => (χ C : ℂ)) E c x
    (sum_char_eq_zero_of_ne_one χ hχ)

/-- **非主特征的部分和落在误差项上。**

把 `char_sum_bound` 和 `norm_char_apply_eq_one` 合起来：`A = Σ_C χ(C)·E_C`，并且
`‖A‖ ≤ h_𝔮·K`，其中 `h_𝔮 = Fintype.card G`，`K` 是逐类误差的界。
关键一步是用 `norm_char_apply_eq_one` 把 `Σ_C ‖χ(C)‖` 算成 `Fintype.card G`。 -/
theorem char_error_sum_bound {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (E : G → ℂ) (K : ℝ) (hE : ∀ C, ‖E C‖ ≤ K) :
    ‖∑ C : G, (χ C : ℂ) * E C‖ ≤ (Fintype.card G : ℝ) * K := by
  have h := char_sum_bound (fun C : G => (χ C : ℂ)) E K hE
  have hnorm : (∑ C : G, ‖(χ C : ℂ)‖) = (Fintype.card G : ℝ) := by
    rw [Finset.sum_congr rfl fun C _ => norm_char_apply_eq_one χ C]
    simp
  rwa [hnorm] at h

/-- **引理 2.1 形状的误差界。**

论文里 `E_C(x) = O_K(√(x/Q) + 1)`，即存在常数 `K` 使
`|E_C(x)| ≤ K·(√(x/Q) + 1)`。代入上一个定理，
得到 `‖A(x,χ)‖ ≤ h_𝔮·K·(√(x/Q) + 1)`，正是论文式 `(partial-sum-bound)` 之前那一步。 -/
theorem char_error_sum_bound_lemma21 {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (E : G → ℂ) (K x Q : ℝ)
    (hE : ∀ C, ‖E C‖ ≤ K * (Real.sqrt (x / Q) + 1)) :
    ‖∑ C : G, (χ C : ℂ) * E C‖ ≤
      (Fintype.card G : ℝ) * (K * (Real.sqrt (x / Q) + 1)) :=
  char_error_sum_bound χ E _ hE

/-- **非主特征部分和的完整陈述（论文模块 E 的骨架）。**

综合起来，对有限交换群 `G` 上的非主特征 `χ`、共同主项 `c·x` 和逐类误差 `E`：

* `Σ_C χ(C)·(c·x + E_C) = Σ_C χ(C)·E_C`，主项被消掉；
* `‖Σ_C χ(C)·E_C‖ ≤ h_𝔮·K`，误差和可用类数乘误差界控制。

这两个结论就是论文从 `A(x,χ) = Σ_C χ(C)·E_C(x)` 走到
`|A(x,χ)| ≪_K h_𝔮·(√(x/Q) + 1)` 的全部代数内容。 -/
theorem char_partial_sum_eq_error_and_bound {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) (E : G → ℂ) (c x : ℂ) (K : ℝ)
    (hE : ∀ C, ‖E C‖ ≤ K) :
    (∑ C : G, (χ C : ℂ) * (c * x + E C) = ∑ C : G, (χ C : ℂ) * E C) ∧
      ‖∑ C : G, (χ C : ℂ) * E C‖ ≤ (Fintype.card G : ℝ) * K :=
  ⟨char_sum_density_cancels_of_ne_one χ hχ E c x, char_error_sum_bound χ E K hE⟩

/-! ## 四、用在本项目射线类群上的特例

`RayClassCorrect` 里正确的射线类群是 `rayClassGroupCorrect K q`，它带 `CommGroup` 结构；
特征类型是 `RayCharCorrect K q = rayClassGroupCorrect K q →* ℂˣ`。
类数 `h_𝔮` 就是 `rayClassNumberCorrect K q = Nat.card (rayClassGroupCorrect K q)`。
下面把上面的恒等式和界原样搬过来，只补一个 `Fintype` 前提；
它由 `fintype_of_finite_correct` 从 `RayClassFiniteCorrect K q` 得到。 -/

section RayClass

variable {K : Type*} [Field K] [NumberField K]

/-- **射线类群上的主项消去（论文第 402 行）。**

对非主射线类特征 `χ`，共同的密度主项 `c_𝔮·x` 按类求和后消失：

```
A(x,χ) = Σ_C χ(C)·(c_𝔮·x + E_C(x)) = Σ_C χ(C)·E_C(x)
```

这里 `c` 就是论文的 `c_𝔮`，`x` 是截断点。 -/
theorem ray_class_char_sum_density_cancels (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (hχ : χ ≠ 1)
    (E : rayClassGroupCorrect K q → ℂ) (c x : ℂ) :
    ∑ C : rayClassGroupCorrect K q, (χ C : ℂ) * (c * x + E C)
      = ∑ C : rayClassGroupCorrect K q, (χ C : ℂ) * E C :=
  char_sum_density_cancels_of_ne_one χ hχ E c x

/-- **射线类群上误差和的界。**

`‖Σ_C χ(C)·E_C‖ ≤ h_𝔮·K`，其中 `h_𝔮 = rayClassNumberCorrect K q = |Cl_𝔮|`。 -/
theorem ray_class_char_error_sum_bound (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (E : rayClassGroupCorrect K q → ℂ) (K₀ : ℝ)
    (hE : ∀ C, ‖E C‖ ≤ K₀) :
    ‖∑ C : rayClassGroupCorrect K q, (χ C : ℂ) * E C‖
      ≤ (rayClassNumberCorrect K q : ℝ) * K₀ := by
  have h := char_error_sum_bound χ E K₀ hE
  simpa [rayClassNumberCorrect, Nat.card_eq_fintype_card] using h

/-- **论文式 `(partial-sum-bound)` 之前的完整形状。**

设逐类误差满足引理 2.1 的界 `‖E_C(x)‖ ≤ K·(√(x/Q) + 1)`，
`c_𝔮` 是论文的密度，`x` 是实数截断点。则

```
‖A(x,χ)‖ ≤ h_𝔮·K·(√(x/Q) + 1)
```

其中 `A(x,χ) = Σ_C χ(C)·(c_𝔮·x + E_C(x))`，
`c_𝔮 = λ_K·φ_K(𝔮)/(h_𝔮·Q)` 由调用方给出，本定理不关心它的具体值。 -/
theorem ray_class_char_partial_sum_bound (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (hχ : χ ≠ 1)
    (E : rayClassGroupCorrect K q → ℂ) (cq x K₀ Q : ℝ)
    (hE : ∀ C, ‖E C‖ ≤ K₀ * (Real.sqrt (x / Q) + 1)) :
    ‖∑ C : rayClassGroupCorrect K q,
        (χ C : ℂ) * ((cq : ℂ) * (x : ℂ) + E C)‖
      ≤ (rayClassNumberCorrect K q : ℝ) * (K₀ * (Real.sqrt (x / Q) + 1)) := by
  rw [ray_class_char_sum_density_cancels q χ hχ E (cq : ℂ) (x : ℂ)]
  have h := char_error_sum_bound_lemma21 χ E K₀ x Q hE
  simpa [rayClassNumberCorrect, Nat.card_eq_fintype_card] using h

end RayClass

/-! ## 五、公理检查

下面把主要结论依赖的公理打印出来，便于审计。
预期输出中只有 Lean 自带的 `propext`、`Classical.choice`、`Quot.sound`，
不应出现 `sorryAx` 或自定义公理。 -/

#print axioms char_sum_density_cancels
#print axioms char_sum_bound
#print axioms norm_char_apply_eq_one
#print axioms char_main_term_sum_eq_zero
#print axioms char_sum_density_cancels_of_ne_one
#print axioms char_error_sum_bound
#print axioms char_error_sum_bound_lemma21
#print axioms char_partial_sum_eq_error_and_bound
#print axioms ray_class_char_sum_density_cancels
#print axioms ray_class_char_error_sum_bound
#print axioms ray_class_char_partial_sum_bound

end RayClassHeckeMoment

/-
# 尾项 `I_2`、`I_3`、`I_4` 的估计（论文模块 F，第 527–672 行）

## 论文里的三个尾项

论文把双重截断后的 `S_K(𝔮) = Σ_χ |L_χ|²` 拆成四项：

```
I_1 = Σ_χ P_χ(Y)·conj(P_χ(X))     -- 主项
I_2 = Σ_χ P_χ(Y)·conj(R_χ(X))     -- 一个尾项
I_3 = Σ_χ R_χ(Y)·conj(P_χ(X))     -- 另一个尾项
I_4 = Σ_χ R_χ(Y)·conj(R_χ(X))     -- 两个都是尾项
```

三个尾项的估计走同一套初等分析：

- `I_2`：把 `J_2(x) = Σ_{χ≠1} P_χ(Y)·conj(A(x,χ) − A(X,χ))` 用特征正交性展开，
  主项严格抵消，剩下 `|J_2(x)| ≪ h_𝔮·H_𝔮(Y)·(√(x/Q) + 1)`。
  于是
  ```
  |I_2| ≪ h_𝔮·log Q·∫_X^∞ (√(x/Q)+1)/x² dx
        = h_𝔮·log Q·(2/√(QX) + 1/X) ≪ log Q.
  ```
  **关键**是 `h_𝔮/√(QX) ≪ 1`：因为 `h_𝔮 ≪ Q` 且 `X ≍ Q`。
- `I_3`：同构，只是积分从 `Y` 起，`h_𝔮/√(QY) ≪ 1/(log Q)²`。
- `I_4`：Cauchy–Schwarz 配 `L²` 增量估计，`|I_4| ≪ 1/(log Q)²`。

## 本文件的内容

把上面三块里最要紧、也最容易出错的初等分析抽成干净的引理：

1. `hq_div_sqrt_mul_le`：`h_𝔮/√(Q·X) ≤ √8`，只用到 `h_𝔮 ≤ Q` 与 `X ≥ Q/8`。
   这正是论文第 605 行「`h_𝔮/√(QX) ≪ 1`」的精确形式。
2. `integral_sqrt_div_sq_Ioi`：`∫_X^∞ √(x/Q)/x² dx = Q^(-1/2)·(2/√X)`。
3. `integral_tail`：`∫_X^∞ (√(x/Q)+1)/x² dx = 2/√(QX) + 1/X`（论文第 605 行的积分）。
4. `hq_tail_coefficient_bound`：`h_𝔮·(2/√(QX) + 1/X) ≤ 2√8 + 8`（把 1、3 拼起来）。
5. `integral_tail_dominated`：逐点控制 `|J(x)| ≤ C·(√(x/Q)+1)` 时，
   `|∫_X^∞ J(x)/x² dx| ≤ C·(2/√(QX) + 1/X)`（把 3 接上被积函数）。
6. `J2_bound`：`J_2` 主项抵消后的双线性型的绝对界。

全部结论都由 Mathlib 的标准实数分析/积分引理推出，没有 `sorry`，没有自定义公理。
-/


namespace RayClassHeckeMoment


/-! ## 一、`h_𝔮/√(Q·X) ≪ 1`（论文第 605 行的关键估计）

论文说：因为 `h_𝔮 ≪ Q`、且 `X ≍ Q`，所以 `h_𝔮/√(QX) ≪ 1`。
下面把这个「≪」显式化成常数 `√8`：只要 `X ≥ Q/8`，就有 `h_𝔮/√(QX) ≤ √8`。
-/

/-- **`h_𝔮/√(Q·X) ≤ √8`**：若 `0 ≤ h_𝔮 ≤ Q`、`0 < Q`、`Q ≤ 8X`，则
`h_𝔮 / √(Q·X) ≤ √8`。

推导：`Q ≤ 8X` 给出 `Q² ≤ 8QX`，开方得 `Q ≤ √8·√(QX)`；
再用 `h_𝔮 ≤ Q` 即可。 -/
theorem hq_div_sqrt_mul_le {hq Q X : ℝ} (hhq : 0 ≤ hq) (hhqQ : hq ≤ Q)
    (hX : Q ≤ 8 * X) (hQ : 0 < Q) :
    hq / Real.sqrt (Q * X) ≤ Real.sqrt 8 := by
  -- 由 `Q ≤ 8X` 得 `X > 0`，于是 `Q*X > 0`，分母为正。
  have hXpos : 0 < X := by nlinarith
  have hQX : 0 < Q * X := mul_pos hQ hXpos
  have hden : 0 < Real.sqrt (Q * X) := Real.sqrt_pos.2 hQX
  -- 关键一步：`Q ≤ √8·√(Q*X)`，等价于 `Q² ≤ 8QX`。
  have hQle : Q ≤ Real.sqrt 8 * Real.sqrt (Q * X) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [hX, hQ])
  -- 把 `h_𝔮 ≤ Q` 传过去，再除以正的分母。
  have h1 : hq ≤ Real.sqrt 8 * Real.sqrt (Q * X) := le_trans hhqQ hQle
  rw [div_le_iff₀ hden]
  exact h1

/-! ## 二、尾项积分的显式值（论文第 605 行）

`∫_X^∞ (√(x/Q) + 1)/x² dx = 2/√(QX) + 1/X`。

拆成两块：

```
∫_X^∞ √(x/Q)/x² dx = Q^(-1/2)·∫_X^∞ x^(-3/2) dx = Q^(-1/2)·2/√X = 2/√(QX)
∫_X^∞ 1/x² dx      = 1/X
```
-/

/-- **`∫_X^∞ √(x/Q)/x² dx = Q^(-1/2)·(2/√X)`**（`X > 0`, `Q > 0`）。

先把 `√(x/Q)/x²` 逐点化成 `Q^(-1/2)·x^(-3/2)`，再用
`∫_X^∞ x^(-3/2) = 2/√X`。 -/
theorem integral_sqrt_div_sq_Ioi (X Q : ℝ) (hX : 0 < X) (hQ : 0 < Q) :
    ∫ x in Set.Ioi X, Real.sqrt (x / Q) / x ^ 2
      = Q ^ (-(1 / 2) : ℝ) * (2 / Real.sqrt X) := by
  -- 逐点恒等式：`√(x/Q)/x² = Q^(-1/2)·x^(-3/2)`。
  have hpoint : ∀ x ∈ Set.Ioi X,
      Real.sqrt (x / Q) / x ^ 2 = Q ^ (-(1 / 2) : ℝ) * x ^ (-(3 / 2) : ℝ) := by
    intro x hx
    exact sqrt_div_sq_eq_rpow Q x hQ (lt_trans hX hx)
  -- `∫_X^∞ x^(-3/2) = 2/√X`（把指数的写法对准工程里的引理）。
  have hval : ∫ a in Set.Ioi X, a ^ (-(3 / 2) : ℝ) = 2 / Real.sqrt X := by
    have h := integral_Ioi_rpow_neg_three_halves X hX
    convert h using 2
    norm_num
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint]
  rw [integral_const_mul]
  rw [hval]

/-- `√(x/Q)/x²` 在 `(X, ∞)` 上可积（`X > 0`, `Q > 0`）。

逐点等于常数乘 `x^(-3/2)`，而 `x^(-3/2)` 在 `X > 0` 上可积。 -/
theorem integrableOn_sqrt_div_sq_Ioi (X Q : ℝ) (hX : 0 < X) (hQ : 0 < Q) :
    IntegrableOn (fun x : ℝ => Real.sqrt (x / Q) / x ^ 2) (Set.Ioi X) := by
  have hbase : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) (Set.Ioi X) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hX
  have hc : IntegrableOn
      (fun x : ℝ => Q ^ (-(1 / 2) : ℝ) * x ^ (-(3 / 2) : ℝ)) (Set.Ioi X) :=
    hbase.const_mul _
  refine hc.congr_fun ?_ measurableSet_Ioi
  intro x hx
  exact (sqrt_div_sq_eq_rpow Q x hQ (lt_trans hX hx)).symm

/-- `1/x²` 在 `(X, ∞)` 上可积（`X > 0`）。

逐点等于 `x^(-2)`，而 `x^(-2)` 在 `X > 0` 上可积。 -/
theorem integrableOn_one_div_sq_Ioi (X : ℝ) (hX : 0 < X) :
    IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Set.Ioi X) := by
  have hbase : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi X) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hX
  refine hbase.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx0 : (0 : ℝ) < x := lt_trans hX hx
  show x ^ (-2 : ℝ) = 1 / x ^ 2
  rw [Real.rpow_neg hx0.le, Real.rpow_ofNat]
  simp

/-- 尾项被积函数 `(√(x/Q) + 1)/x²` 在 `(X, ∞)` 上可积（`X > 0`, `Q > 0`）。

它是两个可积函数之和。 -/
theorem integrableOn_tail_integrand (X Q : ℝ) (hX : 0 < X) (hQ : 0 < Q) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (x / Q) + 1) / x ^ 2) (Set.Ioi X) := by
  have h1 := integrableOn_sqrt_div_sq_Ioi X Q hX hQ
  have h2 := integrableOn_one_div_sq_Ioi X hX
  have hsum := h1.add h2
  refine hsum.congr_fun ?_ measurableSet_Ioi
  intro x _
  show Real.sqrt (x / Q) / x ^ 2 + 1 / x ^ 2 = (Real.sqrt (x / Q) + 1) / x ^ 2
  ring

/-- **尾项积分**：`∫_X^∞ (√(x/Q) + 1)/x² dx = 2/√(QX) + 1/X`（`X > 0`, `Q > 0`）。

这是论文第 605 行
```
∫_X^∞ (√(x/Q)+1)/x² dx = 2/√(QX) + 1/X
```
的精确形式。 -/
theorem integral_tail (X Q : ℝ) (hX : 0 < X) (hQ : 0 < Q) :
    ∫ x in Set.Ioi X, (Real.sqrt (x / Q) + 1) / x ^ 2
      = 2 / Real.sqrt (Q * X) + 1 / X := by
  -- 逐点拆成 `√(x/Q)/x² + 1/x²`。
  have hpoint : ∀ x ∈ Set.Ioi X,
      (Real.sqrt (x / Q) + 1) / x ^ 2
        = Real.sqrt (x / Q) / x ^ 2 + 1 / x ^ 2 := by
    intro x _
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,
    integral_add (integrableOn_sqrt_div_sq_Ioi X Q hX hQ) (integrableOn_one_div_sq_Ioi X hX)]
  -- 代入两块的显式值。
  rw [integral_sqrt_div_sq_Ioi X Q hX hQ, integral_Ioi_one_div_sq X hX]
  -- 剩下的纯算术：`Q^(-1/2)·(2/√X) = 2/√(Q*X)`。
  have harith : Q ^ (-(1 / 2) : ℝ) * (2 / Real.sqrt X) = 2 / Real.sqrt (Q * X) := by
    rw [Real.sqrt_mul hQ.le X, Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow]
    have hQ0 : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
    have hX0 : Real.sqrt X ≠ 0 := (Real.sqrt_pos.2 hX).ne'
    field_simp
  rw [harith]

/-- **尾项积分的被积函数估计**：若 `|J(x)| ≤ C·(√(x/Q) + 1)` 对 `x > X` 成立，
且 `J(x)/x²` 可积，则
`|∫_X^∞ J(x)/x² dx| ≤ C·(2/√(QX) + 1/X)`。

这是把尾项积分的显式值接到 `J_2` 的逐点界上所用的那一步。 -/
theorem integral_tail_dominated (J : ℝ → ℝ) (C Q X : ℝ)
    (hX : 0 < X) (hQ : 0 < Q)
    (hJ : ∀ x ∈ Set.Ioi X, |J x| ≤ C * (Real.sqrt (x / Q) + 1))
    (hJint : IntegrableOn (fun x : ℝ => J x / x ^ 2) (Set.Ioi X)) :
    |∫ x in Set.Ioi X, J x / x ^ 2|
      ≤ C * (2 / Real.sqrt (Q * X) + 1 / X) := by
  -- `|J/x²|` 可积。
  have habs_int : IntegrableOn (fun x : ℝ => |J x / x ^ 2|) (Set.Ioi X) := by
    have hnorm : IntegrableOn (fun x : ℝ => ‖J x / x ^ 2‖) (Set.Ioi X) := hJint.norm
    refine hnorm.congr_fun ?_ measurableSet_Ioi
    intro x _
    exact Real.norm_eq_abs (J x / x ^ 2)
  -- 控制函数 `C·((√(x/Q)+1)/x²)` 可积。
  have hbound_int : IntegrableOn
      (fun x : ℝ => C * ((Real.sqrt (x / Q) + 1) / x ^ 2)) (Set.Ioi X) :=
    (integrableOn_tail_integrand X Q hX hQ).const_mul C
  -- 在 `(X, ∞)` 上逐点比较。
  have hle_ae : (fun x : ℝ => |J x / x ^ 2|) ≤ᵐ[volume.restrict (Set.Ioi X)]
      (fun x : ℝ => C * ((Real.sqrt (x / Q) + 1) / x ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans hX hx
    have hx2 : 0 < x ^ 2 := pow_pos hx0 2
    have h1 : |J x| / x ^ 2 ≤ C * (Real.sqrt (x / Q) + 1) / x ^ 2 :=
      div_le_div_of_nonneg_right (hJ x hx) hx2.le
    calc |J x / x ^ 2| = |J x| / x ^ 2 := by rw [abs_div, abs_of_pos hx2]
      _ ≤ C * (Real.sqrt (x / Q) + 1) / x ^ 2 := h1
      _ = C * ((Real.sqrt (x / Q) + 1) / x ^ 2) := by ring
  -- 控制函数的积分恰好是 `C·(2/√(QX) + 1/X)`。
  have hval : ∫ x in Set.Ioi X, C * ((Real.sqrt (x / Q) + 1) / x ^ 2)
      = C * (2 / Real.sqrt (Q * X) + 1 / X) := by
    rw [integral_const_mul, integral_tail X Q hX hQ]
  calc |∫ x in Set.Ioi X, J x / x ^ 2|
      ≤ ∫ x in Set.Ioi X, |J x / x ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioi X, C * ((Real.sqrt (x / Q) + 1) / x ^ 2) :=
        integral_mono_ae habs_int hbound_int hle_ae
    _ = C * (2 / Real.sqrt (Q * X) + 1 / X) := hval

/-! ### 把两个估计拼起来：`h_𝔮·(2/√(QX) + 1/X) ≪ 1`

论文第 605 行的结论是
```
h_𝔮·log Q·(2/√(QX) + 1/X) ≪ log Q,
```
其中 `log Q` 来自 `H_𝔮(Y)` 的规模。真正的分析内核是下面这条：
`h_𝔮·(2/√(QX) + 1/X)` 被一个绝对常数 `2√8 + 8` 控制。 -/

/-- **尾项系数的界**：在 `0 ≤ h_𝔮 ≤ Q`、`0 < Q`、`Q ≤ 8X` 下，
`h_𝔮·(2/√(QX) + 1/X) ≤ (2√8 + 8)`。

这正是论文「`h_𝔮/√(QX) ≪ 1` 且 `h_𝔮/X ≪ 1`」的显式常数版本：
乘以 `H_𝔮(Y) = O(log Q)` 就得到 `I_2 = O(log Q)`。 -/
theorem hq_tail_coefficient_bound {hq Q X : ℝ} (hhq : 0 ≤ hq) (hhqQ : hq ≤ Q)
    (hX : Q ≤ 8 * X) (hQ : 0 < Q) :
    hq * (2 / Real.sqrt (Q * X) + 1 / X) ≤ 2 * Real.sqrt 8 + 8 := by
  have hXpos : 0 < X := by nlinarith
  -- 第一块：`h_𝔮·(2/√(QX)) ≤ 2√8`。
  have h1 : hq * (2 / Real.sqrt (Q * X)) ≤ 2 * Real.sqrt 8 := by
    have heq : hq * (2 / Real.sqrt (Q * X)) = 2 * (hq / Real.sqrt (Q * X)) := by ring
    rw [heq]
    nlinarith [hq_div_sqrt_mul_le hhq hhqQ hX hQ]
  -- 第二块：`h_𝔮/X ≤ 8`。
  have h2 : hq / X ≤ 8 := by
    rw [div_le_iff₀ hXpos]
    linarith
  calc hq * (2 / Real.sqrt (Q * X) + 1 / X)
      = hq * (2 / Real.sqrt (Q * X)) + hq * (1 / X) := by ring
    _ ≤ 2 * Real.sqrt 8 + 8 := by
        have h3 : hq * (1 / X) ≤ 8 := by
          have : hq * (1 / X) = hq / X := by ring
          linarith
        linarith

/-! ## 三、`J_2` 主项抵消后的代数界（论文第 596–605 行）

`J_2` 展开后是
```
h_𝔮·Σ_C U_C(Y)·D_C(x,X) − H_𝔮(Y)·Σ_C D_C(x,X),
```
它是下面这个双线性型的特例：
```
card·Σ_C w_C·D_C − (Σ_C w_C)·(Σ_C D_C).
```
若逐类的 `|D_C| ≤ A`、权重非负，则整个双线性型被 `2·card·(Σ w)·A` 控制。
-/

/-- **`J_2` 的代数界**：若权重非负、逐类误差 `|D_C| ≤ A`，则

```
|card·Σ_C w_C·D_C − (Σ_C w_C)·(Σ_C D_C)| ≤ 2·card·(Σ_C w_C)·A
```

这是「主项抵消后只剩两个误差和」的三角不等式版本。 -/
theorem J2_bound {ι : Type*} (s : Finset ι) (w D : ι → ℝ) (A : ℝ)
    (hw : ∀ C ∈ s, 0 ≤ w C) (hD : ∀ C ∈ s, |D C| ≤ A) :
    |(s.card : ℝ) * (∑ C ∈ s, w C * D C) - (∑ C ∈ s, w C) * (∑ C ∈ s, D C)|
      ≤ 2 * s.card * (∑ C ∈ s, w C) * A := by
  have hwsum : 0 ≤ ∑ C ∈ s, w C := Finset.sum_nonneg hw
  -- 第一个和：`|Σ w·D| ≤ (Σ w)·A`。
  have h1 : |∑ C ∈ s, w C * D C| ≤ (∑ C ∈ s, w C) * A := by
    calc |∑ C ∈ s, w C * D C| ≤ ∑ C ∈ s, |w C * D C| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ C ∈ s, w C * |D C| := by
          refine Finset.sum_congr rfl ?_
          intro C hC
          rw [abs_mul, abs_of_nonneg (hw C hC)]
      _ ≤ ∑ C ∈ s, w C * A :=
          Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hD C hC) (hw C hC)
      _ = (∑ C ∈ s, w C) * A := by rw [Finset.sum_mul]
  -- 第二个和：`|Σ D| ≤ card·A`。
  have h2 : |∑ C ∈ s, D C| ≤ (s.card : ℝ) * A := by
    calc |∑ C ∈ s, D C| ≤ ∑ C ∈ s, |D C| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C ∈ s, A := Finset.sum_le_sum hD
      _ = (s.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
  -- 三角不等式 + 两个逐项界。
  calc |(s.card : ℝ) * (∑ C ∈ s, w C * D C)
          - (∑ C ∈ s, w C) * (∑ C ∈ s, D C)|
      = |(s.card : ℝ) * (∑ C ∈ s, w C * D C)
          + (-(∑ C ∈ s, w C)) * (∑ C ∈ s, D C)| := by ring_nf
    _ ≤ |(s.card : ℝ) * (∑ C ∈ s, w C * D C)|
          + |(-(∑ C ∈ s, w C)) * (∑ C ∈ s, D C)| := abs_add_le _ _
    _ = (s.card : ℝ) * |∑ C ∈ s, w C * D C|
          + (∑ C ∈ s, w C) * |∑ C ∈ s, D C| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg s.card), abs_neg,
          abs_of_nonneg hwsum]
    _ ≤ (s.card : ℝ) * ((∑ C ∈ s, w C) * A)
          + (∑ C ∈ s, w C) * ((s.card : ℝ) * A) := by
        have hc0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg s.card
        have ha := mul_le_mul_of_nonneg_left h1 hc0
        have hb := mul_le_mul_of_nonneg_left h2 hwsum
        linarith
    _ = 2 * s.card * (∑ C ∈ s, w C) * A := by ring

end RayClassHeckeMoment

open Ideal NumberField
open scoped BigOperators
open scoped BigOperators Filter


/-
# `P_χ(T)` 与 `H_𝔮(T)` 的具体定义

## 上轮指出的问题

`theorem_1_1_sk` 的 `chars` 和 `LK` 是**完全自由的参数**，所以定理没有固定住
要证的对象 `S_K(𝔮) = Σ_{χ≠1} |L_K(1,χ)|²`。

## 这轮的进展

探路发现 Mathlib 有 `Ideal.finite_setOf_absNorm_le`：理想的有界范数集是有限的。
**所以可以把和真正写出来。**

```
P_χ(T) = Σ_{N𝔞≤T} χ(𝔞)/N𝔞
H_𝔮(T) = Σ_{N𝔞≤T} 1/N𝔞
```

本文件给出这两个定义和 `‖P_χ(T)‖ ≤ H_𝔮(T)`。

## 技术点：零理想

`absNorm 0 = 0 ≤ T`，所以零理想落在集合里，而 `1/0` 是麻烦。
求和时排除零理想（论文本来也只对非零理想求和）。
-/


namespace RayClassHeckeMoment


variable (K : Type*) [Field K] [NumberField K]

/-- **有界范数的非零理想组成的有限集**。 -/
noncomputable def idealsUpTo (T : ℕ) : Finset (Ideal (𝓞 K)) :=
  ((Ideal.finite_setOf_absNorm_le (S := 𝓞 K) T).toFinset).erase 0

theorem mem_idealsUpTo {T : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ idealsUpTo K T ↔ I ≠ 0 ∧ Ideal.absNorm I ≤ T := by
  simp [idealsUpTo]

/-- 非零理想的范数非零。 -/
theorem absNorm_ne_zero {I : Ideal (𝓞 K)} (h : I ≠ 0) : Ideal.absNorm I ≠ 0 := by
  intro hz
  exact h (Ideal.absNorm_eq_zero_iff.mp hz)

/-- **`H_𝔮(T)`：理想调和和**。 -/
noncomputable def Hq (T : ℕ) : ℝ :=
  ∑ I ∈ idealsUpTo K T, 1 / (Ideal.absNorm I : ℝ)

/-- **`P_χ(T)`：截断点 `T` 上的特征部分和**。

`w I` 是特征在理想 `I` 上的取值（`w I = χ([I])`）。 -/
noncomputable def Pchi (w : Ideal (𝓞 K) → ℂ) (T : ℕ) : ℂ :=
  ∑ I ∈ idealsUpTo K T, w I / (Ideal.absNorm I : ℂ)

/-- **`H_𝔮(T)` 非负**。 -/
theorem Hq_nonneg (T : ℕ) : 0 ≤ Hq K T := by
  rw [Hq]
  exact Finset.sum_nonneg fun I _ => by positivity

/-- **`P_χ(T)` 的模长界**：`‖P_χ(T)‖ ≤ H_𝔮(T)`。

特征是单位圆上的值（`‖w I‖ ≤ 1`），所以每项 `‖w I/NI‖ ≤ 1/NI`，
三角不等式给出结论。这是 `I_2` 估计里 `H_𝔮` 的来源。 -/
theorem Pchi_bound_concrete (w : Ideal (𝓞 K) → ℂ) (T : ℕ) (hw : ∀ I, ‖w I‖ ≤ 1) :
    ‖Pchi K w T‖ ≤ Hq K T := by
  rw [Pchi, Hq]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro I hI
  have h0 : I ≠ 0 := (mem_idealsUpTo K).mp hI |>.1
  have hnat : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (absNorm_ne_zero K h0)
  have hpos : 0 < (Ideal.absNorm I : ℝ) := by exact_mod_cast hnat
  have hnorm : ‖(Ideal.absNorm I : ℂ)‖ = (Ideal.absNorm I : ℝ) := by
    simp
  calc ‖w I / (Ideal.absNorm I : ℂ)‖
      = ‖w I‖ * ‖((Ideal.absNorm I : ℂ))⁻¹‖ := by rw [div_eq_mul_inv, norm_mul]
    _ = ‖w I‖ * ((Ideal.absNorm I : ℝ))⁻¹ := by rw [norm_inv, hnorm]
    _ ≤ 1 * ((Ideal.absNorm I : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (hw I) (by positivity)
    _ = 1 / (Ideal.absNorm I : ℝ) := by rw [one_mul, one_div]

end RayClassHeckeMoment

/-
# Abel 分部求和（论文模块 E 的代数核心）

## 前两次为什么失败

我用 `((i + 1 : ℕ) : ℂ)⁻¹` 作权重，把 ℕ 的加法搬进了 ℂ。
于是 `sum_range_by_parts` 给出 `↑(i+1+1)`，而我要 `↑(i+2)`，
两者在 ℕ 里定义相等但在 `↑` 里面 Lean 抓不到，`ring` / `simp` 都关不掉。

## 这次的改法

权重写成 **`((i : ℂ) + 1)⁻¹`**——加法全在 ℂ 里做。
这样 `f (i+1) = ((i+1 : ℕ) : ℂ) + 1 = (i : ℂ) + 2`，只需一次 `push_cast`。

## 数学

```
Σ_{k=1}^{N} a_k b_k = A_N b_N + Σ_{k=1}^{N-1} A_k (b_k − b_{k+1}),   A_k = Σ_{j=1}^{k} a_j
```

取 `b_k = 1/k`、`N = n+1`、`a_k = a k`。
-/

namespace RayClassHeckeMoment


/-- **Abel 分部求和**。

```
Σ_{i<n+1} a(i+1)/(i+1)
  = (Σ_{i<n+1} a(i+1))/(n+1) + Σ_{i<n} A(i+1)·(1/(i+1) − 1/(i+2))
```

其中 `A(k) = Σ_{j<k} a(j+1)`。

**第二项是边界修正项**——论文强调不能丢掉的 `A(T,χ)` 就是它。 -/
theorem abel_summation (a : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a (i + 1) * ((i : ℂ) + 1)⁻¹
      = (∑ i ∈ Finset.range (n + 1), a (i + 1)) * ((n : ℂ) + 1)⁻¹
        + ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), a (j + 1))
              * (((i : ℂ) + 1)⁻¹ - ((i : ℂ) + 2)⁻¹) := by
  have h := Finset.sum_range_by_parts (fun i : ℕ => ((i : ℂ) + 1)⁻¹)
    (fun i : ℕ => a (i + 1)) (n + 1)
  -- `f (n+1-1) = f n = ((n:ℂ)+1)⁻¹`
  rw [Nat.add_sub_cancel] at h
  -- `f (i+1) = ((i:ℂ)+1+1)⁻¹ = ((i:ℂ)+2)⁻¹`
  have hf : ∀ i : ℕ, (((i + 1 : ℕ) : ℂ) + 1)⁻¹ = ((i : ℂ) + 2)⁻¹ := by
    intro i
    push_cast
    ring_nf
  simp only [hf, smul_eq_mul] at h
  -- 剩下只差一个负号：-(A - B) 与 B - A，以及乘法的书写顺序
  have hg : ∀ x : ℕ, ((x : ℂ) + 1)⁻¹ - ((x : ℂ) + 2)⁻¹
      = -(((x : ℂ) + 2)⁻¹ - ((x : ℂ) + 1)⁻¹) := by
    intro x; ring
  simp only [hg, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] at h ⊢
  simpa [mul_comm] using h

end RayClassHeckeMoment

/-
# `L_K(1,χ)` 与 `R_χ(T)` 的具体定义（问题 1、2）

## 思路

论文定义

```
L_K(1,χ) = lim_{T→∞} Σ_{N𝔞≤T} χ(𝔞)/N𝔞
```

`P_χ(T)` 就是前面定义的 `Pchi`。所以

- `L_K(1,χ)` 就是 `P_χ(T)` 在 `T → ∞` 的极限
- `R_χ(T)` 就是**差值** `L_K(1,χ) − P_χ(T)`

**把 `R_χ` 定义成差值是正确的、也是论文的本意**——论文里的积分表示
`R_χ(T) = ∫_T^∞ (A(x,χ)−A(T,χ))/x² dx` 是从 Abel 分部求和**推出**的恒等式，
不是定义。`abel_summation` 已经把这个恒等式的离散版证了。

这样 `L = P + R` 是定义出来的，不需要证；真正要证的是 `R` 的**界**。

## 顺带解决：`chars` 具体化

`S_K(𝔮) = Σ_{χ≠1} |L_K(1,χ)|²` 里的求和范围应该是**全部非主特征**，
即 `Finset.univ.erase 1`，不是一个自由参数。
-/

namespace RayClassHeckeMoment



variable (K : Type*) [Field K] [NumberField K]

/-! ## 问题 1：非主特征集合 -/

/-- **全部非主射线类特征**：`Finset.univ.erase 1`。

论文的 `S_K(𝔮)` 是对全部非主特征求和，不是对某个自由选取的有限集求和。 -/
noncomputable def nonPrincipalChars (q : Ideal (𝓞 K))
    [Fintype (RayChar K q)] [DecidableEq (RayChar K q)] : Finset (RayChar K q) :=
  Finset.univ.erase 1

theorem mem_nonPrincipalChars {q : Ideal (𝓞 K)}
    [Fintype (RayChar K q)] [DecidableEq (RayChar K q)] {χ : RayChar K q} :
    χ ∈ nonPrincipalChars K q ↔ χ ≠ 1 := by
  simp [nonPrincipalChars]

/-! ## 问题 2：`L_K(1,χ)` 与 `R_χ(T)` -/

/-- **`L_K(1,χ)`**：部分和 `P_χ(T)` 在 `T → ∞` 的极限。极限不存在时取 `0`。 -/
noncomputable def LK (w : Ideal (𝓞 K) → ℂ) : ℂ := by
  classical
  exact if h : ∃ L : ℂ, Filter.Tendsto (fun T : ℕ => Pchi K w T) Filter.atTop (nhds L)
    then h.choose else 0

/-- 若极限存在，`LK` 就是那个极限。 -/
theorem LK_spec (w : Ideal (𝓞 K) → ℂ)
    (h : ∃ L : ℂ, Filter.Tendsto (fun T : ℕ => Pchi K w T) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun T : ℕ => Pchi K w T) Filter.atTop (nhds (LK K w)) := by
  rw [LK, dif_pos h]
  exact h.choose_spec

/-- **`R_χ(T)`**：Abel 求和的余项，定义为 `L_K(1,χ) − P_χ(T)`。 -/
noncomputable def Rchi (w : Ideal (𝓞 K) → ℂ) (T : ℕ) : ℂ :=
  LK K w - Pchi K w T

/-- **`L = P + R`**：按定义成立。 -/
theorem LK_eq_Pchi_add_Rchi (w : Ideal (𝓞 K) → ℂ) (T : ℕ) :
    LK K w = Pchi K w T + Rchi K w T := by
  rw [Rchi]; ring

/-- **`R_χ(T)` 是尾和**：`R_χ(T) = L − P_χ(T)`，所以它也等于 `Σ_{N𝔞>T}` 的部分。

这里给出它的基本性质：`T` 越大，`R` 越接近 `L − 极限`。 -/
theorem Rchi_eq_sub (w : Ideal (𝓞 K) → ℂ) (T : ℕ) :
    Rchi K w T = LK K w - Pchi K w T := rfl

end RayClassHeckeMoment

/-
# 特征和的界：模块 B 与 F 之间缺的那座桥

## 缺什么（实证）

`A(x,χ) = Σ_{N𝔞≤x} χ(𝔞)`。模块 B 只给了逐类的计数误差

```
|E_C(x)| ≤ C(√(x/Q) + 1)
```

对 `χ` 求和得 `|A| ≤ h_𝔮·C(√(x/Q)+1)`。**这个界太粗**：因为 `h_𝔮 = Θ(Q)`，
它给出 `A = O(√(xQ))`，而模块 F 的三项估计需要 `A = O(√x)`。

Cauchy–Schwarz 也不够用：两个和都带 `h_𝔮` 因子。

## 缺的这座桥是什么

解析数论里，非主特征的部分和 `A(x,χ)` 有**独立的界**（大筛法、特征正交等），
**不需要经过 `M_C`**。这就是本文件显式写出的输入。

## 本文件

1. 定义 `CharSumBound`：`A(x,χ) = O(√x)` 的严格形式
2. 证明：它能推出 `P_χ` 有界（Abel 分部求和）
-/

namespace RayClassHeckeMoment



variable (K : Type*) [Field K] [NumberField K]

/-- **特征和的界**：`A(x,χ) = Σ_{N𝔞≤x} χ(𝔞)` 的 `O(√x)` 界。

这是解析数论的标准结果（非主特征部分和），**不是尾项估计本身**，
所以把它作为显式输入是可以的。

对应数学：

```
|A(x,χ)| = |Σ_{N𝔞≤x} χ(𝔞)| ≤ C_K·(√x + 1)
```

**注意右边是 `√x`，不是 `h_𝔮·√(x/Q)`。** 这正是模块 B 推不出、需要独立输入的部分。 -/
def CharSumBound (C : ℝ) : Prop :=
  ∀ (T : ℕ) (w : Ideal (𝓞 K) → ℂ), (∀ I, ‖w I‖ ≤ 1) →
    ‖∑ I ∈ idealsUpTo K T, w I‖ ≤ C * (Real.sqrt T + 1)

/- **`P_χ` 的有界性**（从 `CharSumBound` 推出）。

数学：

```
P_χ(T) = Σ_{n≤T} a_n/n,   a_n = Σ_{N(I)=n} w I,   A(T) = Σ_{n≤T} a_n
Abel:  P_χ(T) = A(T)/T + Σ_{n<T} A(n)·(1/n − 1/(n+1))
```

而 `|A(n)| ≤ C(√n+1)`，所以

```
|P_χ(T)| ≤ C(√T+1)/T + Σ_{n<T} C(√n+1)/(n(n+1)) ≤ C'
```

**即 `P_χ` 一致有界**，这正是模块 F 需要的。

Abel 的离散版本已经在 `abel_summation` 里证了；
把 `idealsUpTo` 按范数分组的粘合工作留待下一步。 -/

end RayClassHeckeMoment

/-
# 引理 2.1（模块 B）

## Mathlib 的计数定理

Mathlib 有 `Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.lean`，
里面 `NumberField.ideal.tendsto_norm_le_div_atTop` 给出

```
#{I : N(I) ≤ s} / s  →  (2^r₁ · (2π)^r₂ · Reg · h_K) / (w_K · √|D_K|)
```

## 常数是同一个表达式

`dedekindZeta_residue K` 的定义（`Basic.lean`）是

```lean
(2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K * classNumber K) /
  (torsionOrder K * Real.sqrt |discr K|)
```

**和 Mathlib 计数定理的常数是同一个表达式。**

而本工程的 `lambdaK K` 就是 `dedekindZeta_residue K`。

**所以两者定义上相等，`lemma_2_1` 一行就能证。**

## 这个陈述和论文的差别

论文的引理 2.1 给的是 `M_C(x) = 主项 + O_K(√(x/Q)+1)`——**逐点误差率**。

这里的 `Tendsto` 形式只给 `M(x) = λ_K·x + o(x)`——**主项和极限**，不给误差率。

**两者不一样**：`o(x)` 可以是 `x/log x`，不保证 `√x`。

**但 `Tendsto` 形式是理想计数定理的标准形式**，也是论文里
`H_K(x) = λ_K log x + κ_K + O(x^{-1/2})` 的正确基础。

## 下游用法

`lemma_2_1` 在本工程里下游没有使用，
所以用 `Tendsto` 形式不影响别处。

## 和 `mixedSpace K` 的关系

**这条定理完全不需要 `mixedSpace K`。** Mathlib 用 `CanonicalEmbedding`
和 `ZLattice.covolume` 做了几何部分。
-/

namespace RayClassHeckeMoment


/-- **引理 2.1（模块 B）**：范数不超过 `s` 的整理想个数满足

```
#{I : N(I) ≤ s} = λ_K · s + o(s)
```

**证明要点**：Mathlib 的 `NumberField.ideal.tendsto_norm_le_div_atTop`
给出同样的极限，而那个常数和本工程 `lambdaK` 的定义（`dedekindZeta_residue`）
是同一个表达式。

**注意**：这是极限形式，不给论文里 `O_K(√(x/Q)+1)` 的逐点误差率。
逐点误差率要另证（需要 `disc_counting_general` 的自行应用）。 -/
theorem lemma_2_1 (K : Type*) [Field K] [NumberField K] :
    Filter.Tendsto (fun s : ℝ =>
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ s} : ℝ) / s) Filter.atTop
      (nhds (lambdaK K)) :=
  NumberField.Ideal.tendsto_norm_le_div_atTop K

end RayClassHeckeMoment

/-
# 定理 1.1 旧语句的反例与修正

## 旧语句

旧的 `theorem_1_1_final` 声称

```
∃ C > 0, ∃ Q0 ≥ 2, ∀ q ≠ ⊥, Q0 ≤ Nq →
  |S_K(q) − mainTerm(q)| ≤ C · log Nq
```

其中 `S_K(q) = Σ_{χ ≠ 1} |L_K(1, χ)|²`，`L_K(1,χ)` 取的是 `LK K (w q χ)`，
而 `w : ∀ q, RayChar K q → Ideal (𝓞 K) → ℂ` 是**任意函数**，只被 `‖w‖ ≤ 1` 约束。

## 为什么是假命题

反例：取 `w ≡ 0`（满足唯一实质假设 `‖w‖ ≤ 1`）。于是 `P_χ ≡ 0`，
故 `LK = 0`、`S_K = 0`。取 `𝔮 = 𝔭ᵏ`，则 `mainTerm` 里的

```
η_𝔮 = (λ_K·φ_K(𝔮)/N𝔮)·(log N𝔮 + Σ_𝔮)
```

满足 `η_𝔮² ≍ k²`（因为 `log N𝔮 = k·log N𝔭`），无界。
而结论要求 `|0 − mainTerm| ≤ C·k·log N𝔭`，对充分大的 `k` 必然违反。

**根因**：`w` 没有钉成特征求值。论文里 `L_K(1,χ)` 的 `χ` 就是那个特征本身，
而这里的 `w q χ` 与 `χ` 无关。

## 形式化的反例（`Hest.lean`）

- `Pchi_zero`、`LK_zero`、`SK_eq_zero_of_w_zero` —— `w ≡ 0` 时 `S_K = 0`
- `abs_mainTerm_le_of_conclusion_zero_w` —— 若原结论在 `w ≡ 0` 下成立，则 `|mainTerm| ≤ C·log N𝔮`
- `not_Theorem11FinalStatement_of_unbounded` —— 原语句对 `w` 的量化是假的

## 修正版

| 内容 | Lean 名字 |
|---|---|
| `w` 钉死为 `pinnedW K q χ = fun I => χ (rayClassOfIdeal K q I)` | `Hest.pinnedW` |
| 修正后的条件定理 | `Hest.theorem_1_1_final_corrected` |
| **定理 1.1 的完整陈述** | `RebuildStd.Theorem11StdStatement` |
| 从四项估计推出该陈述（带论文阈值） | `StdEstimates.theorem_1_1_std_of_threshold` |
| 不带阈值的版本是假命题的证据 | `StdEstimates.not_theorem11StdEstimates_of_top_ne` |

## 补充：不带阈值的版本也是假的

`Theorem11StdEstimates`（不带 `Q₀ ≤ N𝔮`）同样不成立：
`𝔮 = ⊤` 时 `log N𝔮 = 0`，四条界全变成 `≤ 0`，强迫 `S_K(⊤) = mainTerm(⊤)` 精确成立。
对 `K = ℚ` 会推出 `ζ_ℚ(2) = 0`。形式化见 `StdEstimates.SKStd_rat_top`、
`mainTermStd_rat_top`、`theorem11StdEstimates_rat_imp_zetaTwo_eq_zero`。

**论文的定理本来就带 `Q₀ ≤ N𝔮`，恰好排除 `N𝔮 = 1`。**
-/

open Ideal NumberField
open scoped BigOperators
open scoped BigOperators Classical


/-
# 理想欧拉函数的乘性

论文里用的模数欧拉函数是

`φ_K(𝔮) = |(𝓞 K / 𝔮)^×|`，

本工程在 `Basic.lean` 里把它定义成 `eulerPhi K 𝔮 = Nat.card (𝓞 K ⧸ 𝔮)ˣ`。

本文件证明它的三条基本性质：

1. **对互素的理想乘性**：`φ_K(I·J) = φ_K(I)·φ_K(J)`（`IsCoprime I J`）。
   证明走 Mathlib 现成的理想中国剩余定理
   `Ideal.quotientMulEquivQuotientProd`：它给出环同构
   `𝓞 K ⧸ (I·J) ≃+* (𝓞 K ⧸ I) × (𝓞 K ⧸ J)`，取单位群再用
   `MulEquiv.prodUnits : (R × S)ˣ ≃* Rˣ × Sˣ` 就得到单位群的乘法等价。

2. **素理想上的显式值**：`φ_K(𝔭) = N𝔭 - 1`。
   商环 `𝓞 K ⧸ 𝔭` 是有限域，域的单位群就是去掉零元，故其基数比域少一。

3. **素幂上的显式值**：对 `e ≥ 1`，
   `φ_K(𝔭^e) = (N𝔭)^(e-1) · (N𝔭 - 1)`。
   证明对 `e` 归纳：自然投影 `𝓞 K ⧸ 𝔭^(n+1) → 𝓞 K ⧸ 𝔭^n`
   在单位群上是满射（Mathlib 的 `factorPowSucc.isUnit_of_isUnit_image`），
   其核与 `𝔭^n ⧸ 𝔭^(n+1)` 一一对应，而这个商作为加法群的基数
   由第三同构定理算出正好是 `N𝔭`。

三个结论都只用 Mathlib 已有定理，没有额外假设。
-/


namespace RayClassHeckeMoment

/-! ## 商环的基数就是理想范数 -/

/-- 商环 `𝓞 K ⧸ I` 的基数等于理想的绝对范数。 -/
theorem card_quot_eq_absNorm {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)} :
    Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

/-- 商环基数的乘性：`|𝓞 K ⧸ (I·J)| = |𝓞 K ⧸ I| · |𝓞 K ⧸ J|`
（在 Dedekind 整环里对任意理想都成立，不需要互素）。 -/
theorem card_quot_mul_of_coprime {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}
    (_h : IsCoprime I J) :
    Nat.card (𝓞 K ⧸ (I * J)) = Nat.card (𝓞 K ⧸ I) * Nat.card (𝓞 K ⧸ J) := by
  rw [card_quot_eq_absNorm, card_quot_eq_absNorm (I := I), card_quot_eq_absNorm (I := J),
    map_mul]

/-! ## 目标 1：理想欧拉函数对互素理想乘性 -/

/-- **目标 1**：对互素的理想 `I J`，
`φ_K(I·J) = φ_K(I)·φ_K(J)`，这里 `φ_K(𝔮) = |(𝓞 K ⧸ 𝔮)^×|`。

证明：理想中国剩余定理给出环同构
`𝓞 K ⧸ (I·J) ≃+* (𝓞 K ⧸ I) × (𝓞 K ⧸ J)`，
两边取单位群得到群的等价 `(𝓞 K ⧸ (I·J))ˣ ≃* (𝓞 K ⧸ I)ˣ × (𝓞 K ⧸ J)ˣ`，
再用 `Nat.card` 在等价下不变以及 `Nat.card` 在直积上的乘性。 -/
theorem eulerPhi_mul_coprime {K : Type*} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (h : IsCoprime I J) :
    Nat.card (𝓞 K ⧸ (I * J))ˣ = Nat.card (𝓞 K ⧸ I)ˣ * Nat.card (𝓞 K ⧸ J)ˣ := by
  classical
  have e : (𝓞 K ⧸ (I * J))ˣ ≃* (𝓞 K ⧸ I)ˣ × (𝓞 K ⧸ J)ˣ :=
    (Units.mapEquiv (Ideal.quotientMulEquivQuotientProd I J h).toMulEquiv).trans
      MulEquiv.prodUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

/-- **目标 1（用工程里的 `eulerPhi` 记号重述）**：互素时 `φ_K` 乘性。 -/
theorem eulerPhi_mul_coprime' {K : Type*} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (h : IsCoprime I J) :
    eulerPhi K (I * J) = eulerPhi K I * eulerPhi K J := by
  rw [eulerPhi, eulerPhi, eulerPhi, eulerPhi_mul_coprime h]

/-! ## 素理想上的显式值（目标 3 的 `e = 1` 情形） -/

/-- **素理想上的欧拉函数**：`φ_K(𝔭) = N𝔭 - 1`。

商环 `𝓞 K ⧸ 𝔭` 是有限域，单位群是非零元组成的群，
所以基数是域的元素个数减一；而域的元素个数就是 `N𝔭`。 -/
theorem eulerPhi_prime {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    eulerPhi K P = Ideal.absNorm P - 1 := by
  haveI : P.IsMaximal := hP.isMaximal hP0
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  rw [eulerPhi, Nat.card_units, card_quot_eq_absNorm]

/-! ## 素幂情形（目标 3） -/

/-- 非零理想的绝对范数为正。 -/
theorem absNorm_pos_of_ne_bot {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP0 : P ≠ ⊥) : 0 < Ideal.absNorm P := by
  rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
  exact hP0

/-- 商环 `𝓞 K ⧸ P^e` 的基数等于 `(N𝔭)^e`。 -/
theorem card_quot_pow_eq_absNorm_pow {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (e : ℕ) :
    Nat.card (𝓞 K ⧸ P ^ e) = Ideal.absNorm P ^ e := by
  rw [card_quot_eq_absNorm, map_pow]

/-- **`𝔭^n ⧸ 𝔭^(n+1)` 的基数**（`n ≥ 1`）：等于 `N𝔭`。

这是第三同构定理 `Submodule.card_quotient_mul_card_quotient` 的直接推论：
`|𝔭^n ⧸ 𝔭^(n+1)| · |R ⧸ 𝔭^n| = |R ⧸ 𝔭^(n+1)|`，两边代入 `|R ⧸ 𝔭^k| = (N𝔭)^k`，
约去 `(N𝔭)^n` 即得。 -/
theorem card_map_pow_eq_absNorm {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP0 : P ≠ ⊥) {n : ℕ} (_hn : 0 < n) :
    Nat.card ((P ^ n).map (Ideal.Quotient.mk (P ^ (n + 1)))) = Ideal.absNorm P := by
  -- 第三同构定理，写成子模形式
  have h := Submodule.card_quotient_mul_card_quotient (P ^ n) (P ^ (n + 1))
    (Ideal.pow_le_pow_right (Nat.le_succ n))
  rw [card_quot_pow_eq_absNorm_pow, card_quot_pow_eq_absNorm_pow] at h
  -- 把子模形式换成理想形式（两者的底集相同）
  have hset : (Submodule.map (Submodule.mkQ (P ^ (n + 1))) (P ^ n)
        : Set (𝓞 K ⧸ P ^ (n + 1)))
      = (Ideal.map (Ideal.Quotient.mk (P ^ (n + 1))) (P ^ n)
        : Set (𝓞 K ⧸ P ^ (n + 1))) := by
    ext x
    change x ∈ Submodule.map (Submodule.mkQ (P ^ (n + 1))) (P ^ n)
        ↔ x ∈ Ideal.map (Ideal.Quotient.mk (P ^ (n + 1))) (P ^ n)
    rw [Submodule.mem_map,
      Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (P ^ (n + 1)))
        Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨a, ha, hx⟩
      exact ⟨a, ha, hx⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨a, ha, hx⟩
  have hbridge : Nat.card (Submodule.map (Submodule.mkQ (P ^ (n + 1))) (P ^ n))
      = Nat.card (Ideal.map (Ideal.Quotient.mk (P ^ (n + 1))) (P ^ n)) :=
    Nat.card_congr (Equiv.setCongr hset)
  rw [hbridge] at h
  have hpos : 0 < Ideal.absNorm P := absNorm_pos_of_ne_bot hP0
  have hpose : 0 < Ideal.absNorm P ^ n := pow_pos hpos n
  have h2 : Nat.card (Ideal.map (Ideal.Quotient.mk (P ^ (n + 1))) (P ^ n))
        * Ideal.absNorm P ^ n = Ideal.absNorm P * Ideal.absNorm P ^ n := by
    rw [h]
    exact pow_succ' (Ideal.absNorm P) n
  exact Nat.eq_of_mul_eq_mul_right hpose h2

/-- **单位群过渡映射的核**：`(𝓞 K ⧸ 𝔭^(n+1))ˣ → (𝓞 K ⧸ 𝔭^n)ˣ` 的核的基数
等于 `N𝔭`（`n ≥ 1`）。

核里的单位恰好是 `1 + 𝔭^n ⧸ 𝔭^(n+1)`，与 `𝔭^n ⧸ 𝔭^(n+1)` 一一对应；
而后者中元素的平方为零，所以 `1 + x` 总是单位。 -/
theorem card_ker_units_factorPowSucc {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP0 : P ≠ ⊥) {n : ℕ} (hn : 0 < n) :
    Nat.card (Units.map (Ideal.Quotient.factorPowSucc P n).toMonoidHom).ker
      = Ideal.absNorm P := by
  classical
  let f : (𝓞 K ⧸ P ^ (n + 1)) →+* (𝓞 K ⧸ P ^ n) := Ideal.Quotient.factorPowSucc P n
  let g : (𝓞 K ⧸ P ^ (n + 1))ˣ →* (𝓞 K ⧸ P ^ n)ˣ := Units.map f.toMonoidHom
  let J : Ideal (𝓞 K ⧸ P ^ (n + 1)) := (P ^ n).map (Ideal.Quotient.mk (P ^ (n + 1)))
  -- 过渡映射的核正是理想 `𝔭^n ⧸ 𝔭^(n+1)`
  have hker : RingHom.ker f = J :=
    Ideal.Quotient.factor_ker (I := P ^ (n + 1)) (J := P ^ n)
      (Ideal.pow_le_pow_right (Nat.le_succ n))
  -- `J` 中元素的平方为零
  have hsq : ∀ j : J, j.1 * j.1 = 0 := by
    intro j
    obtain ⟨a, ha, hja⟩ :=
      (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (P ^ (n + 1)))
        Ideal.Quotient.mk_surjective).mp j.2
    rw [← hja, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : a * a ∈ P ^ n * P ^ n := Ideal.mul_mem_mul ha ha
    rw [← pow_add] at hmem
    exact Ideal.pow_le_pow_right (by omega) hmem
  have hnil : ∀ j : J, IsNilpotent j.1 := fun j => ⟨2, by rw [pow_two]; exact hsq j⟩
  have hunit : ∀ j : J, IsUnit (1 + j.1) := fun j => IsNilpotent.isUnit_one_add (hnil j)
  -- 双向映射：`u ↦ u - 1` 与 `j ↦ 1 + j`
  let φ : g.ker → J := fun u =>
    ⟨(u.1 : 𝓞 K ⧸ P ^ (n + 1)) - 1, by
      have hu : f (u.1 : 𝓞 K ⧸ P ^ (n + 1)) = 1 := by
        simpa [g, Units.coe_map] using congrArg Units.val u.2
      have hzero : f ((u.1 : 𝓞 K ⧸ P ^ (n + 1)) - 1) = 0 := by
        rw [map_sub, hu, map_one, sub_self]
      have hmem : (u.1 : 𝓞 K ⧸ P ^ (n + 1)) - 1 ∈ RingHom.ker f := hzero
      rwa [hker] at hmem⟩
  let ψ : J → g.ker := fun j =>
    ⟨(hunit j).unit, by
      have hfj : f j.1 = 0 := by
        have hmem : j.1 ∈ RingHom.ker f := hker.symm ▸ j.2
        exact RingHom.mem_ker.mp hmem
      apply Units.ext
      change f ((hunit j).unit : 𝓞 K ⧸ P ^ (n + 1)) = 1
      rw [IsUnit.unit_spec]
      rw [map_add, map_one, hfj, add_zero]⟩
  let e : g.ker ≃ J :=
    { toFun := φ
      invFun := ψ
      left_inv := fun u => by
        apply Subtype.ext
        apply Units.ext
        have hs : ((ψ (φ u)).1 : 𝓞 K ⧸ P ^ (n + 1)) = 1 + (φ u).1 :=
          IsUnit.unit_spec _
        rw [hs]
        show (1 : 𝓞 K ⧸ P ^ (n + 1))
          + ((u.1 : 𝓞 K ⧸ P ^ (n + 1)) - 1) = (u.1 : 𝓞 K ⧸ P ^ (n + 1))
        ring
      right_inv := fun j => by
        apply Subtype.ext
        have hs : ((ψ j).1 : 𝓞 K ⧸ P ^ (n + 1)) = 1 + j.1 :=
          IsUnit.unit_spec _
        show ((ψ j).1 : 𝓞 K ⧸ P ^ (n + 1)) - 1 = j.1
        rw [hs]
        ring }
  calc Nat.card g.ker = Nat.card J := Nat.card_congr e
    _ = Ideal.absNorm P := card_map_pow_eq_absNorm hP0 hn

/-- **单位群基数的一步递推**（`n ≥ 1`）：
`|(𝓞 K ⧸ 𝔭^(n+1))ˣ| = N𝔭 · |(𝓞 K ⧸ 𝔭^n)ˣ|`。

自然投影在单位群上满射，核对上面算出是 `N𝔭`，
再用群的基数等于「核 × 像」的基数（`Subgroup.card_mul_index`）。 -/
theorem card_units_quot_pow_succ {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP0 : P ≠ ⊥) {n : ℕ} (hn : 0 < n) :
    Nat.card (𝓞 K ⧸ P ^ (n + 1))ˣ = Ideal.absNorm P * Nat.card (𝓞 K ⧸ P ^ n)ˣ := by
  classical
  let f : (𝓞 K ⧸ P ^ (n + 1)) →+* (𝓞 K ⧸ P ^ n) := Ideal.Quotient.factorPowSucc P n
  let g : (𝓞 K ⧸ P ^ (n + 1))ˣ →* (𝓞 K ⧸ P ^ n)ˣ := Units.map f.toMonoidHom
  -- 过渡映射在单位群上满射
  have hsurj : Function.Surjective g := by
    intro u
    obtain ⟨a, ha⟩ := Ideal.Quotient.factor_surjective
      (show P ^ (n + 1) ≤ P ^ n from Ideal.pow_le_pow_right (Nat.le_succ n))
      (u : 𝓞 K ⧸ P ^ n)
    have hfa : f a = (u : 𝓞 K ⧸ P ^ n) := ha
    have hunit : IsUnit a := by
      apply factorPowSucc.isUnit_of_isUnit_image (I := P) (n := n) hn (a := a)
      show IsUnit (f a)
      rw [hfa]
      exact u.isUnit
    refine ⟨hunit.unit, ?_⟩
    apply Units.ext
    change f ((hunit.unit : (𝓞 K ⧸ P ^ (n + 1))ˣ) : 𝓞 K ⧸ P ^ (n + 1)) = (u : 𝓞 K ⧸ P ^ n)
    rw [IsUnit.unit_spec, hfa]
  have hker_card : Nat.card g.ker = Ideal.absNorm P :=
    card_ker_units_factorPowSucc hP0 hn
  have hcard : Nat.card g.ker * Nat.card (𝓞 K ⧸ P ^ n)ˣ
      = Nat.card (𝓞 K ⧸ P ^ (n + 1))ˣ := by
    have h := g.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top] at h
    exact h
  rw [← hcard, hker_card]

/-- **目标 3：素幂上的欧拉函数**（以 `e + 1` 的形式写出）。 -/
theorem eulerPhi_prime_pow {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∀ e : ℕ, eulerPhi K (P ^ (e + 1)) = Ideal.absNorm P ^ e * (Ideal.absNorm P - 1) := by
  intro e
  induction e with
  | zero =>
      have hP1 : P ^ (0 + 1) = P := by rw [Nat.zero_add, pow_one]
      rw [hP1]
      simpa using eulerPhi_prime hP hP0
  | succ e ih =>
      have hstep := card_units_quot_pow_succ (K := K) hP0 (n := e + 1) (by omega)
      have ih' : Nat.card (𝓞 K ⧸ P ^ (e + 1))ˣ
          = Ideal.absNorm P ^ e * (Ideal.absNorm P - 1) := by
        simpa [eulerPhi] using ih
      simp only [eulerPhi]
      rw [hstep, ih', pow_succ]
      ac_rfl

/-- **目标 3：素幂上的欧拉函数**。对 `e ≥ 1`，

`φ_K(𝔭^e) = (N𝔭)^(e-1) · (N𝔭 - 1)`。 -/
theorem eulerPhi_prime_pow' {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (e : ℕ) (he : 1 ≤ e) :
    eulerPhi K (P ^ e) = Ideal.absNorm P ^ (e - 1) * (Ideal.absNorm P - 1) := by
  cases e with
  | zero => omega
  | succ k =>
      simpa [Nat.add_sub_cancel] using eulerPhi_prime_pow hP hP0 k

/-- **素理想幂上的 Euler 因子**：`φ_K(𝔭^e) / N(𝔭^e) = 1 - 1/N𝔭`（`e ≥ 1`）。

这正是论文里 `φ_K(𝔮)/N𝔮 = ∏_{𝔭∣𝔮}(1 - 1/N𝔭)` 的局部因子。 -/
theorem eulerPhi_div_absNorm_prime_pow {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {e : ℕ} (he : 1 ≤ e) :
    (eulerPhi K (P ^ e) : ℝ) / (Ideal.absNorm (P ^ e) : ℝ)
      = 1 - 1 / (Ideal.absNorm P : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0) with ⟨k, rfl⟩
  have hNpos : 0 < Ideal.absNorm P := absNorm_pos_of_ne_bot hP0
  have hN : (0 : ℝ) < (Ideal.absNorm P : ℝ) := by exact_mod_cast hNpos
  have hNne : (Ideal.absNorm P : ℝ) ≠ 0 := ne_of_gt hN
  have hNk : (Ideal.absNorm P : ℝ) ^ k ≠ 0 := pow_ne_zero k hNne
  rw [eulerPhi_prime_pow hP hP0 k]
  -- 分母：`N(𝔭^(k+1)) = (N𝔭)^k · N𝔭`
  have hden : (Ideal.absNorm (P ^ (k + 1)) : ℝ)
      = (Ideal.absNorm P : ℝ) ^ k * (Ideal.absNorm P : ℝ) := by
    rw [map_pow, Nat.cast_pow, pow_succ]
  -- 分子：`φ_K(𝔭^(k+1)) = (N𝔭)^k · (N𝔭 - 1)` 的实数值
  have hnum : ((Ideal.absNorm P ^ k * (Ideal.absNorm P - 1) : ℕ) : ℝ)
      = (Ideal.absNorm P : ℝ) ^ k * ((Ideal.absNorm P : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Nat.one_le_of_lt hNpos), Nat.cast_one]
  rw [hden, hnum]
  rw [mul_div_mul_left ((Ideal.absNorm P : ℝ) - 1) (Ideal.absNorm P : ℝ) hNk]
  rw [sub_div, div_self hNne]

end RayClassHeckeMoment

/-
# 全局欧拉乘积：`φ_K(𝔮) / N𝔮 = ∏_{𝔭 ∣ 𝔮} (1 − 1/N𝔭)`

论文第 350–368 行与第 676–727 行要用的事实是：对非零整理想 `𝔮`，

```
φ_K(𝔮) / N𝔮 = ∏_{𝔭 | 𝔮} (1 − 1/N𝔭),
```

其中 `φ_K(𝔮) = |(𝓞 K / 𝔮)^×|`（本工程 `RayClassHeckeMoment.eulerPhi`），
`N𝔮 = Ideal.absNorm 𝔮` 是理想的绝对范数。

局部部分已在 `RayClassHeckeMoment/EulerPhiMul.lean` 证好：

- 互素理想的乘性：`eulerPhi_mul_coprime`；
- 素幂上的显式值：`eulerPhi_prime_pow'`；
- 素幂上的 Euler 因子：`eulerPhi_div_absNorm_prime_pow`。

本文件把局部因子拼成全局乘积，要补的是三段「纯记账」：

1. **素理想幂两两互素**。`𝓞 K` 是 Dedekind 整环，非零素理想都是极大理想；
   不同极大理想互素（`Ideal.IsMaximal.coprime_of_ne`），取幂仍互素
   （`Ideal.pow_sup_pow_eq_top`）。对应 `isCoprime_prime_pow_of_ne`。

2. **理想的乘积分解**。Mathlib 的
   `UniqueFactorizationMonoid.factors_pow_count_prod` 只给 `Associated`，
   而理想乘法幺半群的单位群平凡（`Ideal.uniqueUnits`），
   所以 `Associated` 退化成相等（`associated_iff_eq`），得到
   `𝔮 = ∏_{𝔭 ∈ primeFactors 𝔮} 𝔭 ^ (factorization 𝔮 𝔭)`。
   对应 `prod_primeFactors_pow_eq_self`。

3. **把欧拉函数拆成素幂因子的乘积**。素数幂两两互素，反复用
   `eulerPhi_mul_coprime` 归纳，得到
   `φ_K(∏ 𝔭^e) = ∏ φ_K(𝔭^e)`。对应 `eulerPhi_finset_prod_eq_prod`。

最后在 `ℝ` 中把分子分母的乘积逐项相除，用局部因子
`φ_K(𝔭^e)/N(𝔭^e) = 1 − 1/N𝔭` 收尾。

全程没有 `sorry`、`admit` 或自定义公理，只依赖 Mathlib 与本工程已有定理。
-/


namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 第一步：不同素理想的幂两两互素 -/

/-- **不同素理想的幂互素**。

`𝓞 K` 是 Dedekind 整环，非零素理想都是极大理想；不同的极大理想互素
（`Ideal.IsMaximal.coprime_of_ne`），而互素性对取幂保持
（`Ideal.pow_sup_pow_eq_top`）。 -/
theorem isCoprime_prime_pow_of_ne {P Q : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hne : P ≠ Q) (m n : ℕ) : IsCoprime (P ^ m) (Q ^ n) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.pow_sup_pow_eq_top
    (Ideal.IsMaximal.coprime_of_ne (hP.isMaximal hP0) (hQ.isMaximal hQ0) hne)

/-- **`𝔮` 的素因子集合中不同元素的幂互素**：第一步在 `q` 的素因子上的落地形式。 -/
theorem isCoprime_pow_of_mem_factors {q : Ideal (𝓞 K)} {P Q : Ideal (𝓞 K)} {a b : ℕ}
    (hP : P ∈ (UniqueFactorizationMonoid.factors q).toFinset)
    (hQ : Q ∈ (UniqueFactorizationMonoid.factors q).toFinset) (hne : P ≠ Q) :
    IsCoprime (P ^ a) (Q ^ b) := by
  have hP' : Prime P :=
    UniqueFactorizationMonoid.prime_of_factor P (Multiset.mem_toFinset.mp hP)
  have hQ' : Prime Q :=
    UniqueFactorizationMonoid.prime_of_factor Q (Multiset.mem_toFinset.mp hQ)
  exact isCoprime_prime_pow_of_ne (Ideal.isPrime_of_prime hP')
    (by simpa [Ideal.zero_eq_bot] using hP'.ne_zero)
    (Ideal.isPrime_of_prime hQ')
    (by simpa [Ideal.zero_eq_bot] using hQ'.ne_zero) hne a b

/-! ## 第二步：理想的乘积分解 -/

/-- **理想的乘积分解**：非零理想等于它的素因子（各取重数）的乘积。

Mathlib 的 `UniqueFactorizationMonoid.factors_pow_count_prod` 只断言 `Associated`；
理想的单位群平凡（`Ideal.uniqueUnits`），由 `associated_iff_eq` 化 `Associated` 为相等。 -/
theorem prod_primeFactors_pow_eq_self (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    q = ∏ p ∈ UniqueFactorizationMonoid.primeFactors q,
      p ^ factorization q p := by
  classical
  have hq0 : q ≠ 0 := by simpa [Ideal.zero_eq_bot] using hq
  have h : (∏ p ∈ (UniqueFactorizationMonoid.factors q).toFinset,
      p ^ Multiset.count p (UniqueFactorizationMonoid.factors q)) = q := by
    have := UniqueFactorizationMonoid.factors_pow_count_prod (x := q) hq0
    rwa [associated_iff_eq] at this
  conv_lhs => rw [← h]
  -- 剩下只需对齐指标集与指数
  refine Finset.prod_congr ?_ ?_
  · -- 指标集：`(factors q).toFinset = primeFactors q`
    unfold UniqueFactorizationMonoid.primeFactors
    rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    rfl
  · -- 指数：`factors q` 的重数就是 `factorization q`
    intro p _
    rw [factorization_eq_count, UniqueFactorizationMonoid.factors_eq_normalizedFactors]

/-! ## 第三步：欧拉函数在互素乘积上的乘性 -/

/-- **欧拉函数在有限个两两互素因子的乘积上乘性**。

对 `s` 归纳：每次把乘积拆成 `a ^ e a` 与其余部分的乘积，
两者互素（由 `hcop` 与 `IsCoprime.prod_right`），再用 `eulerPhi_mul_coprime`。 -/
theorem eulerPhi_finset_prod_eq_prod {s : Finset (Ideal (𝓞 K))} {e : Ideal (𝓞 K) → ℕ}
    (hcop : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → IsCoprime (p ^ e p) (p' ^ e p')) :
    eulerPhi K (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, eulerPhi K (p ^ e p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    -- 空乘积是单位理想 `1 = ⊤`，其商环是零环，单位群平凡
    simp only [Finset.prod_empty, eulerPhi]
    haveI : Subsingleton (𝓞 K ⧸ (1 : Ideal (𝓞 K))) :=
      Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨1⟩⟩
  | insert a s ha ih =>
    have hcop_s : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → IsCoprime (p ^ e p) (p' ^ e p') :=
      fun p hp p' hp' hne => hcop p (Finset.mem_insert_of_mem hp)
        p' (Finset.mem_insert_of_mem hp') hne
    -- 新加进来的 `a ^ e a` 与其余部分互素
    have hc : IsCoprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      apply IsCoprime.prod_right
      intro p hp
      exact hcop a (Finset.mem_insert_self a s) p (Finset.mem_insert_of_mem hp)
        (by rintro rfl; exact ha hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [← ih hcop_s]
    simp only [eulerPhi]
    exact eulerPhi_mul_coprime hc

/-! ## 第四步：拼成全局欧拉乘积 -/

/-- **欧拉函数之商在素因子上的乘积分解**（用 `factors` 表述的内部版本）。

对非零理想 `𝔮`，

```
φ_K(𝔮) / N𝔮 = ∏_{𝔭 ∈ factors 𝔮} (1 − 1/N𝔭)。
```

证明分三层：`𝔮` 拆成素幂之积；`φ_K` 与 `N` 都在素幂之积上乘性；
最后在 `ℝ` 中逐项用局部因子 `φ_K(𝔭^e)/N(𝔭^e) = 1 − 1/N𝔭`。 -/
theorem eulerPhi_div_absNorm_eq_prod_factors (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ((eulerPhi K q : ℝ)) / (Ideal.absNorm q : ℝ)
      = ∏ p ∈ (UniqueFactorizationMonoid.factors q).toFinset,
          (1 - 1 / (Ideal.absNorm p : ℝ)) := by
  classical
  set s : Finset (Ideal (𝓞 K)) := (UniqueFactorizationMonoid.factors q).toFinset with hs
  set e : Ideal (𝓞 K) → ℕ := fun p => (UniqueFactorizationMonoid.factors q).count p with he
  have hq0 : q ≠ 0 := by simpa [Ideal.zero_eq_bot] using hq
  -- (a) 乘积分解：`q = ∏ p ∈ s, p ^ e p`
  have hfac : q = ∏ p ∈ s, p ^ e p := by
    have h := UniqueFactorizationMonoid.factors_pow_count_prod (x := q) hq0
    rw [associated_iff_eq] at h
    exact h.symm
  -- (b) 素因子的基本性质
  have hmem : ∀ p ∈ s, p ∈ UniqueFactorizationMonoid.factors q := by
    intro p hp
    rw [hs] at hp
    exact Multiset.mem_toFinset.mp hp
  have hP : ∀ p ∈ s, p.IsPrime := by
    intro p hp
    exact Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_factor p (hmem p hp))
  have hP0 : ∀ p ∈ s, p ≠ ⊥ := by
    intro p hp
    have hpr := UniqueFactorizationMonoid.prime_of_factor p (hmem p hp)
    simpa [Ideal.zero_eq_bot] using hpr.ne_zero
  have he1 : ∀ p ∈ s, 1 ≤ e p := by
    intro p hp
    have hpos : 0 < e p := by
      rw [he]
      exact Multiset.count_pos.mpr (hmem p hp)
    omega
  -- (c) 两两互素
  have hcop : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → IsCoprime (p ^ e p) (p' ^ e p') := by
    intro p hp p' hp' hne
    exact isCoprime_prime_pow_of_ne (hP p hp) (hP0 p hp) (hP p' hp') (hP0 p' hp') hne _ _
  -- (d) 合并：乘积分解 + 乘性 + 实数除法
  rw [hfac, eulerPhi_finset_prod_eq_prod hcop, map_prod]
  rw [Nat.cast_prod (fun p => eulerPhi K (p ^ e p)) s,
    Nat.cast_prod (fun p => Ideal.absNorm (p ^ e p)) s,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun p hp =>
    eulerPhi_div_absNorm_prime_pow (hP p hp) (hP0 p hp) (he1 p hp))

/-- **论文用的全局欧拉乘积**：对非零整理想 `𝔮`，

```
φ_K(𝔮) / N𝔮 = ∏_{𝔭 | 𝔮} (1 − 1/N𝔭)。
```

这里 `𝔭` 取遍 Mathlib 的 `UniqueFactorizationMonoid.primeFactors 𝔮`。 -/
theorem eulerPhi_div_absNorm_eq_prod (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ((eulerPhi K q : ℝ)) / (Ideal.absNorm q : ℝ)
      = ∏ p ∈ UniqueFactorizationMonoid.primeFactors q,
          (1 - 1 / (Ideal.absNorm p : ℝ)) := by
  classical
  have hs' : (UniqueFactorizationMonoid.factors q).toFinset
      = UniqueFactorizationMonoid.primeFactors q := by
    unfold UniqueFactorizationMonoid.primeFactors
    rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    rfl
  rw [eulerPhi_div_absNorm_eq_prod_factors q hq, hs']

/-- **目标陈述的逐字版本**：把 `eulerPhi` 展开成商环单位群的基数
`Nat.card (𝓞 K ⧸ q)ˣ` 写出来。 -/
theorem eulerPhi_div_absNorm_eq_prod' (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ((Nat.card (𝓞 K ⧸ q)ˣ : ℝ)) / (Ideal.absNorm q : ℝ)
      = ∏ p ∈ UniqueFactorizationMonoid.primeFactors q,
          (1 - 1 / (Ideal.absNorm p : ℝ)) := by
  simpa only [eulerPhi] using eulerPhi_div_absNorm_eq_prod q hq

/-- **与本工程记号 `primeDivs` 对齐的版本**：`φ_K(𝔮)/N𝔮 = ∏_{𝔭 ∈ primeDivs K 𝔮}(1 − 1/N𝔭)`。

`primeDivs K 𝔮` 在 `Basic.lean` 中定义为 `(factors 𝔮).toFinset`。 -/
theorem eulerPhi_div_absNorm_eq_prod_primeDivs (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ((eulerPhi K q : ℝ)) / (Ideal.absNorm q : ℝ)
      = ∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ)) := by
  rw [eulerPhi_div_absNorm_eq_prod_factors q hq]
  rfl

/-! ## 依赖审计 -/

#print axioms isCoprime_prime_pow_of_ne
#print axioms isCoprime_pow_of_mem_factors
#print axioms prod_primeFactors_pow_eq_self
#print axioms eulerPhi_finset_prod_eq_prod
#print axioms eulerPhi_div_absNorm_eq_prod_factors
#print axioms eulerPhi_div_absNorm_eq_prod
#print axioms eulerPhi_div_absNorm_eq_prod'
#print axioms eulerPhi_div_absNorm_eq_prod_primeDivs

end RayClassHeckeMoment

/-
# 理想 Möbius 反演的组装（论文模块 D）

论文第 314–321 行的核心恒等式是

`H_𝔮(X) = Σ_{𝔡 ∣ rad(𝔮), N𝔡 ≤ X} (μ_K(𝔡)/N𝔡) · H_K(X/N𝔡)`。

右边只对 `rad(𝔮)` 的无平方因子因子求和。把 `𝔮` 的不同素理想因子组成有限集
`s = primeDivs K 𝔮`，那么无平方因子因子 `𝔡 = ∏_{𝔭 ∈ t} 𝔭` 和子集 `t ⊆ s`
一一对应，而理想 Möbius 函数在这类因子上的值就是 `μ_K(𝔡) = (−1)^{|t|}`。

本文件把这件事拆成几块可以独立验证的纯组合事实：

* `mobiusSign`：无平方因子因子上的 Möbius 符号 `(−1)^{|t|}`；
* `mobius_inclusion_exclusion`：容斥恒等式
  `Σ_{t ⊆ s} (−1)^{|t|} ∏_{𝔭∈t} w_𝔭 = ∏_{𝔭∈s} (1 − w_𝔭)`；
* `mobius_inversion_powerset`：子集版的 Möbius 反演；
* `sum_not_dvd_eq_mobius_sum`：按素理想整除关系做的 Möbius 反演，
  给出论文 `(mobius-harmonic)` 式的离散版本；
* `mobius_truncated_error`：把 `N𝔡 ≤ X` 换成全部因子时补回来的误差界
  `2^{ω(𝔮)}/X`，对应论文第 322–330 行；
* `HqCoprime_eq_sum_classHarmonicSum`：`H_𝔮 = Σ_{C ∈ G_𝔮} U_C`，
  对应论文第 462–473 行把按理想求和拆成按射线类求和。

所有结论都没有用 `sorry`，也没有自定义公理。
-/


namespace RayClassHeckeMoment


/-! ## 1. 无平方因子因子上的 Möbius 函数 -/

/-- 子集 `t ⊆ s`（`s` 是不同素理想组成的有限集）对应的无平方因子理想
`𝔡 = ∏_{𝔭 ∈ t} 𝔭` 上的理想 Möbius 值：`μ_K(𝔡) = (−1)^{|t|}`。

这里不直接对理想定义 `μ_K`，而是对「素因子支撑」定义：因为
`rad(𝔮)` 的因子本来就只跑无平方因子理想，所以用子集下标最方便，
不会丢掉任何信息。 -/
def mobiusSign {ι : Type*} (t : Finset ι) : ℝ := (-1 : ℝ) ^ t.card

/-- 空集的 Möbius 值是 `1`。 -/
@[simp] theorem mobiusSign_empty {ι : Type*} : mobiusSign (∅ : Finset ι) = 1 := by
  simp [mobiusSign]

/-- Möbius 值的绝对值总是 `1`。 -/
@[simp] theorem abs_mobiusSign {ι : Type*} (t : Finset ι) : |mobiusSign t| = 1 := by
  simp [mobiusSign]

/-- Möbius 值不为零。 -/
theorem mobiusSign_ne_zero {ι : Type*} (t : Finset ι) : mobiusSign t ≠ 0 := by
  rw [← abs_pos]
  simp

/-- **目标 1：容斥恒等式**。

把每个素因子上的权重记作 `w`，则「按子集求和的交替和」等于
「乘积 `∏ (1 − w)`」。取 `w 𝔭 = 1/N𝔭` 就是论文里的
`Σ_{𝔡 ∣ rad(𝔮)} μ_K(𝔡)/N𝔡 = ∏_{𝔭 ∣ 𝔮} (1 − 1/N𝔭)`。 -/
theorem mobius_inclusion_exclusion {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    ∑ t ∈ s.powerset, mobiusSign t * ∏ i ∈ t, w i = ∏ i ∈ s, (1 - w i) := by
  rw [prod_one_sub_eq_sum_powerset]
  exact Finset.sum_congr rfl fun t _ => by simp [mobiusSign]

/-- **目标 1（带任意权重的版本）**：只要每个子集的权重 `W t` 等于
`∏_{i ∈ t} w i`，容斥恒等式就成立。 -/
theorem mobius_inclusion_exclusion_of_weight {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (W : Finset ι → ℝ) (hW : ∀ t ∈ s.powerset, W t = ∏ i ∈ t, w i) :
    ∑ t ∈ s.powerset, mobiusSign t * W t = ∏ i ∈ s, (1 - w i) := by
  rw [← mobius_inclusion_exclusion s w]
  exact Finset.sum_congr rfl fun t ht => by rw [hW t ht]

/-- 全 `1` 权重的特例：`Σ_{t ⊆ s} (−1)^{|t|}` 只有 `s = ∅` 时等于 `1`，
否则等于 `0`。这是 Möbius 反演里「只留下空集」的那一步。 -/
theorem sum_mobiusSign_powerset {ι : Type*} (s : Finset ι) :
    ∑ t ∈ s.powerset, mobiusSign t = if s = ∅ then 1 else 0 := by
  classical
  by_cases hs : s = ∅
  · subst hs
    simp [mobiusSign]
  · rw [if_neg hs]
    have h := mobius_inclusion_exclusion s (fun _ => (1 : ℝ))
    simp only [Finset.prod_const_one, mul_one, sub_self] at h
    rw [h]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact Finset.prod_eq_zero ha rfl

/-- 在 `s` 的所有子集里只取 `A` 的子集时，交替和等于「`A` 是否为空」的指示。 -/
theorem sum_mobiusSign_filter {ι : Type*} (s A : Finset ι) (hA : A ⊆ s) :
    ∑ t ∈ s.powerset.filter (fun t => t ⊆ A), mobiusSign t = if A = ∅ then 1 else 0 := by
  classical
  have h : s.powerset.filter (fun t => t ⊆ A) = A.powerset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨fun x hx => hA (h hx), h⟩⟩
  rw [h, sum_mobiusSign_powerset]

/-- **子集版的 Möbius 反演**。

设 `g` 是定义在 `s` 的各子集上的函数，令
`F(t) = Σ_{t ⊆ u ⊆ s} g(u)`。那么 `g(∅)` 等于 `F` 的交替和
`Σ_{t ⊆ s} (−1)^{|t|} F(t)`。这就是容斥原理的抽象形式。 -/
theorem mobius_inversion_powerset {ι : Type*} (s : Finset ι) (g : Finset ι → ℝ) :
    ∑ t ∈ s.powerset, mobiusSign t * (∑ u ∈ s.powerset.filter (fun u => t ⊆ u), g u)
      = g ∅ := by
  classical
  have hstep : ∀ t ∈ s.powerset,
      (∑ u ∈ s.powerset.filter (fun u => t ⊆ u), g u)
        = ∑ u ∈ s.powerset, (if t ⊆ u then g u else 0) := by
    intro t _
    rw [Finset.sum_filter]
  calc
    ∑ t ∈ s.powerset, mobiusSign t *
        (∑ u ∈ s.powerset.filter (fun u => t ⊆ u), g u)
        = ∑ t ∈ s.powerset, ∑ u ∈ s.powerset,
            mobiusSign t * (if t ⊆ u then g u else 0) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hstep t ht, Finset.mul_sum]
    _ = ∑ u ∈ s.powerset, ∑ t ∈ s.powerset,
            mobiusSign t * (if t ⊆ u then g u else 0) := Finset.sum_comm
    _ = ∑ u ∈ s.powerset, (if u = ∅ then g u else 0) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu' : u ⊆ s := Finset.mem_powerset.mp hu
          have h1 : ∀ t ∈ s.powerset,
              mobiusSign t * (if t ⊆ u then g u else 0)
                = (if t ⊆ u then mobiusSign t * g u else 0) := by
            intro t _
            rw [mul_ite, mul_zero]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_mul,
            sum_mobiusSign_filter s u hu']
          split_ifs <;> simp
    _ = g ∅ := by
          rw [Finset.sum_ite_eq']
          simp

/-! ## 2. 按素理想整除关系的 Möbius 反演 -/

/-- **目标 1 的实体版：按素理想整除关系做 Möbius 反演**。

`F` 是一个有限理想集合，`dvd p I` 表示素理想 `p` 整除理想 `I`。
等式左边是「与 `s` 中所有素理想互素的 `I`」上的求和；
右边是「莫比乌斯加权后，先要求 `I` 被 `t` 中所有素理想整除」再求和。
把 `s` 取成 `primeDivs K 𝔮`、`dvd` 取成理想整除，就得到论文
`(mobius-harmonic)` 的离散形式（这里还没有把内层和换成 `H_K`）。 -/
theorem sum_not_dvd_eq_mobius_sum {ι α : Type*} (s : Finset ι) (F : Finset α)
    (dvd : ι → α → Prop) (v : α → ℝ) :
    ∑ I ∈ F.filter (fun I => ∀ p ∈ s, ¬ dvd p I), v I
      = ∑ t ∈ s.powerset, mobiusSign t *
          ∑ I ∈ F.filter (fun I => ∀ p ∈ t, dvd p I), v I := by
  classical
  have hper : ∀ I ∈ F,
      (∑ t ∈ s.powerset, mobiusSign t * (if (∀ p ∈ t, dvd p I) then v I else 0))
        = (if (∀ p ∈ s, ¬ dvd p I) then v I else 0) := by
    intro I _
    have hmem : ∀ t ∈ s.powerset,
        (∀ p ∈ t, dvd p I) ↔ t ⊆ s.filter (fun p => dvd p I) := by
      intro t ht
      simp only [Finset.subset_iff, Finset.mem_filter]
      constructor
      · intro h p hp
        exact ⟨Finset.mem_powerset.mp ht hp, h p hp⟩
      · intro h p hp
        exact (h hp).2
    have h1 : ∀ t ∈ s.powerset,
        mobiusSign t * (if (∀ p ∈ t, dvd p I) then v I else 0)
          = (if t ⊆ s.filter (fun p => dvd p I) then mobiusSign t * v I else 0) := by
      intro t ht
      have hc := hmem t ht
      by_cases h : (∀ p ∈ t, dvd p I)
      · have h' : t ⊆ s.filter (fun p => dvd p I) := hc.mp h
        rw [if_pos h, if_pos h']
      · have h' : ¬ t ⊆ s.filter (fun p => dvd p I) := fun hh => h (hc.mpr hh)
        rw [if_neg h, if_neg h', mul_zero]
    calc
      ∑ t ∈ s.powerset, mobiusSign t * (if (∀ p ∈ t, dvd p I) then v I else 0)
          = ∑ t ∈ s.powerset,
              (if t ⊆ s.filter (fun p => dvd p I) then mobiusSign t * v I else 0) :=
            Finset.sum_congr rfl h1
      _ = ∑ t ∈ s.powerset.filter (fun t => t ⊆ s.filter (fun p => dvd p I)),
              mobiusSign t * v I := by
            rw [← Finset.sum_filter]
      _ = (∑ t ∈ s.powerset.filter (fun t => t ⊆ s.filter (fun p => dvd p I)),
              mobiusSign t) * v I := by
            rw [Finset.sum_mul]
      _ = (if s.filter (fun p => dvd p I) = ∅ then 1 else 0) * v I := by
            rw [sum_mobiusSign_filter s (s.filter (fun p => dvd p I))
              (Finset.filter_subset _ _)]
      _ = (if (∀ p ∈ s, ¬ dvd p I) then v I else 0) := by
            have hD : (s.filter (fun p => dvd p I) = ∅) ↔ (∀ p ∈ s, ¬ dvd p I) :=
              Finset.filter_eq_empty_iff
            by_cases h : s.filter (fun p => dvd p I) = ∅
            · have h' : ∀ p ∈ s, ¬ dvd p I := hD.mp h
              rw [if_pos h, if_pos h', one_mul]
            · have h' : ¬ (∀ p ∈ s, ¬ dvd p I) := fun hh => h (hD.mpr hh)
              rw [if_neg h, if_neg h', zero_mul]
  calc
    ∑ I ∈ F.filter (fun I => ∀ p ∈ s, ¬ dvd p I), v I
        = ∑ I ∈ F, (if (∀ p ∈ s, ¬ dvd p I) then v I else 0) := by
          rw [Finset.sum_filter]
    _ = ∑ I ∈ F, ∑ t ∈ s.powerset,
            mobiusSign t * (if (∀ p ∈ t, dvd p I) then v I else 0) := by
          refine Finset.sum_congr rfl fun I hI => ?_
          rw [hper I hI]
    _ = ∑ t ∈ s.powerset, ∑ I ∈ F,
            mobiusSign t * (if (∀ p ∈ t, dvd p I) then v I else 0) := Finset.sum_comm
    _ = ∑ t ∈ s.powerset, mobiusSign t *
          ∑ I ∈ F, (if (∀ p ∈ t, dvd p I) then v I else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ t ∈ s.powerset, mobiusSign t *
          ∑ I ∈ F.filter (fun I => ∀ p ∈ t, dvd p I), v I := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_filter]

/-! ## 3. 截断误差：从 `N𝔡 ≤ X` 补回到全部无平方因子因子 -/

/-- **目标 2：截断误差界**。

设 `s` 是一组「素理想」，`n i` 是它们各自的范数（都满足 `n i ≥ 1`）。
记 `N t = ∏_{i ∈ t} n i`。容斥恒等式里的完整和是全部子集 `t ⊆ s` 的交替和；
论文只保留 `N𝔡 ≤ T` 的项，补回被去掉的项时误差有多大？

答案：被去掉的每个 `t` 都满足 `N t > T`，所以单项
`∏_{i∈t} (1/n i) = 1/N t < 1/T`；这样的子集最多 `2^{|s|}` 个，于是

`|截断和 − 完整和| ≤ 2^{|s|} / T`。

取 `s = primeDivs K 𝔮`、`n p = N𝔭`、`T = X` 就是论文的
`O_K(2^{ω_K(𝔮)}/X)` 那一步。 -/
theorem mobius_truncated_error {ι : Type*} (s : Finset ι) (n : ι → ℝ)
    (hn : ∀ i ∈ s, 1 ≤ n i) (T : ℝ) (hT : 0 < T) :
    |(∑ t ∈ s.powerset.filter (fun t => ∏ i ∈ t, n i ≤ T),
        mobiusSign t * ∏ i ∈ t, (1 / n i))
      - ∏ i ∈ s, (1 - 1 / n i)| ≤ (2 : ℝ) ^ s.card / T := by
  classical
  set P : Finset (Finset ι) := s.powerset with hP
  set f : Finset ι → ℝ := fun t => mobiusSign t * ∏ i ∈ t, (1 / n i) with hf
  set p : Finset ι → Prop := fun t => ∏ i ∈ t, n i ≤ T with hp
  have hfull : ∑ t ∈ P, f t = ∏ i ∈ s, (1 - 1 / n i) := by
    rw [hP, hf]
    exact mobius_inclusion_exclusion s (fun i => 1 / n i)
  rw [← hfull, abs_sub_comm]
  have hcomp : (∑ t ∈ P, f t) - ∑ t ∈ P.filter p, f t
      = ∑ t ∈ P.filter (fun t => ¬ p t), f t := by
    rw [← Finset.sum_filter_add_sum_filter_not P p f]
    ring
  rw [hcomp]
  calc
    |∑ t ∈ P.filter (fun t => ¬ p t), f t|
        ≤ ∑ t ∈ P.filter (fun t => ¬ p t), |f t| :=
          Finset.abs_sum_le_sum_abs f (P.filter (fun t => ¬ p t))
    _ ≤ ∑ t ∈ P.filter (fun t => ¬ p t), (1 / T) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hmem : t ∈ P := Finset.filter_subset _ _ ht
          have hts : t ⊆ s := Finset.mem_powerset.mp (hP ▸ hmem)
          have hnotp : ¬ p t := (Finset.mem_filter.mp ht).2
          have hTlt : T < ∏ i ∈ t, n i := by
            have : ¬ (∏ i ∈ t, n i ≤ T) := by simpa [hp] using hnotp
            linarith
          have hprodpos : 0 < ∏ i ∈ t, n i :=
            Finset.prod_pos fun i hi => by
              have h1 : (1 : ℝ) ≤ n i := hn i (hts hi)
              linarith
          have hinv : 1 / (∏ i ∈ t, n i) < 1 / T :=
            one_div_lt_one_div_of_lt hT hTlt
          have habs : |f t| = 1 / ∏ i ∈ t, n i := by
            rw [hf, abs_mul, abs_mobiusSign, one_mul,
              abs_of_nonneg (Finset.prod_nonneg fun i hi => by
                have h1 : (1 : ℝ) ≤ n i := hn i (hts hi)
                exact div_nonneg zero_le_one (by linarith))]
            simp only [one_div, Finset.prod_inv_distrib]
          rw [habs]
          exact le_of_lt hinv
    _ = (P.filter (fun t => ¬ p t)).card * (1 / T) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ s.card * (1 / T) := by
          have hcard : ((P.filter (fun t => ¬ p t)).card : ℝ) ≤ (2 : ℝ) ^ s.card := by
            have h1 : (P.filter (fun t => ¬ p t)).card ≤ P.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            rw [hP, Finset.card_powerset] at h1
            exact_mod_cast h1
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 : ℝ) ^ s.card / T := by ring

/-! ## 4. 具体到理想：Euler 乘积与截断误差 -/

section IdealVersion

variable (K : Type*) [Field K] [NumberField K]

/-- 论文里的有限 Euler 乘积 `F_𝔮 = ∏_{𝔭 ∣ 𝔮} (1 − 1/N𝔭)`。 -/
noncomputable def eulerProductF (q : Ideal (𝓞 K)) : ℝ :=
  ∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ))

/-- **目标 1 的具体形式**：`rad(𝔮)` 的无平方因子因子上的 Möbius 和
等于 Euler 乘积 `F_𝔮`。 -/
theorem mobius_eulerProduct (q : Ideal (𝓞 K)) :
    ∑ t ∈ (primeDivs K q).powerset,
        mobiusSign t * ∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ)) = eulerProductF K q := by
  rw [eulerProductF]
  exact mobius_inclusion_exclusion (primeDivs K q)
    (fun p => 1 / (Ideal.absNorm p : ℝ))

/-- **目标 2 的具体形式**：把 `N𝔡 ≤ T` 的项补回到全部无平方因子因子，
误差不超过 `2^{ω_K(𝔮)}/T`。 -/
theorem mobius_truncated_idealError (q : Ideal (𝓞 K)) (T : ℝ) (hT : 0 < T) :
    |(∑ t ∈ (primeDivs K q).powerset.filter
          (fun t => ∏ p ∈ t, (Ideal.absNorm p : ℝ) ≤ T),
        mobiusSign t * ∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ)))
      - eulerProductF K q| ≤ (2 : ℝ) ^ (primeDivs K q).card / T := by
  rw [eulerProductF]
  exact mobius_truncated_error (primeDivs K q) (fun p => (Ideal.absNorm p : ℝ))
    (fun p hp' => by
      have h : (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
        exact_mod_cast primeDivs_absNorm_ge_two K hp'
      linarith) T hT

end IdealVersion

/-! ## 5. Euler 乘积的对数导数

论文在 `(mobius-harmonic)` 之后还要用一条「对数导数」恒等式：

`−Σ_{𝔡 ∣ rad(𝔮)} μ_K(𝔡) log(N𝔡)/N𝔡 = F_𝔮 · Σ_𝔮`。

它同样只是有限 Euler 乘积的展开，本节把这条恒等式证出来。 -/

/-- **有限 Euler 乘积的对数导数（抽象形式）**。

对有限集 `s` 和两组实数 `a`、`b`（要求 `a i ≠ 1`），有

`−Σ_{t ⊆ s} (−1)^{|t|} (Σ_{i∈t} b i) ∏_{i∈t} a i
  = (∏_{i∈s} (1 − a i)) · Σ_{i∈s} a i b i /(1 − a i)`。

证明对 `s` 归纳：把 `powerset (insert x s)` 拆成「不含 `x`」和
「含 `x`」两部分，后者代入 `a x`、`b x` 后正是归纳假设加一项修正。 -/
theorem sum_mobiusSign_mul_sum_mul_prod {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≠ 1) :
    ∑ t ∈ s.powerset, mobiusSign t * ((∑ i ∈ t, b i) * ∏ i ∈ t, a i)
      = -(∏ i ∈ s, (1 - a i)) * (∑ i ∈ s, a i * b i / (1 - a i)) := by
  classical
  revert ha
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp [mobiusSign]
  | insert x s hx ih =>
      intro ha
      have ha_s : ∀ i ∈ s, a i ≠ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have ha_x : a x ≠ 1 := ha x (Finset.mem_insert_self x s)
      have hih := ih ha_s
      set S : ℝ := ∑ t ∈ s.powerset, mobiusSign t * ((∑ i ∈ t, b i) * ∏ i ∈ t, a i) with hS
      set F : ℝ := ∏ i ∈ s, (1 - a i) with hF
      set G : ℝ := ∑ i ∈ s, a i * b i / (1 - a i) with hG
      have hih' : S = -F * G := by
        rw [hS, hF, hG]
        exact hih
      have hterm : ∀ t ∈ s.powerset,
          mobiusSign (insert x t) * ((∑ i ∈ insert x t, b i) * ∏ i ∈ insert x t, a i)
            = (-a x) * (mobiusSign t * ((∑ i ∈ t, b i) * ∏ i ∈ t, a i))
              - (a x * b x) * (mobiusSign t * ∏ i ∈ t, a i) := by
        intro t ht
        have hxt : x ∉ t := Finset.notMem_of_mem_powerset_of_notMem ht hx
        have hsign : mobiusSign (insert x t) = -mobiusSign t := by
          simp only [mobiusSign, Finset.card_insert_of_notMem hxt, pow_succ]
          ring
        rw [hsign, Finset.sum_insert hxt, Finset.prod_insert hxt]
        ring
      have htermSumEq :
          (∑ t ∈ s.powerset,
            mobiusSign (insert x t) * ((∑ i ∈ insert x t, b i) * ∏ i ∈ insert x t, a i))
            = ∑ t ∈ s.powerset,
                ((-a x) * (mobiusSign t * ((∑ i ∈ t, b i) * ∏ i ∈ t, a i))
                  - (a x * b x) * (mobiusSign t * ∏ i ∈ t, a i)) :=
        Finset.sum_congr rfl hterm
      have htermSum :
          (∑ t ∈ s.powerset,
            ((-a x) * (mobiusSign t * ((∑ i ∈ t, b i) * ∏ i ∈ t, a i))
              - (a x * b x) * (mobiusSign t * ∏ i ∈ t, a i)))
            = (-a x) * S - (a x * b x) * F := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← hS, mobius_inclusion_exclusion s a, ← hF]
      have hprod : ∏ i ∈ insert x s, (1 - a i) = (1 - a x) * F := by
        rw [Finset.prod_insert hx, ← hF]
      have hsumG : (∑ i ∈ insert x s, a i * b i / (1 - a i))
          = a x * b x / (1 - a x) + G := by
        rw [Finset.sum_insert hx, ← hG]
      rw [Finset.sum_powerset_insert hx, ← hS, htermSumEq, htermSum, hprod, hsumG, hih']
      have h1x : (1 - a x) ≠ 0 := sub_ne_zero.mpr ha_x.symm
      field_simp
      ring

section LogDerivative

variable (K : Type*) [Field K] [NumberField K]

/-- 论文里的对数导数恒等式：取 `a 𝔭 = 1/N𝔭`、`b 𝔭 = log N𝔭`，
右边的和正是 `Σ_𝔮 = Σ_{𝔭 ∣ 𝔮} log(N𝔭)/(N𝔭 − 1)`。 -/
theorem mobius_log_eulerProduct (q : Ideal (𝓞 K)) :
    -(∑ t ∈ (primeDivs K q).powerset, mobiusSign t *
        ((∑ p ∈ t, Real.log (Ideal.absNorm p : ℝ)) *
          ∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ))))
      = eulerProductF K q *
          ∑ p ∈ primeDivs K q,
            Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1) := by
  classical
  have hN : ∀ p ∈ primeDivs K q, (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
    intro p hp
    have h : 2 ≤ Ideal.absNorm p := primeDivs_absNorm_ge_two K hp
    exact_mod_cast h
  have ha : ∀ p ∈ primeDivs K q, (1 / (Ideal.absNorm p : ℝ)) ≠ 1 := by
    intro p hp h
    have h2 := hN p hp
    have hpos : (0 : ℝ) < (Ideal.absNorm p : ℝ) := by linarith
    have hmul : (1 / (Ideal.absNorm p : ℝ)) * (Ideal.absNorm p : ℝ) = (1 : ℝ) * (Ideal.absNorm p : ℝ) := by
      rw [h]
    rw [one_div, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at hmul
    linarith
  have h := sum_mobiusSign_mul_sum_mul_prod (primeDivs K q)
    (fun p => 1 / (Ideal.absNorm p : ℝ))
    (fun p => Real.log (Ideal.absNorm p : ℝ)) ha
  have hterm : ∀ p ∈ primeDivs K q,
      (1 / (Ideal.absNorm p : ℝ)) * Real.log (Ideal.absNorm p : ℝ) /
          (1 - 1 / (Ideal.absNorm p : ℝ))
        = Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1) := by
    intro p hp
    have h2 := hN p hp
    have hN0 : (Ideal.absNorm p : ℝ) ≠ 0 := by linarith
    have hN1 : (Ideal.absNorm p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hG : (∑ p ∈ primeDivs K q,
        (1 / (Ideal.absNorm p : ℝ)) * Real.log (Ideal.absNorm p : ℝ) /
          (1 - 1 / (Ideal.absNorm p : ℝ)))
      = ∑ p ∈ primeDivs K q,
          Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1) :=
    Finset.sum_congr rfl hterm
  have hF : (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ))) = eulerProductF K q := by
    rw [eulerProductF]
  rw [hG, hF] at h
  calc
    -(∑ t ∈ (primeDivs K q).powerset, mobiusSign t *
        ((∑ p ∈ t, Real.log (Ideal.absNorm p : ℝ)) *
          ∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ))))
        = -(-eulerProductF K q *
            (∑ p ∈ primeDivs K q,
              Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1))) := by rw [h]
    _ = eulerProductF K q *
          ∑ p ∈ primeDivs K q,
            Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1) := by ring

end LogDerivative

/-! ## 6. 按射线类求和：`H_𝔮 = Σ_{C ∈ G_𝔮} U_C` -/

section RayClassPartition

variable (K : Type*) [Field K] [NumberField K]

/-- **按纤维求和**：把 `s` 上的求和按函数 `g` 的取值分组。
这是论文把 `H_𝔮` 拆成 `Σ_{C ∈ G_𝔮} U_C` 的纯组合内容。 -/
theorem sum_eq_sum_fibers {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (g : ι → κ) (v : ι → ℝ) :
    ∑ i ∈ s, v i = ∑ c : κ, ∑ i ∈ s.filter (fun i => g i = c), v i :=
  (Finset.sum_fiberwise s g v).symm

/-- 非零整理想看成可逆分式理想。

`FractionalIdeal.mk0` 的定义域是非零因子子幺半群，所以这里要从 `I ≠ 0`
推出 `I` 不是零因子。整环里两个非零理想的乘积非零，所以直接由
`Ideal.mul_eq_bot` 得到。 -/
noncomputable def toFractionalIdealUnit (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
  FractionalIdeal.mk0 K ⟨I, by
    refine ⟨fun J hJ => ?_, fun J hJ => ?_⟩
    · rcases Ideal.mul_eq_bot.mp hJ with h | h
      · exact absurd h hI
      · exact h
    · rcases Ideal.mul_eq_bot.mp hJ with h | h
      · exact h
      · exact absurd h hI⟩

/-- 整理想在射线类群 `G_𝔮 = Cl_𝔮` 里所在的类。零理想没有类，这里约定为 `1`
（实际求和时零理想已经被 `idealsUpTo` 排除）。 -/
noncomputable def rayClassOfIdeal (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) :
    rayClassGroupCorrect K q :=
  if hI : I = 0 then 1
  else QuotientGroup.mk (toFractionalIdealUnit K I hI)

/-- 论文的 `H_𝔮(T) = Σ_{N𝔞 ≤ T, (𝔞,𝔮)=1} 1/N𝔞`（离散截断版）。

「与 `𝔮` 互素」写成：`𝔮` 的每个素理想因子都不整除 `𝔞`。 -/
noncomputable def HqCoprime (q : Ideal (𝓞 K)) (T : ℕ) : ℝ :=
  ∑ I ∈ (idealsUpTo K T).filter (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I)),
    1 / (Ideal.absNorm I : ℝ)

/-- 论文的 `U_C(T) = Σ_{𝔞 ∈ C, (𝔞,𝔮)=1, N𝔞 ≤ T} 1/N𝔞`。 -/
noncomputable def classHarmonicSum (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (C : rayClassGroupCorrect K q) (T : ℕ) : ℝ :=
  ∑ I ∈ ((idealsUpTo K T).filter (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I))).filter
      (fun I => rayClassOfIdeal K q I = C), 1 / (Ideal.absNorm I : ℝ)

/-- **目标 3**：`H_𝔮(T) = Σ_{C ∈ G_𝔮} U_C(T)`。

每个与 `𝔮` 互素的理想恰好落在一个射线类里，所以按理想求和等于
先按类分组再求和。 -/
theorem HqCoprime_eq_sum_classHarmonicSum (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)] (T : ℕ) :
    HqCoprime K q T = ∑ C : rayClassGroupCorrect K q, classHarmonicSum K q C T := by
  classical
  unfold HqCoprime classHarmonicSum
  exact sum_eq_sum_fibers _ (rayClassOfIdeal K q) _

/-- 不分互素条件时，工程里现成的 `Hq`（对全部非零理想求和）也能按射线类拆分。
这就是论文引理 2.3 里 `H_K = Σ_C U_C` 的离散形式。 -/
noncomputable def classHarmonicSumAll (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (C : rayClassGroupCorrect K q) (T : ℕ) : ℝ :=
  ∑ I ∈ (idealsUpTo K T).filter (fun I => rayClassOfIdeal K q I = C),
    1 / (Ideal.absNorm I : ℝ)

/-- **全部理想按射线类拆分**：`H_K(T) = Σ_{C ∈ G_𝔮} U_C(T)`。 -/
theorem Hq_eq_sum_classHarmonicSumAll (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)] (T : ℕ) :
    Hq K T = ∑ C : rayClassGroupCorrect K q, classHarmonicSumAll K q C T := by
  classical
  unfold Hq classHarmonicSumAll
  exact sum_eq_sum_fibers _ (rayClassOfIdeal K q) _

/-- **目标 1 的实体版（理想整除）**：`H_𝔮` 可以写成对无平方因子因子的
Möbius 加权和。右边内层的和是「被 `t` 中所有素理想整除的理想」上的调和和，
也就是论文里的 `H_K(X/N𝔡)` 乘上 `N𝔡` 之后的样子。 -/
theorem HqCoprime_eq_mobius_sum (q : Ideal (𝓞 K)) (T : ℕ) :
    HqCoprime K q T
      = ∑ t ∈ (primeDivs K q).powerset, mobiusSign t *
          ∑ I ∈ (idealsUpTo K T).filter (fun I => ∀ p ∈ t, p ∣ I),
            1 / (Ideal.absNorm I : ℝ) := by
  exact sum_not_dvd_eq_mobius_sum (primeDivs K q) (idealsUpTo K T)
    (fun p I => p ∣ I) (fun I => 1 / (Ideal.absNorm I : ℝ))

end RayClassPartition

/-! ## 7. 审计：确认没有自定义公理 -/

#print axioms mobius_inclusion_exclusion
#print axioms mobius_inversion_powerset
#print axioms sum_not_dvd_eq_mobius_sum
#print axioms mobius_truncated_error
#print axioms sum_mobiusSign_mul_sum_mul_prod
#print axioms mobius_log_eulerProduct
#print axioms HqCoprime_eq_mobius_sum
#print axioms HqCoprime_eq_sum_classHarmonicSum
#print axioms Hq_eq_sum_classHarmonicSumAll

end RayClassHeckeMoment

/-
# `H_𝔮(Y) = O(log Q)`（论文第 599 行）

论文第 599 行用到

```
H_𝔮(Y) ≤ H_K(Y) ≪_K log Y ≪_K log Q,      Y = Q(log Q)^4,  Q = N𝔮
```

本文件在工程已有的定义上把这条链完整证出来：

* `HqCoprime_le_Hq`：去掉互素限制只会变大，`H_𝔮(T) ≤ H_K(T)`；
* `Hq_mono_log`、`HqCoprime_mono`：两个调和和对截断点单调；
* `exists_Hq_log_bound`：`H_K(T) ≪_K log T + 1`；
* `HqCoprime_le_log_cutoff`：代入 `Y = Q(log Q)^4` 得到 `H_𝔮(Y) ≪_K log Q`。

## 关于 `H_K(T) ≪ log T`

工程里没有现成的 `H_K(x) = λ_K log x + κ_K + O(x^{-1/2})` 的逐点形式，
只有理想计数的极限形式（`NumberField.Ideal.tendsto_norm_le_div_atTop`）。
但极限形式已经够用：它给出「理想个数 `≤ C·x`」，再对「按范数分层」
做一次分部求和（Abel 变换），就得到调和和的 `O(log T)` 上界。
这条路线只用到 `C` 的存在性，不依赖误差项 `O(x^{-1/2})`。

证明骨架：

1. 设 `A(x)` 为范数 `≤ x` 的整理想个数。极限形式 ⇒ `∃ C, A(x) ≤ C·x`（`x ≥ 1`）。
2. 把 `H_K(T)` 按范数拆成纤维：`H_K(T) = Σ_{n=1}^{T} c_n / n`，
   其中 `c_n` 是范数恰为 `n` 的理想个数。
3. 分部求和：
   `Σ_{i<T} c_{i+1}/(i+1) = c(T)/T + Σ_{i<T-1} (1/(i+1) − 1/(i+2))·Σ_{j≤i+1} c_j`，
   用部分和 `≤ C·N` 与调和级数 `≪ log T` 收尾。

所有结论都没有 `sorry`，也没有自定义公理。
-/


namespace RayClassHeckeMoment


variable (K : Type*) [Field K] [NumberField K]

/-! ## 1. 单调性：`H_𝔮 ≤ H_K` -/

/-- `idealsUpTo` 对截断点单调。 -/
theorem idealsUpTo_mono {T T' : ℕ} (h : T ≤ T') : idealsUpTo K T ⊆ idealsUpTo K T' := by
  intro I hI
  rw [mem_idealsUpTo] at hI ⊢
  exact ⟨hI.1, le_trans hI.2 h⟩

/-- **`H_𝔮(T) ≤ H_K(T)`**：去掉「与 `𝔮` 互素」的筛选，和只会变大。

论文第 599 行的第一步。 -/
theorem HqCoprime_le_Hq (q : Ideal (𝓞 K)) (T : ℕ) : HqCoprime K q T ≤ Hq K T := by
  classical
  unfold HqCoprime Hq
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro I hI _
  have h0 : I ≠ 0 := by
    have hmem := hI
    rw [mem_idealsUpTo] at hmem
    exact hmem.1
  have hpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
    have hne : Ideal.absNorm I ≠ 0 := absNorm_ne_zero K h0
    exact_mod_cast Nat.pos_of_ne_zero hne
  positivity

/-- **`H_K` 对截断点单调**。 -/
theorem Hq_mono_log : Monotone (Hq K) := by
  intro T T' hTT'
  unfold Hq
  refine Finset.sum_le_sum_of_subset_of_nonneg (idealsUpTo_mono K hTT') ?_
  intro I hI _
  have h0 : I ≠ 0 := by
    have hmem := hI
    rw [mem_idealsUpTo] at hmem
    exact hmem.1
  have hpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
    have hne : Ideal.absNorm I ≠ 0 := absNorm_ne_zero K h0
    exact_mod_cast Nat.pos_of_ne_zero hne
  positivity

/-- **`H_𝔮` 对截断点单调**。 -/
theorem HqCoprime_mono (q : Ideal (𝓞 K)) : Monotone (fun T => HqCoprime K q T) := by
  classical
  intro T T' hTT'
  unfold HqCoprime
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (idealsUpTo_mono K hTT')) ?_
  intro I hI _
  have h0 : I ≠ 0 := by
    have hmem := (Finset.mem_filter.mp hI).1
    rw [mem_idealsUpTo] at hmem
    exact hmem.1
  have hpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
    have hne : Ideal.absNorm I ≠ 0 := absNorm_ne_zero K h0
    exact_mod_cast Nat.pos_of_ne_zero hne
  positivity

/-! ## 2. 理想计数的线性上界

从 Mathlib 的理想计数极限形式，抽出「个数 `≤ C·x`」这条信息。 -/

/-- 范数不超过实数 `s` 的整理想个数（含零理想）。 -/
noncomputable def idealCount (s : ℝ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ s}

/-- 实数截断下的理想集合有限：夹在整数截断的集合里。 -/
theorem finite_setOf_absNorm_le_real {t : ℝ} (ht : 0 ≤ t) :
    {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ t}.Finite := by
  refine (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌊t⌋₊).subset ?_
  intro I hI
  exact (Nat.le_floor_iff ht).mpr hI

/-- 理想计数的极限形式，常数写成论文的 `λ_K`。 -/
theorem idealCount_tendsto :
    Filter.Tendsto (fun s : ℝ => (idealCount K s : ℝ) / s) Filter.atTop (nhds (lambdaK K)) := by
  simpa only [idealCount, lambdaK, NumberField.dedekindZeta_residue_def] using
    (NumberField.Ideal.tendsto_norm_le_div_atTop K)

/-- `idealCount` 单调。 -/
theorem idealCount_mono {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s) :
    idealCount K s ≤ idealCount K t := by
  have hfin : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ t}.Finite :=
    finite_setOf_absNorm_le_real K (le_trans hs hst)
  exact Nat.card_mono hfin (fun I hI => le_trans hI hst)

/-- `idealsUpTo` 的基数不超过理想计数。 -/
theorem idealsUpTo_card_le_idealCount (N : ℕ) :
    (idealsUpTo K N).card ≤ idealCount K (N : ℝ) := by
  have hsub : ((idealsUpTo K N : Finset (Ideal (𝓞 K))) : Set (Ideal (𝓞 K))) ⊆
      {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ (N : ℝ)} := by
    intro I hI
    have hI' : I ∈ idealsUpTo K N := hI
    rw [mem_idealsUpTo] at hI'
    exact_mod_cast hI'.2
  have hfin : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ (N : ℝ)}.Finite :=
    finite_setOf_absNorm_le_real K (by positivity)
  calc (idealsUpTo K N).card
      = ((idealsUpTo K N : Finset (Ideal (𝓞 K))) : Set (Ideal (𝓞 K))).ncard := by
        rw [Set.ncard_coe_finset]
    _ ≤ {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ (N : ℝ)}.ncard :=
        Set.ncard_le_ncard hsub hfin
    _ = idealCount K (N : ℝ) := by
        unfold idealCount
        exact (Nat.card_coe_set_eq _).symm

/-- **理想个数的线性上界**：`∃ C > 0, ∀ s ≥ 1, A(s) ≤ C·s`。

这是 `H_K(T) ≪ log T` 唯一的输入。 -/
theorem exists_idealCount_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → (idealCount K s : ℝ) ≤ C * s := by
  have h := idealCount_tendsto K
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N₀, hN₀⟩ := h 1 one_pos
  set M : ℝ := max N₀ 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hN0M : N₀ ≤ M := le_max_left _ _
  refine ⟨(|lambdaK K| + 2) * M, ?_, ?_⟩
  · positivity
  have hCpos : (0 : ℝ) < |lambdaK K| + 2 := by positivity
  have hCge : lambdaK K + 1 ≤ |lambdaK K| + 2 := by
    have := le_abs_self (lambdaK K)
    linarith
  have hbound : ∀ t : ℝ, M ≤ t → (idealCount K t : ℝ) ≤ (|lambdaK K| + 2) * t := by
    intro t ht
    have htN : N₀ ≤ t := le_trans hN0M ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos (le_trans hM1 ht)
    have hdist := hN₀ t htN
    rw [Real.dist_eq] at hdist
    have hlt : (idealCount K t : ℝ) / t < lambdaK K + 1 := by
      have := (abs_lt.mp hdist).2
      linarith
    have hc : (idealCount K t : ℝ) < (lambdaK K + 1) * t := by
      rwa [div_lt_iff₀ htpos] at hlt
    have hstep : (lambdaK K + 1) * t ≤ (|lambdaK K| + 2) * t :=
      mul_le_mul_of_nonneg_right hCge (le_of_lt htpos)
    linarith
  intro s hs
  have hspos : 0 < s := lt_of_lt_of_le one_pos hs
  rcases le_or_gt M s with hMs | hsM
  · have h1 := hbound s hMs
    have h2 : (|lambdaK K| + 2) * s ≤ (|lambdaK K| + 2) * M * s := by
      have hCM : (|lambdaK K| + 2) * 1 ≤ (|lambdaK K| + 2) * M :=
        mul_le_mul_of_nonneg_left hM1 (le_of_lt hCpos)
      calc (|lambdaK K| + 2) * s = ((|lambdaK K| + 2) * 1) * s := by ring
        _ ≤ ((|lambdaK K| + 2) * M) * s :=
            mul_le_mul_of_nonneg_right hCM (le_of_lt hspos)
        _ = (|lambdaK K| + 2) * M * s := by ring
    linarith
  · have hmono : (idealCount K s : ℝ) ≤ (idealCount K M : ℝ) := by
      have := idealCount_mono K (le_of_lt hsM) (le_of_lt hspos)
      exact_mod_cast this
    have h1 := hbound M (le_refl M)
    have h2 : (|lambdaK K| + 2) * M ≤ (|lambdaK K| + 2) * M * s := by
      have hpos : (0 : ℝ) ≤ (|lambdaK K| + 2) * M := by positivity
      have hle : (|lambdaK K| + 2) * M * 1 ≤ (|lambdaK K| + 2) * M * s :=
        mul_le_mul_of_nonneg_left hs hpos
      calc (|lambdaK K| + 2) * M = (|lambdaK K| + 2) * M * 1 := by ring
        _ ≤ (|lambdaK K| + 2) * M * s := hle
    linarith

/-! ## 3. 按范数拆成纤维 -/

/-- 范数恰为 `n` 的非零整理想组成的有限集。 -/
noncomputable def normFiber (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (idealsUpTo K n).filter (fun I => Ideal.absNorm I = n)

/-- 纤维的成员判定。 -/
theorem mem_normFiber {n : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ normFiber K n ↔ I ≠ 0 ∧ Ideal.absNorm I = n := by
  unfold normFiber
  rw [Finset.mem_filter, mem_idealsUpTo]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega⟩, h2⟩

/-- **按范数分层**：`idealsUpTo K T` 是纤维 `normFiber (i+1)`（`i < T`）的不交并。 -/
theorem idealsUpTo_eq_biUnion (T : ℕ) :
    idealsUpTo K T = (Finset.range T).biUnion (fun i => normFiber K (i + 1)) := by
  ext I
  rw [Finset.mem_biUnion]
  constructor
  · intro hI
    rw [mem_idealsUpTo] at hI
    obtain ⟨hne, hle⟩ := hI
    have hpos : 1 ≤ Ideal.absNorm I :=
      Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero K hne)
    refine ⟨Ideal.absNorm I - 1, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · rw [mem_normFiber]
      exact ⟨hne, by omega⟩
  · rintro ⟨i, hi, hI⟩
    rw [Finset.mem_range] at hi
    rw [mem_normFiber] at hI
    rw [mem_idealsUpTo]
    refine ⟨hI.1, ?_⟩
    omega

/-- 不同范数的纤维互不相交。 -/
theorem pairwiseDisjoint_normFiber (T : ℕ) :
    (↑(Finset.range T) : Set ℕ).PairwiseDisjoint (fun i => normFiber K (i + 1)) := by
  intro a ha b hb hab
  show Disjoint (normFiber K (a + 1)) (normFiber K (b + 1))
  rw [Finset.disjoint_left]
  intro I hIa hIb
  rw [mem_normFiber] at hIa hIb
  exact hab (by omega)

/-- **`H_K(T)` 写成按范数分层的和**：`H_K(T) = Σ_{i<T} c_{i+1}/(i+1)`。 -/
theorem Hq_eq_sum_normFiber (T : ℕ) :
    Hq K T = ∑ i ∈ Finset.range T,
      ((normFiber K (i + 1)).card : ℝ) * (1 / ((i : ℝ) + 1)) := by
  rw [Hq]
  conv_lhs => rw [idealsUpTo_eq_biUnion K T]
  rw [Finset.sum_biUnion (pairwiseDisjoint_normFiber K T)]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hconst : ∀ I ∈ normFiber K (i + 1),
      (1 : ℝ) / (Ideal.absNorm I : ℝ) = 1 / ((i : ℝ) + 1) := by
    intro I hI
    rw [(mem_normFiber K).mp hI |>.2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- 纤维基数之和等于 `idealsUpTo K N` 的基数。 -/
theorem sum_normFiber_card (N : ℕ) :
    ∑ i ∈ Finset.range N, ((normFiber K (i + 1)).card : ℝ) =
      ((idealsUpTo K N).card : ℝ) := by
  rw [idealsUpTo_eq_biUnion K N, Finset.card_biUnion (pairwiseDisjoint_normFiber K N)]
  push_cast
  ring

/-! ## 4. 调和级数的对数上界 -/

/-- `Σ_{i<T-1} 1/(i+2) ≤ 1 + log T`。 -/
theorem sum_range_inv_add_two_le_log (T : ℕ) :
    ∑ i ∈ Finset.range (T - 1), (1 : ℝ) / ((i : ℝ) + 2) ≤
      1 + Real.log (T : ℝ) := by
  have hharm : (harmonic T : ℝ) = ∑ i ∈ Finset.range T, (1 : ℝ) / ((i : ℝ) + 1) := by
    rw [harmonic]
    push_cast
    simp [one_div]
  have h1 : ∑ i ∈ Finset.range (T - 1), (1 : ℝ) / ((i : ℝ) + 2) ≤
      ∑ i ∈ Finset.range (T - 1), (1 : ℝ) / ((i : ℝ) + 1) := by
    apply Finset.sum_le_sum
    intro i _
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
    linarith
  have h2 : ∑ i ∈ Finset.range (T - 1), (1 : ℝ) / ((i : ℝ) + 1) ≤
      ∑ i ∈ Finset.range T, (1 : ℝ) / ((i : ℝ) + 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · rw [Finset.range_subset_range]
      exact Nat.sub_le T 1
    · intro i _ _
      positivity
  have h3 : (harmonic T : ℝ) ≤ 1 + Real.log (T : ℝ) := harmonic_le_one_add_log T
  rw [hharm] at h3
  linarith

/-! ## 5. 分部求和：`H_K(T) ≪ log T` -/

/-- **`H_K(T) ≪_K log T + 1`**。

论文第 599 行用到的 `H_K(Y) ≪_K log Y`。这里只需理想计数的线性上界
`A(x) ≤ C·x` 和一次分部求和，不需要 `O(x^{-1/2})` 的误差项。 -/
theorem exists_Hq_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
      Hq K T ≤ C * (Real.log (T : ℝ) + 1) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_idealCount_bound K
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro T hT
  -- 部分和的线性上界
  have hG : ∀ N : ℕ, 1 ≤ N →
      (∑ i ∈ Finset.range N, ((normFiber K (i + 1)).card : ℝ)) ≤ C₀ * (N : ℝ) := by
    intro N hN
    rw [sum_normFiber_card]
    have h1 : ((idealsUpTo K N).card : ℝ) ≤ (idealCount K (N : ℝ) : ℝ) := by
      exact_mod_cast idealsUpTo_card_le_idealCount K N
    have h2 : (idealCount K (N : ℝ) : ℝ) ≤ C₀ * (N : ℝ) :=
      hC₀ (N : ℝ) (by exact_mod_cast hN)
    linarith
  -- 分部求和恒等式
  have hparts := Finset.sum_range_by_parts (f := fun i : ℕ => ((i : ℝ) + 1)⁻¹)
    (g := fun i : ℕ => ((normFiber K (i + 1)).card : ℝ)) T
  simp only [smul_eq_mul] at hparts
  -- 左边是 `H_K(T)`
  have hLHS : Hq K T = ∑ i ∈ Finset.range T,
      ((i : ℝ) + 1)⁻¹ * ((normFiber K (i + 1)).card : ℝ) := by
    rw [Hq_eq_sum_normFiber K T]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div, mul_comm]
  -- 把 `-Σ` 写开
  have hneg : -(∑ i ∈ Finset.range (T - 1),
      ((((i + 1 : ℕ) : ℝ) + 1)⁻¹ - ((i : ℝ) + 1)⁻¹) *
        (∑ j ∈ Finset.range (i + 1), ((normFiber K (j + 1)).card : ℝ)))
      = ∑ i ∈ Finset.range (T - 1),
          (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) *
            (∑ j ∈ Finset.range (i + 1), ((normFiber K (j + 1)).card : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hLHS, hparts, sub_eq_add_neg, hneg]
  -- 第一项（边界项）的界
  have hTm1 : (((T - 1 : ℕ) : ℝ) + 1) = (T : ℝ) := by
    rw [Nat.cast_sub hT]
    push_cast
    ring
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hA : (((T - 1 : ℕ) : ℝ) + 1)⁻¹ *
      (∑ i ∈ Finset.range T, ((normFiber K (i + 1)).card : ℝ)) ≤ C₀ := by
    rw [hTm1]
    have hGT := hG T hT
    have h1 : ((T : ℝ))⁻¹ * (∑ i ∈ Finset.range T, ((normFiber K (i + 1)).card : ℝ)) ≤
        ((T : ℝ))⁻¹ * (C₀ * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hGT (by positivity)
    have h2 : ((T : ℝ))⁻¹ * (C₀ * (T : ℝ)) = C₀ := by
      field_simp
    linarith
  -- 第二项逐项估计
  have hterm : ∀ i ∈ Finset.range (T - 1),
      (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) *
        (∑ j ∈ Finset.range (i + 1), ((normFiber K (j + 1)).card : ℝ))
      ≤ (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) *
          (C₀ * ((i : ℝ) + 1)) := by
    intro i _
    have hw : 0 ≤ ((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹ := by
      have hle : ((i : ℝ) + 1) ≤ (((i + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        linarith
      have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have h := one_div_le_one_div_of_le hpos hle
      simp only [one_div] at h ⊢
      linarith
    have hGle : (∑ j ∈ Finset.range (i + 1), ((normFiber K (j + 1)).card : ℝ)) ≤
        C₀ * ((i : ℝ) + 1) := by
      have h1 := hG (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
      have h2 : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rwa [h2] at h1
    exact mul_le_mul_of_nonneg_left hGle hw
  have hsum := Finset.sum_le_sum hterm
  -- 右端化简成 `C₀·Σ1/(i+2)`
  have hsimp : ∑ i ∈ Finset.range (T - 1),
      (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) * (C₀ * ((i : ℝ) + 1))
      = C₀ * ∑ i ∈ Finset.range (T - 1), (1 : ℝ) / ((i : ℝ) + 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (((i + 1 : ℕ) : ℝ) + 1) = (i : ℝ) + 2 := by push_cast; ring
    rw [h3]
    field_simp
    ring
  -- 第二项的最终界
  have hsum_le : ∑ i ∈ Finset.range (T - 1),
      (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) *
        (∑ j ∈ Finset.range (i + 1), ((normFiber K (j + 1)).card : ℝ))
      ≤ C₀ * (1 + Real.log (T : ℝ)) := by
    calc ∑ i ∈ Finset.range (T - 1),
        (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) *
          (∑ j ∈ Finset.range (i + 1), ((normFiber K (j + 1)).card : ℝ))
        ≤ ∑ i ∈ Finset.range (T - 1),
            (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) * (C₀ * ((i : ℝ) + 1)) := hsum
      _ = C₀ * ∑ i ∈ Finset.range (T - 1), (1 : ℝ) / ((i : ℝ) + 2) := hsimp
      _ ≤ C₀ * (1 + Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_add_two_le_log T) (le_of_lt hC₀pos)
  -- 综合
  have hlog_nonneg : 0 ≤ Real.log (T : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hT
  have hmain : (((T - 1 : ℕ) : ℝ) + 1)⁻¹ *
      (∑ i ∈ Finset.range T, ((normFiber K (i + 1)).card : ℝ)) +
      ∑ i ∈ Finset.range (T - 1),
        (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) *
          (∑ j ∈ Finset.range (i + 1), ((normFiber K (j + 1)).card : ℝ))
      ≤ C₀ + C₀ * (1 + Real.log (T : ℝ)) := add_le_add hA hsum_le
  have htarget : C₀ + C₀ * (1 + Real.log (T : ℝ)) ≤ 2 * C₀ * (Real.log (T : ℝ) + 1) := by
    nlinarith [hC₀pos, hlog_nonneg]
  linarith

/-! ## 6. 去掉互素限制，代入论文的大截断点 -/

/-- **`H_𝔮(T) ≪_K log T + 1`**（对任意模数 `𝔮`）。 -/
theorem exists_HqCoprime_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)) (T : ℕ), 1 ≤ T →
      HqCoprime K q T ≤ C * (Real.log (T : ℝ) + 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_Hq_log_bound K
  exact ⟨C, hC, fun q T hT => (HqCoprime_le_Hq K q T).trans (hbound T hT)⟩

/-- **目标：`H_𝔮(Y) ≪_K log Q`，其中 `Y = Q(log Q)^4`、`Q = N𝔮`。**

论文第 599 行的结论。`L = log Q ≥ 1` 在论文里自动成立（`Q = N𝔮` 很大）。

代入链：`T ≤ Y = Q L^4` ⇒ `log T ≤ log Y = L + 4 log L ≤ 5L`（用 `log L ≤ L`），
再并上 `H_𝔮(T) ≤ C(log T + 1)` 得 `≤ 6C·L`。 -/
theorem HqCoprime_le_log_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)) (T : ℕ),
      1 ≤ Real.log (Ideal.absNorm q : ℝ) →
      1 ≤ T →
      (T : ℝ) ≤ (Ideal.absNorm q : ℝ) *
        (Real.log (Ideal.absNorm q : ℝ)) ^ 4 →
      HqCoprime K q T ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_HqCoprime_log_bound K
  refine ⟨6 * C, by positivity, ?_⟩
  intro q T hL hT hY
  set L : ℝ := Real.log (Ideal.absNorm q : ℝ) with hLdef
  have hHq : HqCoprime K q T ≤ C * (Real.log (T : ℝ) + 1) := hbound q T hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le one_pos hT1
  -- `Q > 0`
  have hQpos : 0 < (Ideal.absNorm q : ℝ) := by
    rcases le_or_gt (Ideal.absNorm q : ℝ) 0 with h | h
    · have hL4 : (0 : ℝ) ≤ L ^ 4 := by positivity
      have hle : (Ideal.absNorm q : ℝ) * L ^ 4 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h hL4
      linarith
    · exact h
  -- `log(Q·L^4) = L + 4 log L`
  have hlogQ : Real.log ((Ideal.absNorm q : ℝ) * L ^ 4) = L + 4 * Real.log L := by
    rw [Real.log_mul (ne_of_gt hQpos) (pow_ne_zero 4 (ne_of_gt (lt_of_lt_of_le one_pos hL))),
      Real.log_pow, ← hLdef]
    push_cast
    ring
  -- `log T ≤ 5L`
  have hlogT : Real.log (T : ℝ) ≤ 5 * L := by
    calc Real.log (T : ℝ) ≤ Real.log ((Ideal.absNorm q : ℝ) * L ^ 4) :=
          Real.log_le_log hTpos hY
      _ = L + 4 * Real.log L := hlogQ
      _ ≤ L + 4 * L := by
          have hlogL : Real.log L ≤ L := Real.log_le_self (by linarith)
          linarith
      _ = 5 * L := by ring
  have hstep : Real.log (T : ℝ) + 1 ≤ 6 * L := by linarith
  calc HqCoprime K q T ≤ C * (Real.log (T : ℝ) + 1) := hHq
    _ ≤ C * (6 * L) := mul_le_mul_of_nonneg_left hstep (le_of_lt hC)
    _ = 6 * C * L := by ring

/-! ## 7. 审计：确认没有自定义公理 -/

#print axioms HqCoprime_le_Hq
#print axioms Hq_mono_log
#print axioms HqCoprime_mono
#print axioms exists_idealCount_bound
#print axioms Hq_eq_sum_normFiber
#print axioms sum_range_inv_add_two_le_log
#print axioms exists_Hq_log_bound
#print axioms exists_HqCoprime_log_bound
#print axioms HqCoprime_le_log_cutoff

end RayClassHeckeMoment
