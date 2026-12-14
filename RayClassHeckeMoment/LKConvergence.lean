import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import RayClassHeckeMoment.ACharIBounds

/-! # `LKConvergence`：`P_χ` 的收敛与 `L_K(1,χ)` 的存在性 -/

open Ideal NumberField
open MeasureTheory Filter
open scoped Topology BigOperators


/-
# 模块 E：非主特征 `L_K(1,χ)` 的尾积分收敛

论文模块 E（第 381–429 行）证的是：对**非主**射线类特征 `χ`，
部分和 `P_χ(T)` 在 `T → ∞` 时收敛，因此 `LK K w` 里的 `Classical.choose` 不再是空转。

论文的推理链是

```
L_K(1,χ) = P_χ(T) + R_χ(T),
R_χ(T)   = ∫_T^∞ (A(x,χ) − A(T,χ)) / x² dx,
|A(x,χ)| ≪_K h_𝔮·(√(x/Q) + 1).
```

本文件把这套推理拆成三块，尽量只依赖工程里已经证好的零件：

1. **抽象收敛判据**（目标 1）：只要被积函数在 `x → ∞` 时被
   `K·(√(x/Q) + 1)/x²` 控制，它就可积，于是 `∫_T^N` 当 `N → ∞` 有极限。
   尾积分 `∫_T^∞ (√(x/Q)+1)/x² dx` 的收敛性直接用 `IBounds.integral_tail`。
2. **`A(x,χ)` 的形状**（目标 2）：`A(x,χ)` 写成「共同主项 + 逐类误差」，
   把 `ray_class_char_partial_sum_bound` 原样接过来。
3. **接到 `Pchi`**（目标 3）：把 `Pchi` 按范数分层写成 `Σ a_n/n`，
   用工程已有的离散 Abel 公式 `abel_summation` 得到
   `P_χ(n+1) = A(n+1)/(n+1) + Σ_{i<n} A(i+1)·(1/(i+1) − 1/(i+2))`。
   右边第一项趋于 0，第二项是绝对收敛级数（`|A(i)| ≪ √(iQ)+1`）。
   于是 `P_χ` 收敛，`LK K w` 就是真极限。

**关键一点**：`abel_summation` 只是离散恒等式，本身推不出收敛。
它把 `P_χ` 拆成「边界项 + 级数项」，收敛还要另外说明级数项可和、边界项趋于零。
本文件把这两步单独证成 `summable_abelTerm` 与 `tendsto_boundary_term`。

区别只在「尾巴」的写法：论文用连续积分写 `R_χ`，本文件用的是它的离散对应物。
两者是同一件事（`Σ A(n)(1/n − 1/(n+1))` 就是 `∫ A(x)/x²` 的阶梯近似），
离散版不需要为阶梯函数另建可积性理论。

## 关于「还没接上的那一段」

目标 3 的定理以
`‖Σ_{N𝔞 ≤ N} w 𝔞‖ ≤ C·(√(NQ)+1)` 为显式前提。
把它变成无条件的命题还需要「理想部分和 = Σ_C χ(C)·M_C(x)」这一步，
即把 `M_C` 与理想核 `absNorm` 对齐；工程的 `MC`、`rayClassOfIdeal`
已有零件，第 4 节把这条链接到「逐类计数误差」这个输入上。
-/

noncomputable section


namespace RayClassHeckeMoment


variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、抽象收敛判据（目标 1）

### 1.1 可积时的尾积分有极限

`intervalIntegral_tendsto_integral_Ioi` 是 Mathlib 现成的桥：
`f` 在 `Ioi T` 上可积，则 `∫_T^N f → ∫_T^∞ f`。
-/

/-- **可积 ⟹ 尾积分收敛。**

若 `∫_T^∞ f` 存在（`f` 在 `(T,∞)` 上可积），
则截断积分 `N ↦ ∫_T^N f` 当 `N → ∞` 收敛到它。 -/
theorem tendsto_of_integrable_tail (f : ℝ → ℂ) (T : ℝ)
    (hint : IntegrableOn f (Set.Ioi T)) :
    ∃ L : ℂ, Tendsto (fun N : ℝ => ∫ x in T..N, f x) atTop (nhds L) :=
  ⟨∫ x in Set.Ioi T, f x,
    intervalIntegral_tendsto_integral_Ioi T hint tendsto_id⟩

/-! ### 1.2 从点态界得到可积性

论文的 `|A(x,χ)| ≪ √(x/Q) + 1` 加上尾积分 `∫ (√(x/Q)+1)/x²` 收敛，
控制收敛就给出 `A(x,χ)/x²` 可积。可测性是这里唯一不能省略的额外前提：
只有范数界不能推出可测性。 -/

/-- **尾对照函数可积**：`(√(x/Q)+1)/x²` 在 `(T,∞)` 上可积（`T,Q > 0`）。

这是 `IBounds.integrableOn_tail_integrand` 的接口版本，
对应论文「`∫_T^∞ (√(x/Q)+1)/x² dx < ∞`」。 -/
theorem integrableOn_tail_integrand' (T Q : ℝ) (hT : 0 < T) (hQ : 0 < Q) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (x / Q) + 1) / x ^ 2) (Set.Ioi T) :=
  integrableOn_tail_integrand T Q hT hQ

/-- **由 √ 型点态界推出 `A(x)/x²` 可积。**

若 `‖A x‖ ≤ Kc·(√(x/Q)+1)` 对 `x ≥ T` 成立，且 `A` 在 `(T,∞)` 上可测，
则 `A(x)/x²` 在 `(T,∞)` 上可积。对照函数是
`Kc·((√(x/Q)+1)/x²)`，它由 `integrableOn_tail_integrand` 乘常数得到。 -/
theorem integrableOn_div_sq_of_sqrt_bound
    (A : ℝ → ℂ) {Q T Kc : ℝ} (hT : 0 < T) (hQ : 0 < Q) (_hKc : 0 ≤ Kc)
    (hmeas : Measurable A)
    (hbd : ∀ x ≥ T, ‖A x‖ ≤ Kc * (Real.sqrt (x / Q) + 1)) :
    IntegrableOn (fun x : ℝ => A x / x ^ 2) (Set.Ioi T) := by
  -- 对照函数可积。
  have hg : IntegrableOn (fun x : ℝ => Kc * ((Real.sqrt (x / Q) + 1) / x ^ 2))
      (Set.Ioi T) :=
    (integrableOn_tail_integrand T Q hT hQ).const_mul Kc
  refine Integrable.mono' hg ?_ ?_
  · -- 可测性：`A` 可测，`x ↦ x²` 连续。
    have hden : Measurable (fun x : ℝ => ((x : ℂ) ^ 2)) := by fun_prop
    exact (hmeas.div hden).aestronglyMeasurable
  · -- 逐点比较。
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxT : T < x := hx
    have hx0 : (0 : ℝ) < x := lt_trans hT hxT
    have hx2 : (0 : ℝ) < x ^ 2 := by positivity
    have hnorm2 : ‖((x : ℂ) ^ 2)‖ = x ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have hdiv : ‖A x‖ / ‖((x : ℂ) ^ 2)‖ ≤ Kc * (Real.sqrt (x / Q) + 1) / x ^ 2 := by
      rw [hnorm2]
      exact div_le_div_of_nonneg_right (hbd x hxT.le) hx2.le
    calc ‖A x / ((x : ℂ) ^ 2)‖ = ‖A x‖ / ‖((x : ℂ) ^ 2)‖ := norm_div _ _
      _ ≤ Kc * (Real.sqrt (x / Q) + 1) / x ^ 2 := hdiv
      _ = Kc * ((Real.sqrt (x / Q) + 1) / x ^ 2) := by ring

/-! ### 1.3 主定理：目标 1 的收敛判据 -/

/-- **尾积分收敛判据（精确形式）。**

设 `A : ℝ → ℂ`，`A(x)/x²` 在 `(T,∞)` 上可积，
且 `‖A x‖ ≤ K·(√(x/Q)+1)` 对 `x ≥ T` 成立。
则截断积分 `N ↦ ∫_T^N A(x)/x² dx` 在 `N → ∞` 时收敛。

`hbd` 在这个表述里只是「可积性的说明」：证明实际用的是 `hint`
（只有范数界不能推出可测性，所以可积性必须单独给）。 -/
theorem tendsto_of_summable_integral
    (A : ℝ → ℂ) {Q T Kc : ℝ}
    (_hbd : ∀ x ≥ T, ‖A x‖ ≤ Kc * (Real.sqrt (x / Q) + 1))
    (hint : IntegrableOn (fun x : ℝ => A x / x ^ 2) (Set.Ioi T)) :
    ∃ L : ℂ, Tendsto (fun N : ℝ => ∫ x in T..N, A x / x ^ 2) atTop (nhds L) :=
  tendsto_of_integrable_tail (fun x => A x / x ^ 2) T hint

/-- **尾积分收敛判据（从点态界自动得到可积性）。**

与上一条相同，但可积性由点态界和可测性推出，不需要调用方另给 `IntegrableOn`。 -/
theorem tendsto_tail_integral_of_sqrt_bound
    (A : ℝ → ℂ) {Q T Kc : ℝ} (hT : 0 < T) (hQ : 0 < Q) (hKc : 0 ≤ Kc)
    (hmeas : Measurable A)
    (hbd : ∀ x ≥ T, ‖A x‖ ≤ Kc * (Real.sqrt (x / Q) + 1)) :
    ∃ L : ℂ, Tendsto (fun N : ℝ => ∫ x in T..N, A x / x ^ 2) atTop (nhds L) :=
  tendsto_of_summable_integral A hbd
    (integrableOn_div_sq_of_sqrt_bound A hT hQ hKc hmeas hbd)

/-- **尾对照函数的收敛值与显式值。**

`∫_T^N (√(x/Q)+1)/x² dx → 2/√(QT) + 1/T`
（`IBounds.integral_tail` 的截断版）。这正是论文第 605 行的积分。 -/
theorem tendsto_integral_tail (T Q : ℝ) (hT : 0 < T) (hQ : 0 < Q) :
    Tendsto (fun N : ℝ => ∫ x in T..N, (Real.sqrt (x / Q) + 1) / x ^ 2) atTop
      (nhds (2 / Real.sqrt (Q * T) + 1 / T)) := by
  have h : Tendsto (fun N : ℝ => ∫ x in T..N, (Real.sqrt (x / Q) + 1) / x ^ 2) atTop
      (nhds (∫ x in Set.Ioi T, (Real.sqrt (x / Q) + 1) / x ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi T (integrableOn_tail_integrand T Q hT hQ) tendsto_id
  rwa [integral_tail T Q hT hQ] at h

/-! ## 二、`A(x,χ)` 的形状与它的界（目标 2）

论文里

```
A(x,χ) = Σ_C χ(C)·M_C(x) = Σ_C χ(C)·(c_𝔮·x + E_C(x)) = Σ_C χ(C)·E_C(x)，
|A(x,χ)| ≤ h_𝔮·K·(√(x/Q) + 1)。
```

工程已经把最后一步证成了 `ray_class_char_partial_sum_bound`。
这里只把它重述成「关于 `x` 的函数」的形式，好接到第一部分的收敛判据上。
-/

/-- **论文的 `A(x,χ)`（抽象形状）**：共同主项 `c_𝔮·x` 加逐类误差 `E x C`。 -/
noncomputable def charPartialSum (q : Ideal (𝓞 K)) [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (E : ℝ → rayClassGroupCorrect K q → ℂ) (cq : ℝ) (x : ℝ) : ℂ :=
  ∑ C : rayClassGroupCorrect K q, (χ C : ℂ) * ((cq : ℂ) * (x : ℂ) + E x C)

/-- **`A(x,χ)` 的界（目标 2 的成品）。**

若每个类上的误差满足 `‖E x C‖ ≤ K₀·(√(x/Q)+1)`，则

```
‖A(x,χ)‖ ≤ h_𝔮·K₀·(√(x/Q) + 1)。
```

证明直接调用 `ray_class_char_partial_sum_bound`：
它内部先用非主特征 `Σ_C χ(C) = 0` 消去共同主项，再用三角不等式收尾。 -/
theorem norm_charPartialSum_le (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (hχ : χ ≠ 1)
    (E : ℝ → rayClassGroupCorrect K q → ℂ) (cq K₀ Q x : ℝ)
    (hE : ∀ C, ‖E x C‖ ≤ K₀ * (Real.sqrt (x / Q) + 1)) :
    ‖charPartialSum K q χ E cq x‖
      ≤ (rayClassNumberCorrect K q : ℝ) * (K₀ * (Real.sqrt (x / Q) + 1)) := by
  have h := ray_class_char_partial_sum_bound (K := K) q χ hχ (E x) cq x K₀ Q hE
  calc ‖charPartialSum K q χ E cq x‖
      = ‖∑ C : rayClassGroupCorrect K q,
          (χ C : ℂ) * ((cq : ℂ) * (x : ℂ) + E x C)‖ := rfl
    _ ≤ (rayClassNumberCorrect K q : ℝ) * (K₀ * (Real.sqrt (x / Q) + 1)) := h

/-- **目标 1 与目标 2 的接口：`A(x,χ)` 的尾积分收敛。**

若误差项逐类满足 `‖E x C‖ ≤ K₀(√(x/Q)+1)`，且 `A(x,χ)/x²` 在 `(T,∞)` 上可积，
则 `∫_T^N A(x,χ)/x² dx` 当 `N → ∞` 收敛。

这是论文 `R_χ` 的连续形式：把 `A` 换成 `A(x,χ)`，
得到的就是论文 `R_χ(T) = ∫_T^∞ (A(x,χ) − A(T,χ))/x² dx` 里积分的收敛性。 -/
theorem tendsto_tail_integral_of_class_error
    (q : Ideal (𝓞 K)) [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (hχ : χ ≠ 1)
    (E : ℝ → rayClassGroupCorrect K q → ℂ) (cq K₀ Q T : ℝ)
    (_hK₀ : 0 ≤ K₀) (_hQ : 0 < Q)
    (hE : ∀ x, T ≤ x → ∀ C, ‖E x C‖ ≤ K₀ * (Real.sqrt (x / Q) + 1))
    (hint : IntegrableOn (fun x : ℝ => charPartialSum K q χ E cq x / x ^ 2) (Set.Ioi T)) :
    ∃ L : ℂ,
      Tendsto (fun N : ℝ => ∫ x in T..N, charPartialSum K q χ E cq x / x ^ 2)
        atTop (nhds L) := by
  refine tendsto_of_summable_integral (A := fun x => charPartialSum K q χ E cq x)
    (Q := Q) (T := T) (Kc := (rayClassNumberCorrect K q : ℝ) * K₀) ?_ hint
  intro x hx
  have hb := norm_charPartialSum_le K q χ hχ E cq K₀ Q x
    (fun C => hE x hx C)
  calc ‖charPartialSum K q χ E cq x‖
      ≤ (rayClassNumberCorrect K q : ℝ) * (K₀ * (Real.sqrt (x / Q) + 1)) := hb
    _ = ((rayClassNumberCorrect K q : ℝ) * K₀) * (Real.sqrt (x / Q) + 1) := by ring

/-! ## 三、接到 `Pchi`：非主特征部分和收敛（目标 3） -/

/-! ### 3.1 按范数分层

`Pchi K w T = Σ_{N𝔞 ≤ T} w 𝔞 / N𝔞`。
把同一范数的理想归到一个纤维 `normFiber n` 里，
`Pchi` 就变成数列 `Σ_{n ≤ T} a_n/n`，`a_n` 是纤维上的权和。 -/

/-- 范数纤维上的权和 `a_n = Σ_{N𝔞 = n} w 𝔞`。 -/
noncomputable def fiberSum (w : Ideal (𝓞 K) → ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ normFiber K n, w I

/-- 理想部分和 `A(N) = Σ_{N𝔞 ≤ N} w 𝔞`（论文 `A(x,χ)` 的离散截断）。 -/
noncomputable def idealPartialSum (w : Ideal (𝓞 K) → ℂ) (N : ℕ) : ℂ :=
  ∑ I ∈ idealsUpTo K N, w I

/-- 零范数纤维是空的。 -/
theorem normFiber_zero : normFiber K (0 : ℕ) = ∅ := by
  ext I
  simp only [Finset.notMem_empty, iff_false, mem_normFiber, not_and]
  intro hne h0
  exact hne (Ideal.absNorm_eq_zero_iff.mp h0)

/-- 零范数纤维上的权和为零。 -/
theorem fiberSum_zero (w : Ideal (𝓞 K) → ℂ) : fiberSum K w 0 = 0 := by
  rw [fiberSum, normFiber_zero, Finset.sum_empty]

/-- 纤维和之和等于理想部分和：`Σ_{n ≤ N} a_n = A(N)`。 -/
theorem sum_range_fiberSum_eq_idealPartialSum (w : Ideal (𝓞 K) → ℂ) (N : ℕ) :
    ∑ i ∈ Finset.range N, fiberSum K w (i + 1) = idealPartialSum K w N := by
  classical
  unfold idealPartialSum fiberSum
  rw [idealsUpTo_eq_biUnion K N, Finset.sum_biUnion (pairwiseDisjoint_normFiber K N)]

/-- **`Pchi` 按范数分层**：`P_χ(T) = Σ_{n=1}^{T} a_n/n`。 -/
theorem Pchi_eq_sum_fiber (w : Ideal (𝓞 K) → ℂ) (T : ℕ) :
    Pchi K w T =
      ∑ i ∈ Finset.range T, fiberSum K w (i + 1) * ((i : ℂ) + 1)⁻¹ := by
  classical
  unfold Pchi
  rw [idealsUpTo_eq_biUnion K T, Finset.sum_biUnion (pairwiseDisjoint_normFiber K T)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ I ∈ normFiber K (i + 1), (Ideal.absNorm I : ℂ) = ((i + 1 : ℕ) : ℂ) := by
    intro I hI
    rw [(mem_normFiber K).mp hI |>.2]
  calc
    ∑ I ∈ normFiber K (i + 1), w I / (Ideal.absNorm I : ℂ)
        = ∑ I ∈ normFiber K (i + 1), w I / ((i + 1 : ℕ) : ℂ) :=
          Finset.sum_congr rfl fun I hI => by rw [hconst I hI]
    _ = (∑ I ∈ normFiber K (i + 1), w I) / ((i + 1 : ℕ) : ℂ) :=
          (Finset.sum_div _ _ _).symm
    _ = fiberSum K w (i + 1) * ((i : ℂ) + 1)⁻¹ := by
          rw [fiberSum, div_eq_mul_inv]
          congr 1
          push_cast
          ring

/-! ### 3.2 离散 Abel 公式

用工程里的 `abel_summation`，把 `P_χ(n+1)` 拆成边界项与级数项。 -/

/-- Abel 级数的第 `i` 项：`A(i+1)·(1/(i+1) − 1/(i+2))`。 -/
noncomputable def abelTerm (w : Ideal (𝓞 K) → ℂ) (i : ℕ) : ℂ :=
  idealPartialSum K w (i + 1) * (((i : ℂ) + 1)⁻¹ - ((i : ℂ) + 2)⁻¹)

/-- **`P_χ(n+1)` 的 Abel 分解。**

```
P_χ(n+1) = A(n+1)/(n+1) + Σ_{i<n} A(i+1)·(1/(i+1) − 1/(i+2))。
```

第一项是边界项（论文里 `A(T,χ)/T` 的位置），第二项是级数项。
证明直接用 `abel_summation`，再按范数分层把 `Σ a_k` 认成 `A`。 -/
theorem Pchi_abel (w : Ideal (𝓞 K) → ℂ) (n : ℕ) :
    Pchi K w (n + 1) =
      idealPartialSum K w (n + 1) * ((n : ℂ) + 1)⁻¹
        + ∑ i ∈ Finset.range n, abelTerm K w i := by
  rw [Pchi_eq_sum_fiber K w (n + 1)]
  rw [abel_summation (fun k => fiberSum K w k) n]
  rw [sum_range_fiberSum_eq_idealPartialSum K w (n + 1)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_range_fiberSum_eq_idealPartialSum K w (i + 1)]
  rfl

/-! ### 3.3 级数项绝对收敛

`‖A(i+1)‖ ≪ √((i+1)Q) + 1`，而 `|1/(i+1) − 1/(i+2)| = 1/((i+1)(i+2))`，
所以第 `i` 项被 `(√Q+1)·(i+1)^{-3/2}` 控制，后者可和。 -/

/-- `s^{-1/2} = 1/√s`（`s > 0`）。 -/
theorem rpow_neg_half_eq_inv_sqrt (s : ℝ) (hs : 0 < s) :
    s ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt s := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]

/-- `s^{-1} = 1/s`（`s > 0`）。 -/
theorem rpow_neg_one_eq_inv (s : ℝ) (hs : 0 < s) :
    s ^ (-1 : ℝ) = 1 / s := by
  rw [Real.rpow_neg hs.le, Real.rpow_one, inv_eq_one_div]

/-- `s^{-3/2} = 1/(s·√s)`（`s > 0`）。 -/
theorem rpow_neg_three_halves_eq_inv_mul_sqrt (s : ℝ) (hs : 0 < s) :
    s ^ (-(3 / 2) : ℝ) = 1 / (s * Real.sqrt s) := by
  rw [Real.rpow_neg hs.le]
  have hpow : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
    have hsplit : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow, inv_eq_one_div]

/-- `(n+1)^{-c} → 0`（`c > 0`）。 -/
theorem tendsto_nat_add_one_rpow_neg (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-c)) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-c)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- `Σ (n+1)^{-c}` 收敛（`c > 1`）。 -/
theorem summable_nat_add_one_rpow_neg (c : ℝ) (hc : 1 < c) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-c)) := by
  have h : Summable (fun k : ℕ => (k : ℝ) ^ (-c)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-c)) :=
    (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h2

/-- **Abel 级数项的模长界**：

```
‖A(i+1)·(1/(i+1) − 1/(i+2))‖ ≤ C·(√Q+1)·(i+1)^{-3/2}。
``` -/
theorem norm_abelTerm_le (w : Ideal (𝓞 K) → ℂ) {C Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 < Q)
    (hA : ∀ N : ℕ, 1 ≤ N →
      ‖idealPartialSum K w N‖ ≤ C * (Real.sqrt ((N : ℝ) * Q) + 1))
    (i : ℕ) :
    ‖abelTerm K w i‖ ≤ C * (Real.sqrt Q + 1) * (((i : ℝ) + 1) ^ (-(3 / 2) : ℝ)) := by
  -- 记 `s = i+1`。
  have hs1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hs0 : (0 : ℝ) < (i : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hs1
  -- `A(i+1)` 的界。
  have hAi : ‖idealPartialSum K w (i + 1)‖
      ≤ C * (Real.sqrt (((i + 1 : ℕ) : ℝ) * Q) + 1) :=
    hA (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
  -- 差分恒等式与它的模长。
  have hdiff : ((i : ℂ) + 1)⁻¹ - ((i : ℂ) + 2)⁻¹
      = (((((i : ℝ) + 1) * ((i : ℝ) + 2))⁻¹ : ℝ) : ℂ) := by
    have h1 : (i : ℂ) + 1 = (((i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (i : ℂ) + 2 = (((i : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hnormdiff : ‖((i : ℂ) + 1)⁻¹ - ((i : ℂ) + 2)⁻¹‖
      = 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [inv_eq_one_div]
  -- 把 `√((i+1)Q)` 化成 `√Q·√(i+1)`。
  have hsq : Real.sqrt (((i : ℝ) + 1) * Q) = Real.sqrt ((i : ℝ) + 1) * Real.sqrt Q :=
    Real.sqrt_mul hs0.le Q
  have hcast : (((i + 1 : ℕ) : ℝ) * Q) = ((i : ℝ) + 1) * Q := by push_cast; ring
  -- 关键的纯实不等式。
  have hcore : (Real.sqrt ((i : ℝ) + 1) * Real.sqrt Q + 1)
        / (((i : ℝ) + 1) * ((i : ℝ) + 2))
      ≤ (Real.sqrt Q + 1) * (((i : ℝ) + 1) ^ (-(3 / 2) : ℝ)) := by
    have hsqrt_le : Real.sqrt ((i : ℝ) + 1) ≤ (i : ℝ) + 1 := by
      have hge1 : (1 : ℝ) ≤ Real.sqrt ((i : ℝ) + 1) := by
        have h : Real.sqrt 1 ≤ Real.sqrt ((i : ℝ) + 1) := Real.sqrt_le_sqrt hs1
        rwa [Real.sqrt_one] at h
      have hsq' := Real.sq_sqrt hs0.le
      nlinarith [Real.sqrt_nonneg ((i : ℝ) + 1),
        mul_nonneg (Real.sqrt_nonneg ((i : ℝ) + 1))
          (sub_nonneg.mpr hge1)]
    rw [rpow_neg_three_halves_eq_inv_mul_sqrt _ hs0, mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- 目标：`(√s·√Q+1)·(s·√s) ≤ (√Q+1)·(s·(s+1))`
    have hsqrt_sq : Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) = (i : ℝ) + 1 :=
      Real.mul_self_sqrt hs0.le
    have hle : Real.sqrt ((i : ℝ) + 1) * ((i : ℝ) + 1)
        ≤ ((i : ℝ) + 1) * ((i : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hsqrt_le hs0.le
    have hleQ : Real.sqrt Q * (Real.sqrt ((i : ℝ) + 1) * ((i : ℝ) + 1))
        ≤ Real.sqrt Q * (((i : ℝ) + 1) * ((i : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg Q)
    have hprod : (Real.sqrt ((i : ℝ) + 1) * Real.sqrt Q + 1)
          * (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))
        = Real.sqrt Q * (((i : ℝ) + 1) * ((i : ℝ) + 1))
          + ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) := by
      calc (Real.sqrt ((i : ℝ) + 1) * Real.sqrt Q + 1)
            * (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))
          = (Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) * Real.sqrt Q
              * ((i : ℝ) + 1) + ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) := by ring
        _ = ((i : ℝ) + 1) * Real.sqrt Q * ((i : ℝ) + 1)
              + ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) := by rw [hsqrt_sq]
        _ = Real.sqrt Q * (((i : ℝ) + 1) * ((i : ℝ) + 1))
              + ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) := by ring
    rw [hprod]
    nlinarith [hle, hleQ, hsqrt_sq, Real.sqrt_nonneg ((i : ℝ) + 1),
      Real.sqrt_nonneg Q, hs0, hQ, mul_nonneg (Real.sqrt_nonneg Q) hs0.le]
  calc ‖abelTerm K w i‖
      = ‖idealPartialSum K w (i + 1)‖ * ‖((i : ℂ) + 1)⁻¹ - ((i : ℂ) + 2)⁻¹‖ := by
        rw [abelTerm, norm_mul]
    _ ≤ (C * (Real.sqrt (((i + 1 : ℕ) : ℝ) * Q) + 1))
          * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := by
        refine mul_le_mul hAi ?_ (by positivity) (by positivity)
        rw [hnormdiff]
    _ = C * ((Real.sqrt ((i : ℝ) + 1) * Real.sqrt Q + 1)
          / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := by
        rw [hcast, hsq]
        ring
    _ ≤ C * ((Real.sqrt Q + 1) * (((i : ℝ) + 1) ^ (-(3 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcore hC
    _ = C * (Real.sqrt Q + 1) * (((i : ℝ) + 1) ^ (-(3 / 2) : ℝ)) := by ring

/-- **Abel 级数项可和。** -/
theorem summable_abelTerm (w : Ideal (𝓞 K) → ℂ) {C Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 < Q)
    (hA : ∀ N : ℕ, 1 ≤ N →
      ‖idealPartialSum K w N‖ ≤ C * (Real.sqrt ((N : ℝ) * Q) + 1)) :
    Summable (fun i : ℕ => abelTerm K w i) := by
  have hbase : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ)) :=
    summable_nat_add_one_rpow_neg (3 / 2) (by norm_num)
  have hg : Summable
      (fun i : ℕ => C * (Real.sqrt Q + 1) * (((i : ℝ) + 1) ^ (-(3 / 2) : ℝ))) :=
    Summable.mul_left (C * (Real.sqrt Q + 1)) hbase
  exact hg.of_norm_bounded (fun i => norm_abelTerm_le K w hC hQ hA i)

/-! ### 3.4 边界项趋于零

`A(n+1)/(n+1) → 0`，因为分子 `≪ √(nQ)+1`、分母 `n+1`。 -/

/-- **边界项趋于零**：`A(n+1)/(n+1) → 0`（在目标 3 的界之下）。 -/
theorem tendsto_boundary_term (w : Ideal (𝓞 K) → ℂ) {C Q : ℝ}
    (hC : 0 ≤ C) (_hQ : 0 < Q)
    (hA : ∀ N : ℕ, 1 ≤ N →
      ‖idealPartialSum K w N‖ ≤ C * (Real.sqrt ((N : ℝ) * Q) + 1)) :
    Tendsto (fun n : ℕ => idealPartialSum K w (n + 1) * ((n : ℂ) + 1)⁻¹)
      atTop (nhds 0) := by
  -- 上界函数 `(n+1)^{-1/2} + (n+1)^{-1}` 趋于 0。
  have hlim : Tendsto
      (fun n : ℕ => C * (Real.sqrt Q + 1)
        * (((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) + ((n : ℝ) + 1) ^ (-1 : ℝ)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) atTop (nhds 0) :=
      tendsto_nat_add_one_rpow_neg (1 / 2) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-1 : ℝ)) atTop (nhds 0) :=
      tendsto_nat_add_one_rpow_neg 1 (by norm_num)
    have := (h1.add h2).const_mul (C * (Real.sqrt Q + 1))
    simpa [mul_add, mul_assoc, mul_comm, mul_left_comm] using this
  refine squeeze_zero_norm (fun n => ?_) hlim
  -- 逐点的界。
  have hs1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs0 : (0 : ℝ) < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hs1
  have hAi : ‖idealPartialSum K w (n + 1)‖
      ≤ C * (Real.sqrt (((n + 1 : ℕ) : ℝ) * Q) + 1) :=
    hA (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hcast : (((n + 1 : ℕ) : ℝ) * Q) = ((n : ℝ) + 1) * Q := by push_cast; ring
  have hnorm_inv : ‖((n : ℂ) + 1)⁻¹‖ = 1 / ((n : ℝ) + 1) := by
    have h1 : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_eq_one_div]
  have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt hs0.le
  calc ‖idealPartialSum K w (n + 1) * ((n : ℂ) + 1)⁻¹‖
      = ‖idealPartialSum K w (n + 1)‖ * ‖((n : ℂ) + 1)⁻¹‖ := norm_mul _ _
    _ = ‖idealPartialSum K w (n + 1)‖ * (1 / ((n : ℝ) + 1)) := by rw [hnorm_inv]
    _ ≤ (C * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt Q + 1)) * (1 / ((n : ℝ) + 1)) := by
        have hAi' : ‖idealPartialSum K w (n + 1)‖
            ≤ C * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt Q + 1) := by
          rw [hcast, Real.sqrt_mul hs0.le Q] at hAi
          exact hAi
        exact mul_le_mul_of_nonneg_right hAi' (by positivity)
    _ = C * (Real.sqrt Q * (1 / Real.sqrt ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1)) := by
        have hsdiv : Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1)
            = 1 / Real.sqrt ((n : ℝ) + 1) := by
          have hne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hs0).ne'
          field_simp
          linarith [hsq]
        have hkey : (Real.sqrt ((n : ℝ) + 1) * Real.sqrt Q + 1) * (1 / ((n : ℝ) + 1))
            = Real.sqrt Q
                * (Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by
          ring
        rw [mul_assoc, hkey, hsdiv]
    _ = C * (Real.sqrt Q * (((n : ℝ) + 1) ^ (-(1 / 2) : ℝ))
          + ((n : ℝ) + 1) ^ (-1 : ℝ)) := by
        rw [rpow_neg_half_eq_inv_sqrt _ hs0, rpow_neg_one_eq_inv _ hs0]
    _ ≤ C * (Real.sqrt Q + 1)
          * (((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) + ((n : ℝ) + 1) ^ (-1 : ℝ)) := by
        have hx : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by positivity
        have hy : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (-1 : ℝ) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg Q)) hy,
          mul_nonneg hC hx]

/-! ### 3.5 目标 3 的主定理 -/

/-- **非主特征部分和收敛（目标 3）。**

若理想部分和满足论文式的界
`‖Σ_{N𝔞 ≤ N} w 𝔞‖ ≤ C·(√(NQ)+1)`，
则 `P_χ(T)` 在 `T → ∞` 时收敛。

证明：Abel 分解 + 级数项绝对收敛 + 边界项趋于零。 -/
theorem tendsto_Pchi_of_partial_sum_bound (w : Ideal (𝓞 K) → ℂ) {C Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 < Q)
    (hA : ∀ N : ℕ, 1 ≤ N →
      ‖idealPartialSum K w N‖ ≤ C * (Real.sqrt ((N : ℝ) * Q) + 1)) :
    ∃ L : ℂ, Tendsto (fun T : ℕ => Pchi K w T) atTop (nhds L) := by
  have hsum : Summable (fun i : ℕ => abelTerm K w i) :=
    summable_abelTerm K w hC hQ hA
  have hpartial : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, abelTerm K w i)
      atTop (nhds (∑' i : ℕ, abelTerm K w i)) :=
    hsum.hasSum.tendsto_sum_nat
  have hbnd := tendsto_boundary_term K w hC hQ hA
  have hsum2 : Tendsto (fun n : ℕ =>
      idealPartialSum K w (n + 1) * ((n : ℂ) + 1)⁻¹
        + ∑ i ∈ Finset.range n, abelTerm K w i)
      atTop (nhds (∑' i : ℕ, abelTerm K w i)) := by
    simpa using hbnd.add hpartial
  have hfinal : Tendsto (fun n : ℕ => Pchi K w (n + 1)) atTop
      (nhds (∑' i : ℕ, abelTerm K w i)) := by
    refine hsum2.congr' ?_
    exact Filter.Eventually.of_forall fun n => (Pchi_abel K w n).symm
  refine ⟨∑' i : ℕ, abelTerm K w i, ?_⟩
  simpa using (tendsto_add_atTop_iff_nat 1).mp hfinal

/-- **`LK K w` 是真极限（目标 3 的落点）。**

在论文式的部分和界之下，`Pchi K w` 收敛到 `LK K w`。
也就是说 `LK K w` 定义里那个 `Classical.choose` 挑到的是真极限，不是兜底的 `0`。 -/
theorem LK_is_true_limit_of_partial_sum_bound (w : Ideal (𝓞 K) → ℂ) {C Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 < Q)
    (hA : ∀ N : ℕ, 1 ≤ N →
      ‖idealPartialSum K w N‖ ≤ C * (Real.sqrt ((N : ℝ) * Q) + 1)) :
    Tendsto (fun T : ℕ => Pchi K w T) atTop (nhds (LK K w)) := by
  obtain ⟨L, hL⟩ := tendsto_Pchi_of_partial_sum_bound K w hC hQ hA
  exact LK_spec K w ⟨L, hL⟩

/-! ## 四、把目标 2 接到 `Pchi`：按射线类计数误差 ⇒ 收敛

论文的 `A(x,χ)` 是**按射线类**写的：`A(x,χ) = Σ_C χ(C)·M_C(x)`。
第三部分用的是「理想部分和」`Σ_{N𝔞≤N} w 𝔞`。要接上，只需把理想按
`rayClassOfIdeal` 分组（工程里 `MobiusAssembly.sum_eq_sum_fibers` 已经证好）。

下面 `classCount K q C N` 就是论文的 `M_C(N)`：射线类 `C` 中范数不超过 `N`
的非零理想个数。它对应 `MC q C (N:ℝ)`；两者相等只差一个
「子类型基数 = 有限集基数」的翻译，这一步本文件没有做，是末尾缺口之一。

这一节把 `ray_class_char_partial_sum_bound` 与第三部分的收敛定理拼起来：
**逐类计数误差 ⇒ `A` 的部分和界 ⇒ `Pchi` 收敛 ⇒ `LK` 是真极限。**
-/

/-- 射线类 `C` 中范数不超过 `N` 的非零理想个数（`M_C(N)` 的整数截断版）。 -/
noncomputable def classCount (q : Ideal (𝓞 K)) [Fintype (rayClassGroupCorrect K q)]
    (C : rayClassGroupCorrect K q) (N : ℕ) : ℕ := by
  classical
  exact ((idealsUpTo K N).filter (fun I => rayClassOfIdeal K q I = C)).card

/-- **按射线类分组**：把特征加权理想和写成逐类的计数和。

```
Σ_{N𝔞≤N} χ([𝔞]) = Σ_C χ(C)·M_C(N)。
```
这是 `Finset.sum_fiberwise` 的直接实例。 -/
theorem idealPartialSum_eq_sum_classCount (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)] (χ : RayCharCorrect K q) (N : ℕ) :
    idealPartialSum K (fun I => (χ (rayClassOfIdeal K q I) : ℂ)) N
      = ∑ C : rayClassGroupCorrect K q, (classCount K q C N : ℂ) * (χ C : ℂ) := by
  classical
  unfold idealPartialSum classCount
  rw [← Finset.sum_fiberwise (s := idealsUpTo K N) (g := rayClassOfIdeal K q)
    (f := fun I => (χ (rayClassOfIdeal K q I) : ℂ))]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hinner : ∑ I ∈ (idealsUpTo K N).filter (fun I => rayClassOfIdeal K q I = C),
        (χ (rayClassOfIdeal K q I) : ℂ)
      = ∑ I ∈ (idealsUpTo K N).filter (fun I => rayClassOfIdeal K q I = C), (χ C : ℂ) := by
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_filter.mp hI).2]
  rw [hinner, Finset.sum_const, nsmul_eq_mul]

/-- **逐类计数误差 ⇒ `A` 的部分和界。**

设 `χ` 非主、每个射线类的计数满足
`‖M_C(N) − c·N‖ ≤ K₀·(√(N/Q)+1)`，则

```
‖Σ_{N𝔞≤N} χ([𝔞])‖ ≤ h_𝔮·K₀·(√(N/Q)+1)。
```

证明：先按射线类分组，再调用 `ray_class_char_partial_sum_bound`
（它内部用 `Σ_C χ(C) = 0` 消掉共同主项 `c·N`）。 -/
theorem idealPartialSum_bound_of_class_count (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (hχ : χ ≠ 1)
    (c K₀ Q : ℝ) (_hK₀ : 0 ≤ K₀) (_hQ : 0 < Q)
    (N : ℕ) (_hN : 1 ≤ N)
    (hcount : ∀ C : rayClassGroupCorrect K q,
      ‖(classCount K q C N : ℂ) - (c : ℂ) * ((N : ℝ) : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) :
    ‖idealPartialSum K (fun I => (χ (rayClassOfIdeal K q I) : ℂ)) N‖
      ≤ (rayClassNumberCorrect K q : ℝ) * (K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) := by
  rw [idealPartialSum_eq_sum_classCount K q χ N]
  -- 把 `M_C(N)` 写成 `c·N + (M_C(N) − c·N)`，再用上游的界。
  have hEq : (∑ C : rayClassGroupCorrect K q, (classCount K q C N : ℂ) * (χ C : ℂ))
      = ∑ C : rayClassGroupCorrect K q,
          (χ C : ℂ) * ((c : ℂ) * ((N : ℝ) : ℂ)
            + ((classCount K q C N : ℂ) - (c : ℂ) * ((N : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun C _ => ?_
    ring
  rw [hEq]
  exact ray_class_char_partial_sum_bound (K := K) q χ hχ
    (fun C => (classCount K q C N : ℂ) - (c : ℂ) * ((N : ℝ) : ℂ)) c (N : ℝ) K₀ Q
    (fun C => hcount C)

/-- **目标 3 的完整链条：逐类计数误差 ⇒ `Pchi` 收敛。**

这是把论文模块 B/E 接到一起的地方：

* 输入：每个射线类的计数误差 `‖M_C(N) − c·N‖ ≤ K₀·(√(N/Q)+1)`；
* 中间：`A(N) = Σ_C χ(C)·M_C(N)` 的部分和界（上一条）；
* 输出：`P_χ(T)` 收敛。

权重取论文的 `w 𝔞 = χ([𝔞])`（`RayCharCorrect` 作用在 `rayClassOfIdeal` 上）。 -/
theorem tendsto_Pchi_of_class_count_bound (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (hχ : χ ≠ 1)
    (c K₀ Q : ℝ) (hK₀ : 0 ≤ K₀) (hQ : 0 < Q)
    (hcount : ∀ (C : rayClassGroupCorrect K q) (N : ℕ), 1 ≤ N →
      ‖(classCount K q C N : ℂ) - (c : ℂ) * ((N : ℝ) : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) :
    ∃ L : ℂ,
      Tendsto (fun T : ℕ => Pchi K (fun I => (χ (rayClassOfIdeal K q I) : ℂ)) T)
        atTop (nhds L) := by
  -- 论文的界是 `√(N/Q)`；第三部分的定理用 `√(N·Q')`，取 `Q' = 1/Q`。
  refine tendsto_Pchi_of_partial_sum_bound (K := K)
    (w := fun I => (χ (rayClassOfIdeal K q I) : ℂ))
    (C := (rayClassNumberCorrect K q : ℝ) * K₀) (Q := 1 / Q)
    (hC := mul_nonneg (by positivity) hK₀) (hQ := by positivity) ?_
  intro N hN
  have h := idealPartialSum_bound_of_class_count K q χ hχ c K₀ Q hK₀ hQ N hN
    (fun C => hcount C N hN)
  have hQinv : (N : ℝ) * (1 / Q) = (N : ℝ) / Q := by ring
  rw [hQinv]
  calc ‖idealPartialSum K (fun I => (χ (rayClassOfIdeal K q I) : ℂ)) N‖
      ≤ (rayClassNumberCorrect K q : ℝ) * (K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) := h
    _ = ((rayClassNumberCorrect K q : ℝ) * K₀) * (Real.sqrt ((N : ℝ) / Q) + 1) := by ring

/-- **最终落点：逐类计数误差 ⇒ `LK` 是真极限。**

对非主特征 `χ` 和论文的权重 `w 𝔞 = χ([𝔞])`，
若每个射线类的计数满足引理 2.1 形状的误差界，则

```
P_χ(T) → LK K w，
```

即 `LK` 定义里的 `Classical.choose` 确实挑到了极限，而不是兜底的 `0`。 -/
theorem LK_is_true_limit_of_class_count_bound (q : Ideal (𝓞 K))
    [Fintype (rayClassGroupCorrect K q)]
    (χ : RayCharCorrect K q) (hχ : χ ≠ 1)
    (c K₀ Q : ℝ) (hK₀ : 0 ≤ K₀) (hQ : 0 < Q)
    (hcount : ∀ (C : rayClassGroupCorrect K q) (N : ℕ), 1 ≤ N →
      ‖(classCount K q C N : ℂ) - (c : ℂ) * ((N : ℝ) : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / Q) + 1)) :
    Tendsto (fun T : ℕ => Pchi K (fun I => (χ (rayClassOfIdeal K q I) : ℂ)) T)
      atTop (nhds (LK K (fun I => (χ (rayClassOfIdeal K q I) : ℂ)))) := by
  obtain ⟨L, hL⟩ := tendsto_Pchi_of_class_count_bound K q χ hχ c K₀ Q hK₀ hQ hcount
  exact LK_spec K _ ⟨L, hL⟩

/-! ## 五、公理检查 -/

#print axioms tendsto_of_summable_integral
#print axioms tendsto_tail_integral_of_class_error
#print axioms tendsto_Pchi_of_partial_sum_bound
#print axioms LK_is_true_limit_of_partial_sum_bound
#print axioms idealPartialSum_eq_sum_classCount
#print axioms idealPartialSum_bound_of_class_count
#print axioms tendsto_Pchi_of_class_count_bound
#print axioms LK_is_true_limit_of_class_count_bound

end RayClassHeckeMoment
