import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.Lemma21Gp
import RayClassHeckeMoment.ModuleGD

/-! # `Translated`：平移圆盘的格点计数（引理 2.1）与 `s = 2` 的绝对收敛 -/
open Ideal NumberField
open MeasureTheory intervalIntegral
open MeasureTheory Pointwise
open NumberField Ideal
open scoped BigOperators
open scoped InnerProductSpace
open scoped Interval BigOperators


/-
# 平移圆盘的格点计数（论文引理 2.1）与 `s = 2` 的绝对收敛

工程已有的 `lattice_count_bound` 把「格点在以 `0` 为心的圆盘里」的计数误差
证成了 `O(R/√covol + 1)`。论文引理 2.1 实际要数的是

```
#{α ∈ 1 + 𝔮𝔟⁻¹ : |α|² ≤ x/N𝔟}
```

即 `α = 1 + x`（`x ∈ Λ = 𝔮𝔟⁻¹`）落在以 `−1` 为心的圆盘里。本文件补上平移这一层，
并给出两种路线。

## 路线 A（夹逼，已证 `translated_lattice_count`）

记 `f(A) = #{x ∈ L : ‖x‖ ≤ A}`，由三角不等式
`#{x∈L : ‖v+x‖≤R} ≤ f(R+‖v‖)`，且 `R ≥ ‖v‖` 时 `f(R−‖v‖) ≤ #{x∈L : ‖v+x‖≤R}`。
把 `lattice_count_bound` 用在 `R±‖v‖` 上，`R` 的系数吸收进 `1/√covol`，
常数项吸收进 `C`，得到 `C·(R+1)/√covol + C` 的形式

```
|#{x ∈ L : ‖v + x‖ ≤ R} − vol(B(0,R))/covol L| ≤ C·(R+1)/√covol L + C。
```

这里 `C` **不依赖 `R`**（陈述中 `∃ C` 在 `∀ R` 之前，比 `∀ R, ∃ C` 更强），
但可以依赖 `L` 与 `v`。

## 路线 B（尖锐计数 + 统一常数，已证 `lattice_count_bound_shifted_of_diameter`）

路线 A 的常数在协体积很小时会含 `1/cov`（来自 `±‖v‖` 的球半径差），
对论文不够——引理 2.1 要求常数只依赖数域 `K`。路线 B 改用覆盖论证
**直接数以 `c` 为心的圆盘**：用格的基本域 `F`（直径 `d = ∑‖bᵢ‖`）作平移并集，

```
#(L ∩ B(c,R))·covol L ≤ vol(B(c,R+d))，  vol(B(c,R−d)) ≤ #(L ∩ B(c,R))·covol L，
```

两个球的体积与圆心无关，于是得到与同心情形**完全相同**的尖锐误差

```
|#(L ∩ B(c,R)) − vol(B(0,R))/covol L| ≤ vol₁·(2Rd + 5d²)/covol L，
```

平移量 `c` 完全不出现在常数里。接上 `hdiam` 假设（`d² ≤ C₀·covol L`）就得到
常数只依赖 `C₀` 与单位球体积的统一误差界（`lattice_count_bound_shifted_of_diameter`），
其论文形状版本是 `lattice_count_bound_shifted_of_diameter_paper_shape`。

## `s = 2` 的绝对收敛与局部 Euler 因子

论文 §6 要的 Euler 乘积需要 Mathlib 没有的 `dedekindZeta` Euler 乘积。
本文件证了它的两半前提：

* `summable_normFiber_inv_sq`：按范数分层的平方倒数级数绝对收敛；
* `summable_ideal_inv_absNorm_sq`：`Σ_{𝔞≠0} 1/(N𝔞)²` 绝对收敛；
* `hasSum_geometric_eulerFactor`：单个素理想的局部因子展开
  `(1 − 1/N𝔭²)⁻¹ = Σ_{k≥0}(1/N𝔭²)^k`。

全程没有 `sorry`、`admit` 或自定义公理。
-/


namespace RayClassHeckeMoment

variable {M : ℝ → ℝ} {lam C : ℝ}

section AbelCore

/-- **抽象 Abel 求和（引理 2.3 的分析内核）**。

设 `M : ℝ → ℝ` 可测，且对 `t ≥ 1` 有 `|M t − λ·t| ≤ C·√t`。
则存在常数 `κ`（= 论文的 `κ_K`），使对一切 `x ≥ 1`

```
|M(x)/x + ∫₁ˣ M(t)/t² dt − (λ·log x + κ)| ≤ 3C/√x.
```

左端恰好是 `H_K` 的 Abel 求和表达式；被积函数 `M/t²` 的瑕积分用
`∫₁ˣ = ∫₁^∞ − ∫_x^∞` 处理，两条尾巴分别给出 `C/√x` 和 `2C/√x`。

注：`C ≥ 0` 不必列为假设——取 `t = 1` 就知道它自动成立。 -/
theorem harmonic_asymptotic
    (hmeas : Measurable M)
    (hM : ∀ t : ℝ, 1 ≤ t → |M t - lam * t| ≤ C * Real.sqrt t) :
    ∃ κ : ℝ, ∀ x : ℝ, 1 ≤ x →
      |M x / x + (∫ t in (1 : ℝ)..x, M t / t ^ 2) - (lam * Real.log x + κ)|
        ≤ 3 * C / Real.sqrt x := by
  classical
  -- 误差函数 `E = M − λ·id` 与它的加权 `g = E/t²`
  set E : ℝ → ℝ := fun t => M t - lam * t with hEdef
  set g : ℝ → ℝ := fun t => E t / t ^ 2 with hgdef
  have hEeq : ∀ t : ℝ, E t = M t - lam * t := fun t => by rw [hEdef]
  have hgeq : ∀ t : ℝ, g t = E t / t ^ 2 := fun t => by rw [hgdef]
  have hEmeas : Measurable E := by
    have : E = fun t : ℝ => M t - lam * t := by rw [hEdef]
    rw [this]
    exact hmeas.sub (measurable_const.mul measurable_id)
  have hgmeas : Measurable g := by
    have : g = fun t : ℝ => E t / t ^ 2 := by rw [hgdef]
    rw [this]
    exact hEmeas.div (measurable_id.pow_const 2)
  -- 1. 逐点界：`|g t| ≤ C·t^{-3/2}`
  have hgbound : ∀ t : ℝ, 1 ≤ t → |g t| ≤ C * t ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hEt : |E t| ≤ C * Real.sqrt t := hM t ht
    have ht2 : (0 : ℝ) < t ^ 2 := by positivity
    have h1 : |g t| = |E t| / t ^ 2 := by
      rw [hgeq, abs_div, abs_of_pos ht2]
    have h2 : |E t| / t ^ 2 ≤ C * Real.sqrt t / t ^ 2 :=
      div_le_div_of_nonneg_right hEt ht2.le
    have h3 : C * Real.sqrt t / t ^ 2 = C * t ^ (-(3 / 2) : ℝ) := by
      have hp2 : (t : ℝ) ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
      have hneg : t ^ (-(2 : ℝ)) = ((t : ℝ) ^ 2)⁻¹ := by
        rw [hp2]
        exact Real.rpow_neg ht0.le 2
      have hadd : t ^ ((1 / 2 : ℝ)) * t ^ (-(2 : ℝ)) = t ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_add ht0]
        rw [show (1 : ℝ) / 2 + -(2 : ℝ) = -((3 : ℝ) / 2) by norm_num]
      calc C * Real.sqrt t / t ^ 2
          = C * (t ^ ((1 / 2 : ℝ)) * t ^ (-(2 : ℝ))) := by
              rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← hneg]
              ring
        _ = C * t ^ (-(3 / 2) : ℝ) := by rw [hadd]
    calc |g t| = |E t| / t ^ 2 := h1
      _ ≤ C * Real.sqrt t / t ^ 2 := h2
      _ = C * t ^ (-(3 / 2) : ℝ) := h3
  -- 2. `g` 在 `(1, ∞)` 上可积（由 `t^{-3/2}` 控制）
  have hint : IntegrableOn g (Set.Ioi 1) := by
    have hbase : IntegrableOn (fun t : ℝ => C * t ^ (-(3 / 2) : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul C
    refine hbase.mono' hgmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hgbound t (le_of_lt ht)
  -- 3. `∫₁ˣ M/t² = λ log x + ∫₁ˣ g`（逐点把 `M/t²` 拆成 `λ/t + g`）
  have hsplit : ∀ x : ℝ, 1 ≤ x →
      (∫ t in (1 : ℝ)..x, M t / t ^ 2) = lam * Real.log x + ∫ t in (1 : ℝ)..x, g t := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have hcongr : Set.EqOn (fun t : ℝ => M t / t ^ 2) (fun t : ℝ => lam * t⁻¹ + g t)
        (Set.uIcc (1 : ℝ) x) := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      change M t / t ^ 2 = lam * t⁻¹ + g t
      have ht0 : t ≠ 0 := by
        have h1 : (1 : ℝ) ≤ t := ht.1
        linarith
      rw [hgeq, hEeq]
      field_simp
      ring
    have hInt1 : IntervalIntegrable (fun t : ℝ => lam * t⁻¹) volume (1 : ℝ) x := by
      apply ContinuousOn.intervalIntegrable
      refine continuous_const.continuousOn.mul ?_
      refine ContinuousOn.inv₀ continuousOn_id ?_
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have h1 : (1 : ℝ) ≤ t := ht.1
      linarith
    have hInt2 : IntervalIntegrable g volume (1 : ℝ) x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      exact hint.mono_set (fun t ht => ht.1)
    calc (∫ t in (1 : ℝ)..x, M t / t ^ 2)
        = ∫ t in (1 : ℝ)..x, (lam * t⁻¹ + g t) := intervalIntegral.integral_congr hcongr
      _ = (∫ t in (1 : ℝ)..x, lam * t⁻¹) + ∫ t in (1 : ℝ)..x, g t :=
            intervalIntegral.integral_add hInt1 hInt2
      _ = lam * (∫ t in (1 : ℝ)..x, t⁻¹) + ∫ t in (1 : ℝ)..x, g t := by
            rw [intervalIntegral.integral_const_mul]
      _ = lam * Real.log x + ∫ t in (1 : ℝ)..x, g t := by
            rw [integral_inv_of_pos one_pos hxpos, div_one]
  -- 4. `M x / x = λ + E x / x`
  have hMx : ∀ x : ℝ, x ≠ 0 → M x / x = lam + E x / x := by
    intro x hx0
    rw [hEeq]
    field_simp
    ring
  -- 5. 尾部：`|∫_x^∞ g| ≤ 2C/√x`
  have htail : ∀ x : ℝ, 1 ≤ x → |∫ t in Set.Ioi x, g t| ≤ 2 * C / Real.sqrt x := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have hgtail : IntegrableOn g (Set.Ioi x) :=
      hint.mono_set (fun t ht => lt_of_le_of_lt hx ht)
    have hdom : IntegrableOn (fun t : ℝ => C * t ^ (-(3 / 2) : ℝ)) (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hxpos).const_mul C
    calc |∫ t in Set.Ioi x, g t|
        ≤ ∫ t in Set.Ioi x, ‖g t‖ :=
            MeasureTheory.norm_integral_le_integral_norm (f := g)
      _ ≤ ∫ t in Set.Ioi x, C * t ^ (-(3 / 2) : ℝ) := by
            refine integral_mono_ae hgtail.norm hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [Real.norm_eq_abs]
            exact hgbound t (by have h1 : x < t := ht; linarith)
      _ = C * (∫ t in Set.Ioi x, t ^ (-(3 / 2) : ℝ)) := integral_const_mul C _
      _ = C * (2 * x ^ (-(1 / 2) : ℝ)) := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) hxpos]
            rw [show (-(3 / 2) : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
            field_simp
      _ = 2 * C / Real.sqrt x := by
            have hroot : x ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt x := by
              rw [Real.rpow_neg (le_of_lt hxpos), ← Real.sqrt_eq_rpow, one_div]
            rw [hroot]
            ring
  -- 6. 首项：`|E x / x| ≤ C/√x`
  have hhead : ∀ x : ℝ, 1 ≤ x → |E x / x| ≤ C / Real.sqrt x := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have h1 : |E x / x| = |E x| / x := by
      rw [abs_div, abs_of_pos hxpos]
    have h2 : |E x| / x ≤ C * Real.sqrt x / x :=
      div_le_div_of_nonneg_right (hM x hx) (le_of_lt hxpos)
    have h3 : C * Real.sqrt x / x = C / Real.sqrt x := by
      have hs : Real.sqrt x * Real.sqrt x = x := by
        rw [← sq]
        exact Real.sq_sqrt (le_of_lt hxpos)
      calc C * Real.sqrt x / x = C * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by
              rw [hs]
        _ = C / Real.sqrt x := by field_simp
    calc |E x / x| = |E x| / x := h1
      _ ≤ C * Real.sqrt x / x := h2
      _ = C / Real.sqrt x := h3
  -- 7. 拼装：κ = λ + ∫₁^∞ g
  refine ⟨lam + ∫ t in Set.Ioi 1, g t, ?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith
  -- 关键恒等式：`H(x) − λ log x − κ = E(x)/x − ∫_x^∞ g`
  have hidentity :
      M x / x + (∫ t in (1 : ℝ)..x, M t / t ^ 2) - (lam * Real.log x + (lam + ∫ t in Set.Ioi 1, g t))
        = E x / x - ∫ t in Set.Ioi x, g t := by
    rw [hsplit x hx]
    have hgsplit : (∫ t in (1 : ℝ)..x, g t) = (∫ t in Set.Ioi 1, g t) - ∫ t in Set.Ioi x, g t :=
      (intervalIntegral.integral_Ioi_sub_Ioi hint hx).symm
    rw [hgsplit, hMx x (ne_of_gt hxpos)]
    ring
  rw [hidentity]
  have htri : |E x / x - ∫ t in Set.Ioi x, g t|
      ≤ |E x / x| + |∫ t in Set.Ioi x, g t| := by
    rw [sub_eq_add_neg, ← abs_neg (∫ t in Set.Ioi x, g t)]
    exact abs_add_le _ _
  calc |E x / x - ∫ t in Set.Ioi x, g t|
      ≤ |E x / x| + |∫ t in Set.Ioi x, g t| := htri
    _ ≤ C / Real.sqrt x + 2 * C / Real.sqrt x := add_le_add (hhead x hx) (htail x hx)
    _ = 3 * C / Real.sqrt x := by ring

/-- **抽象 Abel 求和（`Real.rpow` 写法）**：假设与结论都用 `x^{1/2}` / `x^{-1/2}`。

这是 `harmonic_asymptotic` 的改写版，方便下游接到「误差 `O(t^{1/2})`」形式的
计数结论上。 -/
theorem harmonic_asymptotic_rpow
    (hmeas : Measurable M)
    (hM : ∀ t : ℝ, 1 ≤ t → |M t - lam * t| ≤ C * t ^ (1 / 2 : ℝ)) :
    ∃ κ : ℝ, ∀ x : ℝ, 1 ≤ x →
      |M x / x + (∫ t in (1 : ℝ)..x, M t / t ^ 2) - (lam * Real.log x + κ)|
        ≤ 3 * C * x ^ (-(1 / 2) : ℝ) := by
  have hM' : ∀ t : ℝ, 1 ≤ t → |M t - lam * t| ≤ C * Real.sqrt t := by
    intro t ht
    rw [Real.sqrt_eq_rpow]
    exact hM t ht
  obtain ⟨κ, hκ⟩ := harmonic_asymptotic (M := M) (lam := lam) (C := C) hmeas hM'
  refine ⟨κ, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hroot : x ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt x := by
    rw [Real.rpow_neg (le_of_lt hxpos), ← Real.sqrt_eq_rpow, one_div]
  have hconv : 3 * C * x ^ (-(1 / 2) : ℝ) = 3 * C / Real.sqrt x := by
    rw [hroot]
    ring
  rw [hconv]
  exact hκ x hx

end AbelCore


/-! ## 二、把 `H_𝔮` 写成 Abel 形式（离散侧的精确恒等式）

这一节把 `H_𝔮(T)` 与「按范数计数的阶梯函数」用一次 **精确的 Abel 求和** 连起来：

```
H_𝔮(T) = C(T)/T + ∫₁^T C(t)/t² dt,        C(t) = #{𝔞 ≠ 0 : N𝔞 ≤ t}.
```

推导（对 `T` 归纳）：`C` 在 `[n, n+1)` 上恒等于 `C(n)`，所以
`∫_n^{n+1} C/t² = C(n)·(1/n − 1/(n+1))`；再把 `H_𝔮(T+1) − H_𝔮(T)`
与 `C(T+1) − C(T)` 各自对应起来（后者是范数为 `T+1` 的理想个数），
两步的常数项正好抵消。 -/

section AbelHq

variable (K : Type*) [Field K] [NumberField K]

/-- **按范数计数的阶梯函数**：`C(t) = #{𝔞 ≠ 0 : N𝔞 ≤ t}`（`t` 为实数截断）。

用 `⌊t⌋₊` 截断，于是 `C` 在 `[n, n+1)` 上是常数 `C(n)`——
这正是 Abel 求和里「分段常数」的形状。 -/
noncomputable def countStep (t : ℝ) : ℝ := ((idealsUpTo K ⌊t⌋₊).card : ℝ)

/-- 整数点上的值就是 `idealsUpTo` 的基数。 -/
theorem countStep_natCast (n : ℕ) :
    countStep K (n : ℝ) = ((idealsUpTo K n).card : ℝ) := by
  unfold countStep
  rw [Nat.floor_natCast]

/-- `C` 单调（`idealsUpTo` 对截断点单调，`⌊·⌋₊` 也单调）。 -/
theorem countStep_mono : Monotone (countStep K) := by
  intro s t hst
  unfold countStep
  have hf : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  have hc : (idealsUpTo K ⌊s⌋₊).card ≤ (idealsUpTo K ⌊t⌋₊).card :=
    Finset.card_le_card (idealsUpTo_mono K hf)
  exact_mod_cast hc

/-- `C` 可测（单调函数）。这是对它做 Lebesgue 积分的前提。 -/
theorem measurable_countStep : Measurable (countStep K) :=
  (countStep_mono K).measurable

/-- **截断点加一的拆分**：`idealsUpTo (n+1) = idealsUpTo n ∪ {N𝔞 = n+1}`。 -/
theorem idealsUpTo_succ (n : ℕ) :
    idealsUpTo K (n + 1) = idealsUpTo K n ∪ normFiber K (n + 1) := by
  ext I
  rw [Finset.mem_union, mem_idealsUpTo, mem_idealsUpTo, mem_normFiber]
  constructor
  · rintro ⟨hne, hle⟩
    rcases eq_or_lt_of_le hle with h | h
    · exact Or.inr ⟨hne, h⟩
    · exact Or.inl ⟨hne, by omega⟩
  · rintro (⟨hne, hle⟩ | ⟨hne, heq⟩)
    · exact ⟨hne, by omega⟩
    · exact ⟨hne, by omega⟩

/-- 上述拆分的两部分互不相交（一边 `N𝔞 ≤ n`，一边 `N𝔞 = n+1`）。 -/
theorem disjoint_idealsUpTo_normFiber (n : ℕ) :
    Disjoint (idealsUpTo K n) (normFiber K (n + 1)) := by
  rw [Finset.disjoint_left]
  intro I hI hI'
  rw [mem_idealsUpTo] at hI
  rw [mem_normFiber] at hI'
  omega

/-- **`C(n+1) = C(n) + #{N𝔞 = n+1}`**：计数函数在整数点的增量。 -/
theorem countStep_natCast_succ (n : ℕ) :
    countStep K ((n + 1 : ℕ) : ℝ) =
      countStep K (n : ℝ) + ((normFiber K (n + 1)).card : ℝ) := by
  rw [countStep_natCast, countStep_natCast, idealsUpTo_succ K n,
    Finset.card_union_of_disjoint (disjoint_idealsUpTo_normFiber K n)]
  push_cast
  ring

/-- **`H_𝔮(n+1) = H_𝔮(n) + #{N𝔞 = n+1}/(n+1)`**：调和和的增量。 -/
theorem Hq_succ (n : ℕ) :
    Hq K (n + 1) =
      Hq K n + ((normFiber K (n + 1)).card : ℝ) * (1 / ((n : ℝ) + 1)) := by
  rw [Hq_eq_sum_normFiber K (n + 1), Finset.sum_range_succ,
    ← Hq_eq_sum_normFiber K n]

/-- **`H_𝔮(1) = C(1)`**：范数不超过 1 的非零理想范数都是 1，所以和就是个数。 -/
theorem Hq_one : Hq K 1 = ((idealsUpTo K 1).card : ℝ) := by
  rw [Hq]
  have h1 : ∀ I ∈ idealsUpTo K 1, (1 : ℝ) / (Ideal.absNorm I : ℝ) = 1 := by
    intro I hI
    rw [mem_idealsUpTo] at hI
    have hpos : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero K hI.1)
    have hle : Ideal.absNorm I ≤ 1 := hI.2
    have heq : Ideal.absNorm I = 1 := by omega
    rw [heq]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## 三、单位区间上的积分：`∫_n^{n+1} C/t² = C(n)·(1/n − 1/(n+1))` -/

/-- **只在内部 `(a,b)` 上相等就能推出区间积分相等**（`a ≤ b`）。

端点上的差别不影响 Lebesgue 积分。 -/
theorem intervalIntegral_integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioo a b, f t = g t) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  rw [MeasureTheory.ae_iff]
  have hsub : {t : ℝ | ¬(t ∈ Ι a b → f t = g t)} ⊆ {b} := by
    intro t ht
    rw [Set.mem_singleton_iff]
    have ht1 : t ∈ Ι a b := by
      by_contra h'
      exact ht (fun hmem => absurd hmem h')
    have ht2 : f t ≠ g t := by
      intro heq
      exact ht (fun _ => heq)
    by_contra hne
    have hmem : t ∈ Set.Ioc a b := by
      have h' := ht1
      rwa [Set.uIoc_of_le hab] at h'
    exact ht2 (h t ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩)
  exact measure_mono_null hsub (measure_singleton b)

/-- `countStep/t²` 在任意正左端点的区间上可积（有界可测）。 -/
theorem intervalIntegrable_countStep_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => countStep K t / t ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hCb0 : 0 ≤ countStep K b := by
    unfold countStep
    positivity
  refine Integrable.mono' (integrable_const (countStep K b / a ^ 2)) ?_ ?_
  · exact ((measurable_countStep K).div (measurable_id.pow_const 2)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := lt_trans ha ht.1
    have ht2 : 0 < t ^ 2 := by positivity
    have hCt0 : 0 ≤ countStep K t := by
      unfold countStep
      positivity
    have hCt : countStep K t ≤ countStep K b := (countStep_mono K) ht.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht2, abs_of_nonneg hCt0]
    have h1 : countStep K t / t ^ 2 ≤ countStep K b / t ^ 2 :=
      div_le_div_of_nonneg_right hCt ht2.le
    have h2 : countStep K b / t ^ 2 ≤ countStep K b / a ^ 2 := by
      apply div_le_div_of_nonneg_left hCb0
      · positivity
      · nlinarith [ht.1, ha]
    linarith

/-- **单位区间上的积分**：`C` 在 `[n, n+1)` 上等于 `C(n)`，所以

```
∫_n^{n+1} C(t)/t² dt = C(n)·(1/n − 1/(n+1)).
```
-/
theorem integral_countStep_div_sq_unit (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (n : ℝ)..((n : ℝ) + 1), countStep K t / t ^ 2)
      = countStep K (n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  -- 第一步：在内部把 `C(t)` 换成常数 `C(n)`
  have hstep : (∫ t in (n : ℝ)..((n : ℝ) + 1), countStep K t / t ^ 2)
      = ∫ t in (n : ℝ)..((n : ℝ) + 1), countStep K (n : ℝ) / t ^ 2 := by
    apply intervalIntegral_integral_congr_Ioo hnle
    intro t ht
    have hfloor : ⌊t⌋₊ = n := Nat.floor_eq_on_Ico n t ⟨le_of_lt ht.1, ht.2⟩
    unfold countStep
    rw [hfloor, Nat.floor_natCast]
  rw [hstep]
  -- 第二步：常数提出
  have hconst : (∫ t in (n : ℝ)..((n : ℝ) + 1), countStep K (n : ℝ) / t ^ 2)
      = countStep K (n : ℝ) * ∫ t in (n : ℝ)..((n : ℝ) + 1), (t ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [div_eq_mul_inv]
  rw [hconst]
  -- 第三步：`(t²)⁻¹ = t^{-2}`，再用 `integral_rpow`
  have hpow : (∫ t in (n : ℝ)..((n : ℝ) + 1), (t ^ 2)⁻¹)
      = ∫ t in (n : ℝ)..((n : ℝ) + 1), t ^ (-(2 : ℝ)) := by
    apply intervalIntegral_integral_congr_Ioo hnle
    intro t ht
    have htpos : 0 < t := lt_trans hnpos ht.1
    have hp : (t : ℝ) ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    rw [hp]
    exact (Real.rpow_neg (le_of_lt htpos) 2).symm
  rw [hpow]
  have hzero : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n : ℝ) + 1) := by
    rw [Set.uIcc_of_le hnle]
    rintro ⟨h1, _⟩
    linarith
  rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
  -- 第四步：化简 `((n+1)^(-1) − n^(-1))/(-1) = 1/n − 1/(n+1)`
  have hval : ((((n : ℝ) + 1) ^ ((-(2 : ℝ)) + 1) - (n : ℝ) ^ ((-(2 : ℝ)) + 1)) /
        ((-(2 : ℝ)) + 1))
      = 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
    have hneg : ((-(2 : ℝ)) + 1) = -(1 : ℝ) := by norm_num
    rw [hneg]
    have he1 : ((n : ℝ) + 1) ^ (-(1 : ℝ)) = ((n : ℝ) + 1)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_one]
    have he2 : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hnpos), Real.rpow_one]
    rw [he1, he2, div_neg, div_one, one_div, one_div]
    ring
  rw [hval]

/-! ## 四、精确的 Abel 恒等式：`H_𝔮(T) = C(T)/T + ∫₁^T C/t²` -/

/-- **`H_𝔮` 的 Abel 求和恒等式**（离散侧与积分侧的精确等式，对整数 `T ≥ 1`）：

```
H_𝔮(T) = C(T)/T + ∫₁^T C(t)/t² dt.
```

归纳证明。设 `c = #{N𝔞 = n+1}`。由 `Hq_succ`、`countStep_natCast_succ`
和单位区间积分 `∫_n^{n+1} C/t² = C(n)·(1/n − 1/(n+1))`，

`H_𝔮(n+1) − C(n+1)/(n+1) = H_𝔮(n) − C(n)/n + c/(n+1) − c/(n+1)`，

右边正好是归纳假设的形式，主项系数在 `1/(n+1) + 1/(n(n+1)) = 1/n` 处对齐。 -/
theorem Hq_abel_eq (T : ℕ) (hT : 1 ≤ T) :
    Hq K T = countStep K (T : ℝ) / (T : ℝ)
      + ∫ t in (1 : ℝ)..(T : ℝ), countStep K t / t ^ 2 := by
  induction T, hT using Nat.le_induction with
  | base =>
      have hcast : (((1 : ℕ)) : ℝ) = (1 : ℝ) := by norm_num
      rw [Hq_one K, countStep_natCast, hcast, intervalIntegral.integral_same, div_one,
        add_zero]
  | succ n hn ih =>
      push_cast
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hInt1 : IntervalIntegrable (fun t : ℝ => countStep K t / t ^ 2) volume
          (1 : ℝ) (n : ℝ) :=
        intervalIntegrable_countStep_div_sq K zero_lt_one (by exact_mod_cast hn)
      have hInt2 : IntervalIntegrable (fun t : ℝ => countStep K t / t ^ 2) volume
          (n : ℝ) ((n : ℝ) + 1) :=
        intervalIntegrable_countStep_div_sq K hnpos (by linarith)
      have hsplit : (∫ t in (1 : ℝ)..((n : ℝ) + 1), countStep K t / t ^ 2)
          = (∫ t in (1 : ℝ)..(n : ℝ), countStep K t / t ^ 2)
            + ∫ t in (n : ℝ)..((n : ℝ) + 1), countStep K t / t ^ 2 :=
        (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
      have hunit := integral_countStep_div_sq_unit K n hn
      have hc : countStep K ((n : ℝ) + 1) =
          countStep K (n : ℝ) + ((normFiber K (n + 1)).card : ℝ) := by
        have h := countStep_natCast_succ K n
        have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rwa [hcast] at h
      rw [Hq_succ K n, hsplit, hunit, hc, ih]
      have hx0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp
      ring

/-! ## 五、引理 2.3：`H_𝔮` 的逐点误差 `O(x^{-1/2})`（条件版） -/

/-- **引理 2.3（`H_𝔮` 的逐点误差，把理想计数误差作为唯一输入）**。

若阶梯计数函数 `C(t) = #{𝔞 ≠ 0 : N𝔞 ≤ t}` 满足论文的计数误差

```
|C(t) − λ_K·t| ≤ C₀·√t     （t ≥ 1），
```

则存在常数 `κ`（论文的 `κ_K`）与只依赖 `C₀` 的常数 `C`，使对一切 `T ≥ 1`

```
|H_𝔮(T) − (λ_K·log T + κ)| ≤ C/√T.
```

证明：`Hq_abel_eq` 把 `H_𝔮(T)` 精确写成 `C(T)/T + ∫₁^T C/t²`，
再套用抽象 Abel 求和 `harmonic_asymptotic`。

**关于假设 `hcount`**：本定理把逐点计数误差 `|C(t) − λ_K t| ≤ C₀√t` 作为显式假设
（`E(t) = O(√t)`，即论文的计数误差）；这条误差由 `idealCount_error_rate`
无条件给出，见文件末尾的 `lemma_2_3`。 -/
theorem Hq_error_rate_of_counting_error (C₀ : ℝ)
    (hcount : ∀ t : ℝ, 1 ≤ t → |countStep K t - lambdaK K * t| ≤ C₀ * Real.sqrt t) :
    ∃ C κ : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
      |Hq K T - (lambdaK K * Real.log (T : ℝ) + κ)| ≤ C / Real.sqrt (T : ℝ) := by
  obtain ⟨κ, hκ⟩ :=
    harmonic_asymptotic (M := countStep K) (lam := lambdaK K) (C := C₀)
      (measurable_countStep K) hcount
  refine ⟨max (3 * C₀) 1, κ, ?_, ?_⟩
  · have : (0 : ℝ) < 1 := one_pos
    exact lt_of_lt_of_le this (le_max_right _ _)
  · intro T hT
    have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    rw [Hq_abel_eq K T hT]
    calc |countStep K (T : ℝ) / (T : ℝ)
            + (∫ t in (1 : ℝ)..(T : ℝ), countStep K t / t ^ 2)
            - (lambdaK K * Real.log (T : ℝ) + κ)|
        ≤ 3 * C₀ / Real.sqrt (T : ℝ) := hκ (T : ℝ) hT'
      _ ≤ max (3 * C₀) 1 / Real.sqrt (T : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)


/-! ## 五-b、把计数误差接到工程已有的 `idealCount` 上 -/

/-- **`idealCount` 与 `idealsUpTo` 的关系**：`idealCount K t = 1 + #(idealsUpTo K ⌊t⌋₊)`。

`idealCount` 把零理想也算进去（`absNorm 0 = 0`），去掉它就得到非零理想的计数。 -/
theorem idealCount_eq_one_add_card {t : ℝ} (ht : 0 ≤ t) :
    idealCount K t = (idealsUpTo K ⌊t⌋₊).card + 1 := by
  unfold idealCount
  change ({I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ t}).ncard = (idealsUpTo K ⌊t⌋₊).card + 1
  have hfin : ({I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ t}).Finite :=
    finite_setOf_absNorm_le_real K ht
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hset : hfin.toFinset = insert (0 : Ideal (𝓞 K)) (idealsUpTo K ⌊t⌋₊) := by
    ext I
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_insert, mem_idealsUpTo]
    constructor
    · intro hI
      by_cases h0 : I = 0
      · exact Or.inl h0
      · refine Or.inr ⟨h0, ?_⟩
        exact (Nat.le_floor_iff ht).mpr hI
    · rintro (rfl | ⟨_, hle⟩)
      · have h0 : Ideal.absNorm (0 : Ideal (𝓞 K)) = 0 := Ideal.absNorm_eq_zero_iff.mpr rfl
        rw [h0]
        simpa using ht
      · exact le_trans (by exact_mod_cast hle) (Nat.floor_le ht)
  have h0 : (0 : Ideal (𝓞 K)) ∉ idealsUpTo K ⌊t⌋₊ := by
    rw [mem_idealsUpTo]
    simp
  rw [hset, Finset.card_insert_of_notMem h0]

/-- **`countStep` 与 `idealCount` 的关系**：`countStep K t = (idealCount K t : ℝ) − 1`。 -/
theorem countStep_eq_idealCount_sub_one {t : ℝ} (ht : 0 ≤ t) :
    countStep K t = (idealCount K t : ℝ) - 1 := by
  unfold countStep
  have h := idealCount_eq_one_add_card K ht
  rw [h]
  push_cast
  ring

/-- **引理 2.3（用工程的 `idealCount` 陈述计数误差）**。

若理想计数满足论文的逐点误差

```
|#{I : N𝔞 ≤ t} − λ_K·t| ≤ C₀·√t     （t ≥ 1），
```

则 `H_𝔮(T) = λ_K log T + κ_K + O(T^{-1/2})`。 -/
theorem Hq_error_rate_of_idealCount_error (C₀ : ℝ)
    (hcount : ∀ t : ℝ, 1 ≤ t →
      |(idealCount K t : ℝ) - lambdaK K * t| ≤ C₀ * Real.sqrt t) :
    ∃ C κ : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
      |Hq K T - (lambdaK K * Real.log (T : ℝ) + κ)| ≤ C / Real.sqrt (T : ℝ) := by
  -- 把 `idealCount` 的误差转成 `countStep` 的误差（差的常数 1 由 `1 ≤ √t` 吸收）
  have hcount' : ∀ t : ℝ, 1 ≤ t →
      |countStep K t - lambdaK K * t| ≤ (C₀ + 1) * Real.sqrt t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt t := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ht
    have hid : countStep K t = (idealCount K t : ℝ) - 1 :=
      countStep_eq_idealCount_sub_one K ht0
    have htri : |countStep K t - lambdaK K * t|
        ≤ |(idealCount K t : ℝ) - lambdaK K * t| + 1 := by
      rw [hid]
      have : (idealCount K t : ℝ) - 1 - lambdaK K * t
          = ((idealCount K t : ℝ) - lambdaK K * t) + (-1) := by ring
      rw [this]
      calc |((idealCount K t : ℝ) - lambdaK K * t) + (-1)|
          ≤ |(idealCount K t : ℝ) - lambdaK K * t| + |(-1 : ℝ)| := abs_add_le _ _
        _ = |(idealCount K t : ℝ) - lambdaK K * t| + 1 := by norm_num
    refine htri.trans ?_
    have h1 := hcount t ht
    nlinarith [hsqrt1, h1, Real.sqrt_nonneg t]
  exact Hq_error_rate_of_counting_error K (C₀ + 1) hcount'

end AbelHq

/-! ## 六、审计：没有 `sorry`、没有自定义公理 -/

#print axioms harmonic_asymptotic
#print axioms harmonic_asymptotic_rpow
#print axioms measurable_countStep
#print axioms Hq_abel_eq
#print axioms Hq_error_rate_of_counting_error
#print axioms idealCount_eq_one_add_card
#print axioms countStep_eq_idealCount_sub_one
#print axioms Hq_error_rate_of_idealCount_error

/-! ## 七、接口速查：工程已有结论的确切陈述

下面的 `#check` 用来核对本文件所接引理的形状。 -/

#check @Hq
#check @idealCount
#check @lattice_count_bound
#check @ModuleDOnPaper.lemma_2_4
#check @lemma_2_1

-- 本文件新证的主要结论：
#check @harmonic_asymptotic
#check @Hq_abel_eq
#check @Hq_error_rate_of_counting_error
#check @Hq_error_rate_of_idealCount_error

end RayClassHeckeMoment

/-
# 引理 2.3 的无条件版本

`idealCount_error_rate` 给出了理想计数的逐点误差 `E(t) = O(√t)`；
`Hq_error_rate_of_idealCount_error` 把它变成 `H_K` 的 `O(1/√T)`。
两者接起来得到**无条件的**引理 2.3（论文第 265–274 行）。
-/

namespace RayClassHeckeMoment

/-! ## 一、把 `lattice_count_bound` 的直径假设无条件化

对固定的格，`exists_basis_of_isZLattice` 给出呈现它的 `ℝ`-基，
把 `C₀` 取成 `(∑‖bᵢ‖)² / covol L` 即可满足 `hdiam`。 -/
section Uncond

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **无条件的格点计数误差界**（对固定的格）。

去掉 `lattice_count_bound` 的 `hdiam` 假设：对固定的 `L`，
`C₀ = (∑‖bᵢ‖)²/covol L` 自动满足直径界，于是存在常数 `C > 0` 使

```
|#(L ∩ B(0,R)) − vol(B(0,R))/covol L| ≤ C·(R/√covol L + 1)
```

对一切 `R ≥ 0` 成立。`C` 依赖 `L`（通过 `C₀`），但不依赖 `R`。 -/
theorem exists_lattice_count_bound_uncond
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      |({x : E | x ∈ L ∧ ‖x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
        ≤ C * (R / Real.sqrt (ZLattice.covolume L volume) + 1) := by
  obtain ⟨b, hb⟩ := exists_basis_of_isZLattice L hfin
  have hcovpos : 0 < ZLattice.covolume L volume :=
    ZLattice.covolume_pos (μ := (volume : Measure E)) L
  have hC₀nonneg : 0 ≤ (∑ i, ‖b i‖) ^ 2 / ZLattice.covolume L volume := by positivity
  refine lattice_count_bound hfin L ((∑ i, ‖b i‖) ^ 2 / ZLattice.covolume L volume)
    hC₀nonneg ⟨b, hb, ?_⟩
  rw [div_mul_cancel₀ _ (ne_of_gt hcovpos)]

end Uncond

/-! ## 二、夹逼：平移圆盘与同心圆盘

下面把「以 `−v` 为心」的计数夹在「以 `0` 为心、半径 `R ± ‖v‖`」的两个计数之间。 -/
section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E]

/-- **上夹逼**：`‖v+x‖ ≤ R` 推出 `‖x‖ ≤ R + ‖v‖`。 -/
theorem shifted_count_le_upper
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : E) (R : ℝ) :
    ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
      ≤ ({x : E | x ∈ L ∧ ‖x‖ ≤ R + ‖v‖}.ncard : ℝ) := by
  have hsub : {x : E | x ∈ L ∧ ‖v + x‖ ≤ R} ⊆ {x : E | x ∈ L ∧ ‖x‖ ≤ R + ‖v‖} := by
    intro x hx
    obtain ⟨hxL, hxR⟩ := hx
    refine ⟨hxL, ?_⟩
    have hx' : x = (v + x) - v := by abel
    rw [hx']
    calc ‖(v + x) - v‖ ≤ ‖v + x‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ R + ‖v‖ := by linarith
  exact_mod_cast Set.ncard_le_ncard hsub (finite_lattice_inter_closedBall L hfin (R + ‖v‖))

/-- **下夹逼**（`R ≥ ‖v‖` 时）：`‖x‖ ≤ R − ‖v‖` 推出 `‖v+x‖ ≤ R`。 -/
theorem shifted_count_ge_lower
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : E) {R : ℝ} :
    ({x : E | x ∈ L ∧ ‖x‖ ≤ R - ‖v‖}.ncard : ℝ)
      ≤ ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) := by
  have hsub : {x : E | x ∈ L ∧ ‖x‖ ≤ R - ‖v‖} ⊆ {x : E | x ∈ L ∧ ‖v + x‖ ≤ R} := by
    intro x hx
    obtain ⟨hxL, hxr⟩ := hx
    refine ⟨hxL, ?_⟩
    calc ‖v + x‖ ≤ ‖v‖ + ‖x‖ := norm_add_le _ _
      _ ≤ ‖v‖ + (R - ‖v‖) := by linarith
      _ = R := by ring
  have hfinBig : Set.Finite {x : E | x ∈ L ∧ ‖v + x‖ ≤ R} :=
    (finite_lattice_inter_closedBall L hfin (R + ‖v‖)).subset (by
      intro x hx
      obtain ⟨hxL, hxR⟩ := hx
      refine ⟨hxL, ?_⟩
      have hx' : x = (v + x) - v := by abel
      rw [hx']
      calc ‖(v + x) - v‖ ≤ ‖v + x‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ R + ‖v‖ := by linarith)
  exact_mod_cast Set.ncard_le_ncard hsub hfinBig

end Squeeze

/-! ## 三、纯实数代数：把中间界压成 `C·(R+1)/√cov + C`

这一节把主证明里的常数整理单独抽出来，避免主证明的项太大。
记 `s = √cov`，则 `s² = cov`，中间界是

```
2C₁·((R+rv)/s + 1) + vol₁·(2R·rv + rv²)/cov + vol₁·rv²/cov
```

取 `C = 2C₁ + 2C₁·(rv/s) + 2vol₁·(rv/s) + 2vol₁·rv²/cov + 1` 即可把它压成
`C·(R+1)/s + C`：`R` 的系数逐项比较，常数项被 `C` 直接吸收。 -/

/-- **平移误差的常数整理**（纯实数不等式）。 -/
theorem shift_count_arith
    (C₁ v1 cov sc rv R : ℝ)
    (hC₁ : 0 < C₁) (hv1 : 0 ≤ v1) (hcov : 0 < cov) (hscpos : 0 < sc)
    (hsc2 : sc ^ 2 = cov) (hrv : 0 ≤ rv) (hR : 0 ≤ R) :
    2 * C₁ * ((R + rv) / sc + 1) + v1 * (2 * R * rv + rv ^ 2) / cov + v1 * rv ^ 2 / cov
      ≤ (2 * C₁ + 2 * C₁ * (rv / sc) + 2 * v1 * (rv / sc) + 2 * v1 * rv ^ 2 / cov + 1)
          * (R + 1) / sc
        + (2 * C₁ + 2 * C₁ * (rv / sc) + 2 * v1 * (rv / sc) + 2 * v1 * rv ^ 2 / cov + 1) := by
  set C : ℝ := 2 * C₁ + 2 * C₁ * (rv / sc) + 2 * v1 * (rv / sc) + 2 * v1 * rv ^ 2 / cov + 1
    with hCdef
  have hCnn : 0 ≤ C := by rw [hCdef]; positivity
  have hrvsc : 0 ≤ rv / sc := div_nonneg hrv hscpos.le
  have hRsc : 0 ≤ R / sc := div_nonneg hR hscpos.le
  have h0 : 0 ≤ 2 * C₁ * (rv / sc) := by positivity
  have h1 : 0 ≤ 2 * v1 * rv ^ 2 / cov := by
    apply div_nonneg _ hcov.le
    exact mul_nonneg (by positivity) (sq_nonneg rv)
  have hvn : 0 ≤ 2 * v1 * (rv / sc) := by positivity
  -- 系数比较
  have hcoef1 : 2 * C₁ + 2 * v1 * (rv / sc) ≤ C := by
    rw [hCdef]
    linarith [h0, h1]
  have hcoef2 : 2 * C₁ * (rv / sc) + 2 * C₁ + 2 * v1 * rv ^ 2 / cov ≤ C := by
    rw [hCdef]
    linarith [hvn]
  -- `R` 的一次项
  have hA : 2 * C₁ * R / sc + 2 * v1 * R * rv / cov ≤ C * (R / sc) := by
    have hEq : (2 * C₁ + 2 * v1 * (rv / sc)) * (R / sc)
        = 2 * C₁ * R / sc + 2 * v1 * R * rv / cov := by
      field_simp
      rw [← hsc2]
      ring
    calc 2 * C₁ * R / sc + 2 * v1 * R * rv / cov
        = (2 * C₁ + 2 * v1 * (rv / sc)) * (R / sc) := hEq.symm
      _ ≤ C * (R / sc) := mul_le_mul_of_nonneg_right hcoef1 hRsc
  -- 常数项
  have hB : 2 * C₁ * (rv / sc) + 2 * C₁ + 2 * v1 * rv ^ 2 / cov ≤ C := hcoef2
  -- 左边拆开
  have hsplit : 2 * C₁ * ((R + rv) / sc + 1) + v1 * (2 * R * rv + rv ^ 2) / cov
        + v1 * rv ^ 2 / cov
      = (2 * C₁ * R / sc + 2 * v1 * R * rv / cov)
        + (2 * C₁ * (rv / sc) + 2 * C₁ + 2 * v1 * rv ^ 2 / cov) := by
    field_simp
    rw [← hsc2]
    ring
  have hRle : C * (R / sc) ≤ C * ((R + 1) / sc) := by
    apply mul_le_mul_of_nonneg_left _ hCnn
    apply div_le_div_of_nonneg_right (by linarith) hscpos.le
  calc 2 * C₁ * ((R + rv) / sc + 1) + v1 * (2 * R * rv + rv ^ 2) / cov + v1 * rv ^ 2 / cov
      = (2 * C₁ * R / sc + 2 * v1 * R * rv / cov)
        + (2 * C₁ * (rv / sc) + 2 * C₁ + 2 * v1 * rv ^ 2 / cov) := hsplit
    _ ≤ C * (R / sc) + C := by linarith [hA, hB]
    _ ≤ C * ((R + 1) / sc) + C := by linarith [hRle]
    _ = C * (R + 1) / sc + C := by ring

/-! ## 四、平移版的主定理（夹逼路线）

把第二节的夹逼与第一节的计数误差界拼起来。核心估计（对本节记号）：

```
2C₁·((R+‖v‖)/√cov + 1) + vol₁·(2R‖v‖ + ‖v‖²)/cov + vol₁·‖v‖²/cov
```

再把它压成 `C·(R+1)/√cov + C`。 -/
section Translated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **平移圆盘计数的统一误差界**（对固定的格 `L` 与平移量 `v`）。

存在 `C > 0`，使对一切 `R ≥ 0`，

```
|#{x ∈ L : ‖v + x‖ ≤ R} − vol(B(0,R))/covol L| ≤ C·(R+1)/√covol L + C。
```

`C` 依赖 `L` 与 `v`（通过 `‖v‖`、`covol L`、单位球体积和 `L` 的计数常数），
**不依赖 `R`**。 -/
theorem lattice_count_bound_shifted
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (v : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      |({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
        ≤ C * (R + 1) / Real.sqrt (ZLattice.covolume L volume) + C := by
  classical
  obtain ⟨C₁, hC₁pos, hC₁⟩ := exists_lattice_count_bound_uncond (E := E) hfin L
  set cov : ℝ := ZLattice.covolume L volume with hcovdef
  have hcovpos : 0 < cov := ZLattice.covolume_pos (μ := (volume : Measure E)) L
  set sc : ℝ := Real.sqrt cov with hscdef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hcovpos
  have hsc2 : sc ^ 2 = cov := Real.sq_sqrt hcovpos.le
  set v1 : ℝ := volume.real (Metric.ball (0 : E) 1) with hv1def
  have hv1pos : 0 < v1 := volume_ball_one_pos
  set rv : ℝ := ‖v‖ with hrvdef
  have hrvnn : 0 ≤ rv := norm_nonneg v
  haveI : Nontrivial E := nontrivial_of_finrank_two hfin
  -- 基本计数误差（不含平移与 `ncard` 类型转换）
  have hbase : ∀ A : ℝ, 0 ≤ A →
      |(({x : E | x ∈ L ∧ ‖x‖ ≤ A}.ncard : ℝ) - v1 * A ^ 2 / cov)|
        ≤ C₁ * (A / sc + 1) := by
    intro A hA
    have h := hC₁ A hA
    rw [volume_real_ballG A hA hfin] at h
    have heq : A ^ 2 * v1 / cov = v1 * A ^ 2 / cov := by ring
    rwa [heq] at h
  -- 归一化常数
  have hC : 0 < 2 * C₁ + 2 * C₁ * (rv / sc) + 2 * v1 * (rv / sc) + 2 * v1 * rv ^ 2 / cov + 1 := by
    positivity
  refine ⟨2 * C₁ + 2 * C₁ * (rv / sc) + 2 * v1 * (rv / sc) + 2 * v1 * rv ^ 2 / cov + 1, hC,
    fun R hR => ?_⟩
  -- 记号：`N` 是平移计数，`fA`、`fB` 是两个同心计数
  -- 先在 `v1·R²/cov` 的形式下证明，最后再改写回 `vol(B(0,R))/cov`
  have hvolR : volume.real (Metric.ball (0 : E) R) = R ^ 2 * v1 := by
    rw [volume_real_ballG R hR hfin]
  -- 上夹逼
  have hUpCount : ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
      ≤ ({x : E | x ∈ L ∧ ‖x‖ ≤ R + rv}.ncard : ℝ) := by
    rw [hrvdef]
    exact shifted_count_le_upper hfin L v R
  -- 核对：上界那一项的半径非负
  have hA : 0 ≤ R + rv := by linarith
  -- 上侧估计
  have hupper : ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) - v1 * R ^ 2 / cov
      ≤ C₁ * ((R + rv) / sc + 1) + v1 * (2 * R * rv + rv ^ 2) / cov := by
    have hbaseA := (abs_le.mp (hbase (R + rv) hA)).2
    have hEq : v1 * (R + rv) ^ 2 / cov - v1 * R ^ 2 / cov
        = v1 * (2 * R * rv + rv ^ 2) / cov := by
      field_simp
      ring
    have h1 : ({x : E | x ∈ L ∧ ‖x‖ ≤ R + rv}.ncard : ℝ) - v1 * R ^ 2 / cov
        = (({x : E | x ∈ L ∧ ‖x‖ ≤ R + rv}.ncard : ℝ) - v1 * (R + rv) ^ 2 / cov)
          + (v1 * (R + rv) ^ 2 / cov - v1 * R ^ 2 / cov) := by ring
    linarith [hUpCount, hbaseA, hEq, h1]
  -- 下侧估计
  have hlower : -( ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) - v1 * R ^ 2 / cov)
      ≤ 2 * C₁ * ((R + rv) / sc + 1) + v1 * (2 * R * rv + rv ^ 2) / cov
        + v1 * rv ^ 2 / cov := by
    rcases le_or_gt rv R with hrvR | hRrv
    · -- `‖v‖ ≤ R`：用下夹逼
      have hB : 0 ≤ R - rv := by linarith
      have hbaseB := (abs_le.mp (hbase (R - rv) hB)).1
      have hLoCount : ({x : E | x ∈ L ∧ ‖x‖ ≤ R - rv}.ncard : ℝ)
          ≤ ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) := by
        rw [hrvdef]
        exact shifted_count_ge_lower hfin L v
      have hEq : v1 * R ^ 2 / cov - v1 * (R - rv) ^ 2 / cov
          = v1 * (2 * R * rv - rv ^ 2) / cov := by
        field_simp
        ring
      have hstep : -C₁ * ((R - rv) / sc + 1) ≤
          ({x : E | x ∈ L ∧ ‖x‖ ≤ R - rv}.ncard : ℝ) - v1 * (R - rv) ^ 2 / cov := by
        linarith [hbaseB]
      have hmono1 : C₁ * ((R - rv) / sc + 1) ≤ C₁ * ((R + rv) / sc + 1) := by
        have hle : (R - rv) / sc + 1 ≤ (R + rv) / sc + 1 := by
          have : (R - rv) / sc ≤ (R + rv) / sc := by
            apply div_le_div_of_nonneg_right _ hscpos.le
            linarith
          linarith
        exact mul_le_mul_of_nonneg_left hle hC₁pos.le
      have hmono2 : v1 * (2 * R * rv - rv ^ 2) / cov ≤ v1 * (2 * R * rv + rv ^ 2) / cov := by
        apply div_le_div_of_nonneg_right _ hcovpos.le
        apply mul_le_mul_of_nonneg_left _ hv1pos.le
        nlinarith [sq_nonneg rv]
      have hmain : v1 * R ^ 2 / cov - ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
          ≤ C₁ * ((R - rv) / sc + 1) + v1 * (2 * R * rv - rv ^ 2) / cov := by
        have h2 : v1 * R ^ 2 / cov - ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
            ≤ v1 * R ^ 2 / cov - ({x : E | x ∈ L ∧ ‖x‖ ≤ R - rv}.ncard : ℝ) := by
          linarith [hLoCount]
        have h3 : v1 * R ^ 2 / cov - ({x : E | x ∈ L ∧ ‖x‖ ≤ R - rv}.ncard : ℝ)
            ≤ C₁ * ((R - rv) / sc + 1) + v1 * (2 * R * rv - rv ^ 2) / cov := by
          linarith [hstep, hEq]
        linarith [h2, h3]
      have hneg : -( ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) - v1 * R ^ 2 / cov)
          = v1 * R ^ 2 / cov - ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) := by ring
      rw [hneg]
      have hdiff : 0 ≤ v1 * rv ^ 2 / cov := by
        apply div_nonneg _ hcovpos.le
        exact mul_nonneg hv1pos.le (sq_nonneg rv)
      have hnonnegC : 0 ≤ C₁ * ((R + rv) / sc + 1) := by
        have h : 0 ≤ (R + rv) / sc := div_nonneg (by linarith) hscpos.le
        exact mul_nonneg hC₁pos.le (by linarith)
      linarith [hmain, hmono1, hmono2, hdiff, hnonnegC]
    · -- `R < ‖v‖`：下界失效，但此时 `R` 有界
      have hRv : R ≤ rv := le_of_lt hRrv
      have hR2 : R ^ 2 ≤ rv ^ 2 := by nlinarith
      have hmain2 : v1 * R ^ 2 / cov ≤ v1 * rv ^ 2 / cov := by
        apply div_le_div_of_nonneg_right _ hcovpos.le
        exact mul_le_mul_of_nonneg_left hR2 hv1pos.le
      have hcnt : (0 : ℝ) ≤ ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) := by
        exact_mod_cast Nat.zero_le _
      have hterm : 0 ≤ 2 * C₁ * ((R + rv) / sc + 1) + v1 * (2 * R * rv + rv ^ 2) / cov := by
        have h1 : 0 ≤ (R + rv) / sc + 1 := by positivity
        have h2 : 0 ≤ v1 * (2 * R * rv + rv ^ 2) / cov := by
          apply div_nonneg _ hcovpos.le
          have : 0 ≤ 2 * R * rv + rv ^ 2 := by nlinarith [sq_nonneg rv]
          exact mul_nonneg hv1pos.le this
        nlinarith [h1, h2, hC₁pos]
      have hN : v1 * R ^ 2 / cov - ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
          ≤ v1 * R ^ 2 / cov := by linarith [hcnt]
      have hneg : -( ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) - v1 * R ^ 2 / cov)
          = v1 * R ^ 2 / cov - ({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) := by ring
      rw [hneg]
      linarith [hN, hmain2, hterm]
  -- 合成绝对值界
  have hMnn1 : 0 ≤ C₁ * ((R + rv) / sc + 1) := by
    have h : 0 ≤ (R + rv) / sc := div_nonneg (by linarith) hscpos.le
    exact mul_nonneg hC₁pos.le (by linarith)
  have hMnn2 : 0 ≤ v1 * rv ^ 2 / cov := by
    apply div_nonneg _ hcovpos.le
    exact mul_nonneg hv1pos.le (sq_nonneg rv)
  have habs : |({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ) - v1 * R ^ 2 / cov|
      ≤ 2 * C₁ * ((R + rv) / sc + 1) + v1 * (2 * R * rv + rv ^ 2) / cov
        + v1 * rv ^ 2 / cov := by
    rw [abs_le]
    constructor
    · linarith [hupper, hMnn1, hMnn2]
    · linarith [hlower]
  -- 常数整理（纯实数不等式，见 `shift_count_arith`）
  have hfinal := shift_count_arith C₁ v1 cov sc rv R hC₁pos hv1pos.le hcovpos hscpos hsc2 hrvnn hR
  -- 组装：把 `vol(B(0,R))` 展开成 `R²·vol₁`
  have hgoal : volume.real (Metric.ball (0 : E) R) / cov = v1 * R ^ 2 / cov := by
    rw [hvolR]
    ring
  rw [hgoal]
  exact le_trans habs hfinal

end Translated

/-! ## 六、统一常数形式的最终表述

`lattice_count_bound_shifted` 对 `R` 一致；把 `R` 放在 `∃ C` 之前的形式是它的
直接推论（更强的统一版本见上）。 -/
section Final

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **平移不改变圆盘格点计数的误差形状**（论文引理 2.1 的平移版本）。

`α − 1` 落在格 `Λ` 里、`α` 在以 `−1` 为心的圆盘里，等价于
`x ∈ Λ`、`‖v + x‖ ≤ R`（`v = −1`）。本定理说明这个计数与
`vol(B(0,R))/covol Λ` 的差仍是 `O(R/√covol + 1)` 的形状。 -/
theorem translated_lattice_count
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : E) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      |(({x ∈ L | ‖v + x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume)|
        ≤ C * (R + 1) / Real.sqrt (ZLattice.covolume L volume) + C := by
  obtain ⟨C, hC, h⟩ := lattice_count_bound_shifted hfin L v
  exact ⟨C, hC, h R hR⟩

/-- **应用中的特例：`v` 是单位向量**（`‖v‖ = 1`，例如论文里的 `v = −1`）。

这正是论文引理 2.1 需要的形状：`α = 1 + x`、`x ∈ Λ`，`α` 在以 `−1` 为心的圆盘里；
平移量 `v = −1` 满足 `‖v‖ = 1`。 -/
theorem translated_lattice_count_unit
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : E) (_hv : ‖v‖ = 1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      |(({x ∈ L | ‖v + x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume)|
        ≤ C * (R + 1) / Real.sqrt (ZLattice.covolume L volume) + C :=
  translated_lattice_count hfin L v R hR

end Final

/-! ## 五、平移圆盘的**尖锐**计数与统一常数

第二节的夹逼路线常数依赖协体积（出现 1/cov 的系数），对论文不够：
引理 2.1 要求误差常数只依赖数域 K，与射线类代表 𝔟、模数 𝔮 无关。

这一节改用**覆盖论证直接数平移圆盘**：以任意点 c 为心的圆盘，
用格的基本域 F（直径 d = ∑‖bᵢ‖）做平移并集，得到与同心情形**完全相同**
的尖锐误差界（平移量不出现在常数里）：

`
|#(L ∩ B(c,R)) − vol(B(0,R))/covol L| ≤ vol₁·(2Rd + 5d²)/covol L。
`

由此接上 hdiam 假设（d² ≤ C₀·covol）就能得到**与 L、c 无关**的常数
C（只依赖 C₀ 与单位球体积），这正是论文引理 2.1 需要的形状。
-/
section ShiftedSharp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)]
  {b : Module.Basis (Fin 2) ℝ E}

set_option linter.unusedSectionVars false in
theorem finite_lattice_inter_shiftSetG (c : E) (R : ℝ) :
    Set.Finite {x : E | x ∈ latticeSetG b ∧ ‖x - c‖ ≤ R} := by
  refine (finite_lattice_inter_ballG (b := b) (R + ‖c‖)).subset ?_
  intro x hx
  obtain ⟨hxL, hxR⟩ := hx
  refine ⟨hxL, ?_⟩
  calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ R + ‖c‖ := by linarith

noncomputable def latticeBallShiftG (c : E) (R : ℝ) : Finset (LatticePtG b) :=
  let h := finite_lattice_inter_shiftSetG (b := b) c R
  h.toFinset.attach.map
    ⟨fun x => ⟨x.1, (h.mem_toFinset.mp x.2).1⟩,
      by
        intro a d had
        simp only [Subtype.mk.injEq] at had
        exact Subtype.ext had⟩

theorem mem_latticeBallShiftG {c : E} {R : ℝ} {l : LatticePtG b} :
    l ∈ latticeBallShiftG (b := b) c R ↔ ‖(l : E) - c‖ ≤ R := by
  constructor
  · intro hl
    simp only [latticeBallShiftG, Finset.mem_map] at hl
    obtain ⟨x, _, hx⟩ := hl
    have h1 := (finite_lattice_inter_shiftSetG (b := b) c R).mem_toFinset.mp x.2
    rw [← hx]
    exact h1.2
  · intro hl
    simp only [latticeBallShiftG, Finset.mem_map]
    refine ⟨⟨(l : E),
      (finite_lattice_inter_shiftSetG (b := b) c R).mem_toFinset.mpr ?_⟩,
      Finset.mem_attach _ _, ?_⟩
    · exact ⟨l.2, hl⟩
    · simp

theorem ncard_shiftSetG_eq_card (c : E) (R : ℝ) :
    {x : E | x ∈ latticeSetG b ∧ ‖x - c‖ ≤ R}.ncard =
      (latticeBallShiftG (b := b) c R).card := by
  have himg : {x : E | x ∈ latticeSetG b ∧ ‖x - c‖ ≤ R}
      = (fun x : LatticePtG b => (x : E)) ''
          (↑(latticeBallShiftG (b := b) c R) : Set (LatticePtG b)) := by
    ext x
    constructor
    · rintro ⟨hxL, hxR⟩
      exact ⟨⟨x, hxL⟩, mem_latticeBallShiftG.mpr hxR, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.2, mem_latticeBallShiftG.mp hl⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

theorem card_mul_covolG_le_sharp_shift (c : E) (R : ℝ) (hR : 0 ≤ R)
    (h2 : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    ((latticeBallShiftG (b := b) c R).card : ℝ) * covolG b
      ≤ volume.real (Metric.ball (0 : E) 1) * (R + diamConstG b) ^ 2 := by
  have hdnn : 0 ≤ diamConstG b := diamConstG_nonneg b
  have hsub : (⋃ l ∈ latticeBallShiftG (b := b) c R,
      ((l : E) +ᵥ (fundDomG b : Set E))) ⊆ Metric.closedBall c (R + diamConstG b) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx
    obtain ⟨l, hl, y, hy, rfl⟩ := hx
    have hl' : ‖(l : E) - c‖ ≤ R := mem_latticeBallShiftG.mp hl
    have hy' : ‖y‖ ≤ diamConstG b := norm_le_diamConstG hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖((l : E) +ᵥ y) - c‖ = ‖((l : E) - c) + y‖ := by
          rw [vadd_eq_add]
          congr 1
          abel
      _ ≤ ‖(l : E) - c‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R + diamConstG b := by linarith
  have htop : volume (Metric.closedBall c (R + diamConstG b)) ≠ ⊤ := by
    rw [Measure.addHaar_closedBall_center (volume : Measure E) c,
      Measure.addHaar_closedBall (volume : Measure E) (0 : E) (by linarith), h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol1_top
  have hreal : volume.real (⋃ l ∈ latticeBallShiftG (b := b) c R,
      ((l : E) +ᵥ (fundDomG b : Set E)))
      ≤ volume.real (Metric.closedBall c (R + diamConstG b)) :=
    MeasureTheory.measureReal_mono hsub htop
  have hunion : volume.real (⋃ l ∈ latticeBallShiftG (b := b) c R,
      ((l : E) +ᵥ (fundDomG b : Set E)))
      = ((latticeBallShiftG (b := b) c R).card : ℝ) * covolG b := by
    rw [measureReal_def, volume_biUnion_vadd_fundDomG, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    simp [covolG, measureReal_def]
  rw [hunion, Measure.addHaar_real_closedBall (volume : Measure E) c
    (r := R + diamConstG b) (by linarith), h2] at hreal
  calc ((latticeBallShiftG (b := b) c R).card : ℝ) * covolG b
      ≤ (R + diamConstG b) ^ 2 * volume.real (Metric.ball (0 : E) 1) := hreal
    _ = volume.real (Metric.ball (0 : E) 1) * (R + diamConstG b) ^ 2 := by ring

theorem ball_le_card_mul_covolG_shift (c : E) (R : ℝ) (hR : 0 ≤ R)
    (h2 : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    volume.real (Metric.ball (0 : E) R)
      ≤ ((latticeBallShiftG (b := b) c (R + diamConstG b)).card : ℝ) * covolG b := by
  have hdnn : 0 ≤ diamConstG b := diamConstG_nonneg b
  have hsub : Metric.ball c R ⊆
      ⋃ l ∈ latticeBallShiftG (b := b) c (R + diamConstG b),
        ((l : E) +ᵥ (fundDomG b : Set E)) := by
    intro y hy
    obtain ⟨w, hw, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (b := b) y
    have hwF : (w : E) +ᵥ y ∈ fundDomG b := hw
    have hwy : ‖(w : E) +ᵥ y‖ ≤ diamConstG b := norm_le_diamConstG hwF
    have hyc : ‖y - c‖ < R := by
      rwa [Metric.mem_ball, dist_eq_norm] at hy
    let l : LatticePtG b := -w
    have hlE : (l : E) = -(w : E) := rfl
    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · rw [mem_latticeBallShiftG]
      have heq : (l : E) - c = -((w : E) +ᵥ y) + (y - c) := by
        rw [hlE, vadd_eq_add]
        abel
      rw [heq]
      calc ‖-((w : E) +ᵥ y) + (y - c)‖
          ≤ ‖-((w : E) +ᵥ y)‖ + ‖y - c‖ := norm_add_le _ _
        _ = ‖(w : E) +ᵥ y‖ + ‖y - c‖ := by rw [norm_neg]
        _ ≤ diamConstG b + R := by linarith
        _ = R + diamConstG b := by ring
    · refine Set.mem_vadd_set.mpr ⟨(w : E) +ᵥ y, hwF, ?_⟩
      rw [vadd_eq_add, vadd_eq_add, hlE]
      abel
  have htop : volume (⋃ l ∈ latticeBallShiftG (b := b) c (R + diamConstG b),
      ((l : E) +ᵥ (fundDomG b : Set E))) ≠ ⊤ := by
    have hsub2 : (⋃ l ∈ latticeBallShiftG (b := b) c (R + diamConstG b),
        ((l : E) +ᵥ (fundDomG b : Set E)))
        ⊆ Metric.closedBall c (R + diamConstG b + diamConstG b) := by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx
      obtain ⟨l, hl, y, hy, rfl⟩ := hx
      have hl' : ‖(l : E) - c‖ ≤ R + diamConstG b := mem_latticeBallShiftG.mp hl
      have hy' : ‖y‖ ≤ diamConstG b := norm_le_diamConstG hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖((l : E) +ᵥ y) - c‖ = ‖((l : E) - c) + y‖ := by
            rw [vadd_eq_add]
            congr 1
            abel
        _ ≤ ‖(l : E) - c‖ + ‖y‖ := norm_add_le _ _
        _ ≤ R + diamConstG b + diamConstG b := by linarith
    have htop' : volume (Metric.closedBall c (R + diamConstG b + diamConstG b)) ≠ ⊤ := by
      rw [Measure.addHaar_closedBall_center (volume : Measure E) c,
        Measure.addHaar_closedBall (volume : Measure E) (0 : E) (by linarith), h2]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol1_top
    exact ne_top_of_le_ne_top htop' (measure_mono hsub2)
  have hreal : volume.real (Metric.ball c R)
      ≤ volume.real (⋃ l ∈ latticeBallShiftG (b := b) c (R + diamConstG b),
        ((l : E) +ᵥ (fundDomG b : Set E))) :=
    MeasureTheory.measureReal_mono hsub htop
  have hunion : volume.real (⋃ l ∈ latticeBallShiftG (b := b) c (R + diamConstG b),
      ((l : E) +ᵥ (fundDomG b : Set E)))
      = ((latticeBallShiftG (b := b) c (R + diamConstG b)).card : ℝ) * covolG b := by
    rw [measureReal_def, volume_biUnion_vadd_fundDomG, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    simp [covolG, measureReal_def]
  rw [hunion] at hreal
  rwa [Measure.addHaar_real_ball_center (volume : Measure E) c] at hreal

theorem shifted_lattice_count_error_sharp (c : E) (R : ℝ) (hR : 0 ≤ R)
    (h2 : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    |({x : E | x ∈ latticeSetG b ∧ ‖x - c‖ ≤ R}.ncard : ℝ)
        - volume.real (Metric.ball (0 : E) R) / covolG b|
      ≤ volume.real (Metric.ball (0 : E) 1) *
          (2 * R * diamConstG b + 5 * (diamConstG b) ^ 2) / covolG b := by
  have hcpos : 0 < covolG b := covolG_pos b
  have hv1nn : 0 ≤ volume.real (Metric.ball (0 : E) 1) := by positivity
  have hdnn : 0 ≤ diamConstG b := diamConstG_nonneg b
  have hkn : ({x : E | x ∈ latticeSetG b ∧ ‖x - c‖ ≤ R}.ncard : ℝ)
      = ((latticeBallShiftG (b := b) c R).card : ℝ) := by
    exact_mod_cast ncard_shiftSetG_eq_card (b := b) c R
  set k : ℝ := ((latticeBallShiftG (b := b) c R).card : ℝ) with hk
  set cov : ℝ := covolG b with hcov
  set v1 : ℝ := volume.real (Metric.ball (0 : E) 1) with hv1
  set V : ℝ := volume.real (Metric.ball (0 : E) R) with hV
  set d : ℝ := diamConstG b with hd
  have hcpos' : 0 < cov := by rw [hcov]; exact hcpos
  have hv1nn' : 0 ≤ v1 := by rw [hv1]; exact hv1nn
  have hdnn' : 0 ≤ d := by rw [hd]; exact hdnn
  have hVR : V = v1 * R ^ 2 := by
    rw [hV, hv1, volume_real_ballG R hR h2]
    ring
  have hupper : k * cov ≤ v1 * (R + d) ^ 2 := by
    rw [hk, hcov, hv1, hd]
    exact card_mul_covolG_le_sharp_shift (b := b) c R hR h2 hvol1_top
  have hknn : 0 ≤ k := by rw [hk]; positivity
  have hkey : |k * cov - V| ≤ v1 * (2 * R * d + 5 * d ^ 2) := by
    rw [abs_le]
    constructor
    · by_cases hRd : d ≤ R
      · have hlow := ball_le_card_mul_covolG_shift (b := b) c (R - d) (by linarith) h2 hvol1_top
        rw [show R - d + diamConstG b = R from by rw [hd]; ring] at hlow
        rw [volume_real_ballG (R - d) (by linarith) h2, ← hv1, ← hk, ← hcov] at hlow
        have hexp : R ^ 2 - (R - d) ^ 2 = 2 * R * d - d ^ 2 := by ring
        nlinarith [hlow, hVR, hv1nn', hdnn', hRd, hR, hexp]
      · have hexp : R ^ 2 ≤ d ^ 2 := by nlinarith [hR, not_le.mp hRd]
        nlinarith [hVR, hv1nn', hdnn', hR, not_le.mp hRd, hexp, hknn, hcpos'.le,
          mul_nonneg hknn hcpos'.le]
    · have hexp : (R + d) ^ 2 - R ^ 2 = 2 * R * d + d ^ 2 := by ring
      nlinarith [hupper, hVR, hv1nn', hdnn', hexp]
  have hdiv : k - V / cov = (k * cov - V) / cov := by
    rw [eq_div_iff (ne_of_gt hcpos')]
    field_simp
  rw [hkn, hdiv, abs_div, abs_of_pos hcpos']
  exact div_le_div_of_nonneg_right hkey hcpos'.le

end ShiftedSharp

section ShiftedUniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

theorem lattice_count_bound_shifted_of_diameter
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hdiam : ∃ b : Module.Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range b) = L ∧
      (∑ i, ‖b i‖) ^ 2 ≤ C₀ * ZLattice.covolume L volume)
    (v : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      |({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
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
  have hcovG : covolG b = ZLattice.covolume L volume := by
    rw [← covolume_span_eq_covolG b, hb]
  refine ⟨volume.real (Metric.ball (0 : E) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1,
    by positivity, fun R hR => ?_⟩
  have hset : {x : E | x ∈ L ∧ ‖v + x‖ ≤ R}
      = {x : E | x ∈ latticeSetG b ∧ ‖x - (-v)‖ ≤ R} := by
    ext x
    rw [latticeSetG, hb]
    constructor
    · rintro ⟨hxL, hx⟩
      refine ⟨hxL, ?_⟩
      have hxv : x - -v = v + x := by abel
      rwa [hxv]
    · rintro ⟨hxL, hx⟩
      refine ⟨hxL, ?_⟩
      have hxv : x - -v = v + x := by abel
      rwa [← hxv]
  have hcount := shifted_lattice_count_error_sharp (b := b) (-v) R hR hfin hvol1_top
  rw [← hset, hcovG] at hcount
  set d : ℝ := ∑ i, ‖b i‖ with hddef
  set cov : ℝ := ZLattice.covolume L volume with hcovdef
  have hdnn : 0 ≤ d := by rw [hddef]; positivity
  have hcovpos' : 0 < cov := by rw [hcovdef]; exact hcovpos
  have hdiam_sq_le : d ^ 2 ≤ C₀ * cov := by rw [hddef, hcovdef]; exact hdiam'
  rw [show diamConstG b = d from rfl] at hcount
  have hd_le : d ≤ Real.sqrt C₀ * Real.sqrt cov := by
    rw [← Real.sqrt_mul hC₀ cov]
    exact (Real.le_sqrt hdnn (by positivity)).mpr hdiam_sq_le
  have hsqrtcov : Real.sqrt cov * Real.sqrt cov = cov := Real.mul_self_sqrt hcovpos'.le
  have hsqrtcov_ne : Real.sqrt cov ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hcovpos')
  have hRcov : (R / Real.sqrt cov) * cov = R * Real.sqrt cov := by
    rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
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
  have hfinal : volume.real (Metric.ball (0 : E) 1)
          * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀)
      ≤ (volume.real (Metric.ball (0 : E) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
          * (R / Real.sqrt cov + 1) := by
    have hs : 0 ≤ Real.sqrt C₀ := Real.sqrt_nonneg C₀
    have hr : 0 ≤ R / Real.sqrt cov := by positivity
    have hnn : 0 ≤ 5 * C₀ * (R / Real.sqrt cov) + 2 * Real.sqrt C₀ := by positivity
    have h2 : 0 ≤ R / Real.sqrt cov + 1 := by positivity
    nlinarith [mul_nonneg hv1nn hnn, h2]
  calc |({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
        - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
      ≤ volume.real (Metric.ball (0 : E) 1) * (2 * R * d + 5 * d ^ 2) / cov := hcount
    _ ≤ volume.real (Metric.ball (0 : E) 1)
          * (2 * Real.sqrt C₀ * (R / Real.sqrt cov) + 5 * C₀) := hstep
    _ ≤ _ := hfinal

/-- **统一常数的论文形状**：把 `C·(R/√cov + 1)` 改写成
`C'·(R+1)/√cov + C'` 的形式。

两者的差别只是 `R/√cov + 1 ≤ (R+1)/√cov + 1`，常数可以不变（或乘 2）。 -/
theorem lattice_count_bound_shifted_of_diameter_paper_shape
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hdiam : ∃ b : Module.Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range b) = L ∧
      (∑ i, ‖b i‖) ^ 2 ≤ C₀ * ZLattice.covolume L volume)
    (v : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      |({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
        ≤ C * (R + 1) / Real.sqrt (ZLattice.covolume L volume) + C := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lattice_count_bound_shifted_of_diameter hfin L C₀ hC₀ hdiam v
  refine ⟨2 * C₁, by positivity, fun R hR => ?_⟩
  set sc : ℝ := Real.sqrt (ZLattice.covolume L volume) with hsc
  have hscpos : 0 < sc := by
    rw [hsc]
    exact Real.sqrt_pos.mpr (ZLattice.covolume_pos (μ := (volume : Measure E)) L)
  have hRle : R / sc ≤ (R + 1) / sc :=
    div_le_div_of_nonneg_right (by linarith) hscpos.le
  have hstep : C₁ * (R / sc + 1) ≤ 2 * C₁ * (R + 1) / sc + 2 * C₁ := by
    have h1 : C₁ * (R / sc) ≤ C₁ * ((R + 1) / sc) :=
      mul_le_mul_of_nonneg_left hRle hC₁pos.le
    have h2 : C₁ * ((R + 1) / sc) ≤ 2 * C₁ * (R + 1) / sc := by
      have hnonneg : 0 ≤ C₁ * ((R + 1) / sc) := by positivity
      have heq : 2 * C₁ * (R + 1) / sc = 2 * (C₁ * ((R + 1) / sc)) := by ring
      rw [heq]
      linarith
    calc C₁ * (R / sc + 1) = C₁ * (R / sc) + C₁ := by ring
      _ ≤ C₁ * ((R + 1) / sc) + C₁ := by linarith
      _ ≤ 2 * C₁ * (R + 1) / sc + 2 * C₁ := by linarith
  calc |({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
        - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
      ≤ C₁ * (R / sc + 1) := hC₁ R hR
    _ ≤ 2 * C₁ * (R + 1) / sc + 2 * C₁ := hstep

end ShiftedUniform

/-! ## 七、`s = 2` 处的绝对收敛与局部 Euler 因子

论文 §6（第 676–727 行）要的 Euler 乘积

```
Σ_{(𝔞,𝔮)=1} 1/(N𝔞)² = ζ_K(2)·∏_{𝔭∣𝔮}(1 − 1/(N𝔭)²)
```

需要 Mathlib 没有的 `dedekindZeta` Euler 乘积。本文件只给出其中**不依赖
Euler 乘积基础设施的那一半**：

1. `summable_normFiber_inv_sq`：按范数分层的平方倒数级数绝对收敛
   （即 `Σ_{𝔞≠0} 1/(N𝔞)²` 收敛；这是 Euler 乘积有意义的前提）；
2. `hasSum_geometric_eulerFactor`：单个素理想的局部因子展开
   `(1 − 1/N𝔭²)⁻¹ = Σ_{k≥0} (1/N𝔭²)^k`。

把局部因子按素因子分解乘起来、再与 `dedekindZeta K 2` 的 `LSeries` 系数级数对上，
需要「理想按素因子分解 → 有限 Euler 乘积 → 极限」的整套乘性重排；这一步在
`StdBridge` 中完成。本节只处理不依赖那套设施的部分。 -/
section EulerProduct


variable (K : Type*) [Field K] [NumberField K]

/-- **按范数分层的平方倒数级数绝对收敛**：`Σ_{n≥1} c_n/n² < ∞`，
其中 `c_n` 是范数为 `n` 的非零整理想个数。

这正是 `Σ_{𝔞≠0} 1/(N𝔞)²` 的分层形式。证明：由
`exists_idealCount_bound`（`#理想 ≪_K t`）得部分和线性界
`Σ_{i<N} c_{i+1} ≤ C·N`，再用 Abel 分部求和
（`ModuleGD.sum_Ico_mul_inv_sq_le`）把 `1/n²` 的差分控制成裂项，
得到与 `N` 无关的常数上界。 -/
theorem summable_normFiber_inv_sq :
    Summable (fun n : ℕ =>
      ((normFiber K (n + 1)).card : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)) := by
  classical
  obtain ⟨C, hCpos, hC⟩ := exists_idealCount_bound K
  set c : ℕ → ℝ := fun i => ((normFiber K (i + 1)).card : ℝ) with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => Nat.cast_nonneg _
  have hA : ∀ N : ℕ, (∑ i ∈ Finset.range N, c i) ≤ C * (N : ℝ) := by
    intro N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hsum : (∑ i ∈ Finset.range N, c i) = ((idealsUpTo K N).card : ℝ) := by
        simp only [hc]
        exact sum_normFiber_card K N
      rw [hsum]
      have h1 : ((idealsUpTo K N).card : ℝ) ≤ (idealCount K (N : ℝ) : ℝ) := by
        exact_mod_cast idealsUpTo_card_le_idealCount K N
      have h2 : (idealCount K (N : ℝ) : ℝ) ≤ C * (N : ℝ) :=
        hC (N : ℝ) (by exact_mod_cast hN)
      linarith
  refine summable_of_sum_range_le (c := 5 * C) (fun n => ?_) (fun N => ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  · rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · simp only [Finset.sum_range_zero]
        linarith
      · have h := hA 1
        simp only [Finset.sum_range_one, Nat.cast_one, mul_one] at h
        simp only [Finset.sum_range_one]
        norm_num
        linarith
    · have htail := sum_Ico_mul_inv_sq_le c hc0 hCpos hA (T := 1) (T' := N) le_rfl (by omega)
      have hins : Finset.Ico 0 N = insert 0 (Finset.Ico 1 N) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hsplit : (∑ i ∈ Finset.range N, c i * (1 / ((i : ℝ) + 1) ^ 2))
          = c 0 * (1 / ((0 : ℝ) + 1) ^ 2)
            + ∑ i ∈ Finset.Ico 1 N, c i * (1 / ((i : ℝ) + 1) ^ 2) := by
        rw [Finset.range_eq_Ico, hins, Finset.sum_insert (by simp)]
        norm_num
      rw [hsplit]
      have hc0le : c 0 * (1 / ((0 : ℝ) + 1) ^ 2) ≤ C := by
        have h := hA 1
        simp only [Finset.sum_range_one, Nat.cast_one, mul_one] at h
        norm_num
        linarith
      have htail' : (∑ i ∈ Finset.Ico 1 N, c i * (1 / ((i : ℝ) + 1) ^ 2)) ≤ 4 * C := by
        have h := htail
        simpa using h
      linarith

/-- **非零整理想的平方倒数族绝对收敛**：`Σ_{𝔞≠0} 1/(N𝔞)² < ∞`。

把上一行按范数分层的结论用到「任意有限个理想」上：按范数分组得到的
每一层贡献不超过 `c_n/n²`（`c_n` 是全局层大小），而分层部分和不超过
分层级数的和 `∑' c_n/n²`。 -/
theorem summable_ideal_inv_absNorm_sq :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => 1 / (Ideal.absNorm I.1 : ℝ) ^ 2) := by
  classical
  set g : ℕ → ℝ := fun n => ((normFiber K (n + 1)).card : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)
    with hg
  have hgsum : Summable g := summable_normFiber_inv_sq K
  have hgnonneg : ∀ n, 0 ≤ g n := by
    intro n
    rw [hg]
    exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  refine summable_of_sum_le (f := fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
    1 / (Ideal.absNorm I.1 : ℝ) ^ 2) (c := ∑' n, g n) (fun I => ?_) (fun u => ?_)
  · have hpos : (0 : ℝ) < (Ideal.absNorm I.1 : ℝ) := by
      have h : 0 < Ideal.absNorm I.1 :=
        Nat.pos_of_ne_zero (fun h0 => I.2 (Ideal.absNorm_eq_zero_iff.mp h0))
      exact_mod_cast h
    positivity
  · set N : ℕ := u.sup (fun I => Ideal.absNorm I.1) with hN
    set t : Finset ℕ := u.image (fun I => Ideal.absNorm I.1) with ht
    -- 按范数分层
    have hmaps : ∀ I ∈ u, Ideal.absNorm I.1 ∈ t := fun I hI => Finset.mem_image_of_mem _ hI
    rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := t)
      (g := fun I => Ideal.absNorm I.1) hmaps
      (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => 1 / (Ideal.absNorm I.1 : ℝ) ^ 2)]
    -- 每一层的贡献不超过全局层的 `c_n/n²`
    have hinner : ∀ n ∈ t, (∑ I ∈ u.filter (fun I => Ideal.absNorm I.1 = n),
        1 / (Ideal.absNorm I.1 : ℝ) ^ 2) ≤ g (n - 1) := by
      intro n hn
      have hn' : n ∈ u.image (fun I => Ideal.absNorm I.1) := by
        rw [← ht]
        exact hn
      obtain ⟨I, hI, hIn⟩ := Finset.mem_image.mp hn'
      have hn1 : 1 ≤ n := by
        rw [← hIn]
        exact Nat.pos_of_ne_zero (fun h0 => I.2 (Ideal.absNorm_eq_zero_iff.mp h0))
      have hconst : ∀ J ∈ u.filter (fun J => Ideal.absNorm J.1 = n),
          1 / (Ideal.absNorm J.1 : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 := by
        intro J hJ
        rw [(Finset.mem_filter.mp hJ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((u.filter (fun J => Ideal.absNorm J.1 = n)).card : ℝ)
          ≤ ((normFiber K n).card : ℝ) := by
        have hle : (u.filter (fun J => Ideal.absNorm J.1 = n)).card ≤ (normFiber K n).card := by
          refine Finset.card_le_card_of_injOn (fun J : {J : Ideal (𝓞 K) // J ≠ ⊥} => J.1) ?_ ?_
          · intro J hJ
            rw [Finset.mem_coe, Finset.mem_filter] at hJ
            rw [Finset.mem_coe, mem_normFiber]
            exact ⟨by simpa [Ideal.zero_eq_bot] using J.2, hJ.2⟩
          · intro J _ J' _ hJJ'
            exact Subtype.ext hJJ'
        exact_mod_cast hle
      have hgval : g (n - 1) = ((normFiber K n).card : ℝ) * (1 / (n : ℝ) ^ 2) := by
        simp only [hg]
        rw [Nat.sub_add_cancel hn1]
        have h2 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          rw [Nat.cast_sub hn1]
          push_cast
          ring
        rw [h2]
      rw [hgval]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    calc (∑ n ∈ t, ∑ I ∈ u.filter (fun I => Ideal.absNorm I.1 = n),
            1 / (Ideal.absNorm I.1 : ℝ) ^ 2)
        ≤ ∑ n ∈ t, g (n - 1) := Finset.sum_le_sum hinner
      _ ≤ ∑ n ∈ Finset.Ico 1 (N + 1), g (n - 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · -- `t ⊆ Ico 1 (N+1)`：范数非零且不超过上确界
            intro n hn
            have hn' : n ∈ u.image (fun I => Ideal.absNorm I.1) := by
              rw [← ht]
              exact hn
            obtain ⟨I, hI, hIn⟩ := Finset.mem_image.mp hn'
            rw [Finset.mem_Ico]
            refine ⟨?_, ?_⟩
            · rw [← hIn]
              exact Nat.pos_of_ne_zero
                (fun h0 => I.2 (Ideal.absNorm_eq_zero_iff.mp h0))
            · rw [← hIn]
              have hle := Finset.le_sup
                (f := fun J : {J : Ideal (𝓞 K) // J ≠ ⊥} => Ideal.absNorm J.1) hI
              rw [← hN] at hle
              exact Nat.lt_succ_of_le hle
          · intro n _ _
            exact hgnonneg _
      _ = ∑ k ∈ Finset.range N, g k := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hN' : N + 1 - 1 = N := Nat.add_sub_cancel _ _
          rw [hN']
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          omega
      _ ≤ ∑' n, g n := hgsum.sum_le_tsum (Finset.range N) (fun i _ => hgnonneg i)

/-- **单个素理想的局部 Euler 因子展开**：`(1 − 1/N𝔭²)⁻¹ = Σ_{k≥0}(1/N𝔭²)^k`。

`N𝔭 ≥ 2 ⟹ |1/N𝔭²| ≤ 1/4 < 1`，用等比级数求和公式
（`hasSum_geometric_of_norm_lt_one`）。 -/
theorem hasSum_geometric_eulerFactor
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    HasSum (fun k : ℕ => (1 / (Ideal.absNorm p.asIdeal : ℝ) ^ 2) ^ k)
      (1 - 1 / (Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := by
  have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := by
    intro h0
    exact p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
  have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := by
    intro h1
    exact Ideal.IsPrime.ne_top p.isPrime (Ideal.absNorm_eq_one_iff.mp h1)
  have hpos : 0 < Ideal.absNorm p.asIdeal := Nat.pos_of_ne_zero hne0
  have hge2 : 2 ≤ Ideal.absNorm p.asIdeal := by omega
  have hN : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast hge2
  have hr : ‖(1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 : (4 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by nlinarith
    have hle : (1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) h4
    linarith
  exact hasSum_geometric_of_norm_lt_one hr

end EulerProduct

/-! ## 八、公理检查

按 Mathlib 惯例允许 `propext`、`Classical.choice`、`Quot.sound`；
不应出现 `sorryAx` 或任何自定义公理。 -/

#print axioms RayClassHeckeMoment.exists_lattice_count_bound_uncond
#print axioms RayClassHeckeMoment.shifted_count_le_upper
#print axioms RayClassHeckeMoment.shifted_count_ge_lower
#print axioms RayClassHeckeMoment.shift_count_arith
#print axioms RayClassHeckeMoment.lattice_count_bound_shifted
#print axioms RayClassHeckeMoment.translated_lattice_count
#print axioms RayClassHeckeMoment.translated_lattice_count_unit
#print axioms RayClassHeckeMoment.finite_lattice_inter_shiftSetG
#print axioms RayClassHeckeMoment.ncard_shiftSetG_eq_card
#print axioms RayClassHeckeMoment.card_mul_covolG_le_sharp_shift
#print axioms RayClassHeckeMoment.ball_le_card_mul_covolG_shift
#print axioms RayClassHeckeMoment.shifted_lattice_count_error_sharp
#print axioms RayClassHeckeMoment.lattice_count_bound_shifted_of_diameter
#print axioms RayClassHeckeMoment.lattice_count_bound_shifted_of_diameter_paper_shape
#print axioms RayClassHeckeMoment.summable_normFiber_inv_sq
#print axioms RayClassHeckeMoment.summable_ideal_inv_absNorm_sq
#print axioms RayClassHeckeMoment.hasSum_geometric_eulerFactor

end RayClassHeckeMoment

/-
# 引理 2.3 的逐点误差：`H_K(x) = λ_K log x + κ_K + O(x^{-1/2})`

论文第 265–274 行把理想计数写成

```
M(t) = #{𝔞 : N𝔞 ≤ t} = λ_K·t + E(t),      |E(t)| ≪_K √t,
```

再用一次 Abel 求和（分部求和 / 分部积分）得到理想调和和

```
H_K(x) = Σ_{N𝔞≤x} 1/N𝔞 = λ_K·log x + κ_K + O_K(x^{-1/2}),
κ_K = λ_K + ∫₁^∞ E(t)/t² dt.
```

本文件证的是这条推导的**完整分析链条**，全部用真证明，没有 `sorry` 或自定义公理：

* `harmonic_asymptotic`：**抽象 Abel 求和**。若实函数 `M` 满足
  `|M t − λ t| ≤ C√t`（`t ≥ 1`）且可测，则存在常数 `κ`，
  ```
  |M x / x + ∫₁ˣ M t / t² dt − (λ log x + κ)| ≤ 3C / √x    （x ≥ 1）。
  ```
  推导（论文的 Abel 求和）：令 `E = M − λ·id`，
  ```
  H(x) := M(x)/x + ∫₁ˣ M/t² = λ + E(x)/x + λ log x + ∫₁ˣ E/t²,
  ```
  再把 `∫₁ˣ E/t²` 拆成 `∫₁^∞ E/t² − ∫_x^∞ E/t²`，其中
  `|∫_x^∞ E/t²| ≤ C∫_x^∞ t^{-3/2} = 2C x^{-1/2}`、`|E(x)|/x ≤ Cx^{-1/2}`。
  这正是 `H_K = λ_K log x + κ_K + O(x^{-1/2})` 的证明，只是把「理想计数」
  换成了抽象函数 `M`。
* `harmonic_asymptotic_rpow`：同上，但用 `x^{1/2}`（`Real.rpow`）书写，
  结论是 `3C·x^{-1/2}` 的形状。
* `countStep`：按范数计数的阶梯函数 `C(t) = #{𝔞 ≠ 0 : N𝔞 ≤ t}`，
  `C` 在 `[n, n+1)` 上恒等于 `C(n)`，这正是 Abel 求和需要的分段常数形状。
* `Hq_abel_eq`：**`H_𝔮` 的精确 Abel 恒等式**（离散↔积分，无误差）
  ```
  H_𝔮(T) = C(T)/T + ∫₁^T C(t)/t² dt.        （T : ℕ，T ≥ 1）
  ```
  证明用归纳 + 单位区间积分 `∫_n^{n+1} C/t² = C(n)(1/n − 1/(n+1))`。
* `Hq_error_rate_of_counting_error`：**引理 2.3**。若计数函数满足论文的误差
  `|C(t) − λ_K t| ≤ C₀√t`，则 `H_𝔮(T) = λ_K log T + κ_K + O(T^{-1/2})`
  （常数只依赖 `C₀`）。
* `Hq_error_rate_of_idealCount_error`：同上，但计数误差用工程已有的
  `idealCount`（含零理想）陈述，经 `countStep K t = (idealCount K t : ℝ) − 1`
  把 `−1` 吸收进常数。

**关于计数误差假设**：`Hq_error_rate_of_counting_error` 与
`Hq_error_rate_of_idealCount_error` 把 `|C(t) − λ_K t| ≤ C₀√t` 作为显式假设
`hcount` 传入。数学上它就是论文的 `E(t) = O(√t)`，来源是引理 2.1 的格点计数误差
（工程里对应的抽象形状见 `lattice_count_bound`）。这条假设由
`idealCount_error_rate` 无条件满足，于是文件末尾的 `lemma_2_3` 给出无条件的引理 2.3。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **引理 2.3（无条件版）**：`H_K(T) = λ_K·log T + κ_K + O_K(T^{-1/2})`。

论文第 265–274 行。`κ_K` 是欧拉常数 `γ` 的数域类比。

依赖链：
- `idealCount_error_rate`：`|idealCount t − λ_K t| ≤ C₀√t`（无条件下证出）
- `Hq_error_rate_of_idealCount_error`：把它经 Abel 求和转成 `H_K` 的误差率 -/
theorem lemma_2_3 [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C κ : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
      |Hq K T - (lambdaK K * Real.log (T : ℝ) + κ)| ≤ C / Real.sqrt (T : ℝ) := by
  obtain ⟨C₀, _, hcount⟩ := idealCount_error_rate (K := K) hfin
  exact Hq_error_rate_of_idealCount_error K C₀ hcount

end RayClassHeckeMoment
