import Mathlib.RingTheory.ClassGroup
import RayClassHeckeMoment.Rebuild

/-! # `StdEstimates`：定理 1.1 的四项估计能证到什么、缺口在哪里 -/
open Ideal NumberField
open scoped BigOperators


/-
# 定理 1.1 的四项估计 `Theorem11StdEstimates`：能证到什么、缺口在哪里

本文件只讨论这一个命题，不含 `sorry` / `admit` / 自定义公理。

## 结论摘要

1. **四项估计其实只有一项有内容。**
   `Theorem11StdEstimates`（四条界）与「单一的均匀界」
   `∃ C > 0, ∀ q ≠ ⊥, |S_K(𝔮) − 主项| ≤ C·log Q`
   **等价**（`theorem11StdEstimates_iff_uniform_bound`）。原因：`I2 = I3 = I4 = 0`
   总可以取，所以 `I2`/`I3`/`I4` 的三条界不产生任何约束；四项分解也只是把
   `I1` 取成 `S_K` 本身。**真正的数学内容就在 `I1` 那一条。**

2. **`Theorem11StdEstimates` 在 `𝔮 = ⊤` 处退化成一个等式。**
   因为 `N(⊤) = 1`，所以 `log N(⊤) = 0`，四条界都变成 `≤ 0`，于是
   `S_K(⊤) = 主项(⊤)` 必须**精确成立**
   （`theorem11StdEstimates_top_eq`）。注意 `𝔮 = ⊤` 是合法的非零理想
   （`⊤ ≠ ⊥`），而论文的定理只要求 `N𝔮 ≥ Q₀`（`Q₀ ≥ 2` 可以取 `exp 2`），
   恰好把 `N𝔮 = 1` 排除在外。所以本工程的这条具名命题比论文强，
   强到多要求了一个小模数上的精确等式。

3. **这个多出来的等式对 `K = ℚ` 是假的（只差 `ζ_ℚ(2) ≠ 0`）。**
   对 `K = ℚ`、`𝔮 = ⊤`：
   - `Cl_⊤ = I(⊤)/P_⊤` 平凡（`ℚ` 的理想类群平凡），故非主特征集为空，
     `S_K(⊤) = 0`（`SKStd_rat_top`）；
   - 主项 `= h_⊤·ζ_ℚ(2)·E_⊤ − η_⊤² = ζ_ℚ(2)`（`mainTermStd_rat_top`）。
   所以 `Theorem11StdEstimates ℚ` 会推出 `ζ_ℚ(2) = 0`
   （`theorem11StdEstimates_rat_imp_zetaTwo_eq_zero`），而 `ζ_ℚ(2) = π²/6 ≠ 0`。
   于是 `Theorem11StdEstimates` **不能作为无条件定理证明**：
   它是一个过强的陈述（`not_theorem11StdEstimates_rat_of_zetaTwo_ne` 把这一点
   形式化为「只要 `ζ_ℚ(2) ≠ 0` 就有 `¬ Theorem11StdEstimates ℚ`」）。

## 还差什么（如实说明，没有用 `sorry` 掩盖）

- **`Theorem11StdEstimates` 本身：证不出来，因为它假。** 上面第 3 点把它归约到
  `ζ_ℚ(2) ≠ 0`。要完全形式化 `¬ Theorem11StdEstimates ℚ`，只差
  `zetaTwo ℚ ≠ 0` 一条。本文件没有证它：`zetaTwo K = (dedekindZeta K 2).re`，
  Mathlib 里 `dedekindZeta` 只证到 `s = 1` 的留数，没有 `s = 2` 的 Euler 乘积，
  也没有 `dedekindZeta ℚ 2 = riemannZeta 2` 的现成结论；从定义出发需要把
  `{I : Ideal (𝓞 ℚ) // absNorm I = n}` 的基数算成 `1`（即 `𝓞 ℚ ≅ ℤ` 的理想分类），
  这一层本文件没有做。
- **论文的 `I1` 主项估计（`O(log Q)` 的均匀界）：工程里没有。**
  现有的 `HestWiring.HestData` 是**旧射线类群**上的打包假设，它的
  `hG`/`hD`/`hKb` 来自 `ModuleG`/`ModuleD`，而 `ModuleInstances` 说明真实截断和
  的 `ModuleGAt`/`ModuleDAt` 没有证明（并且 `ModuleDAt` 对真实调和和是假命题）。
  换到 `RayCharStd` 上也不能「原样搬运」：需要把 `HestData` 的 30 来个字段
  重新在 `rayClassGroupStd` 上搭一遍，再证明模块 G/D 的真实版本。
- **`LK` 的极限存在性：工程里没有。** `LK K w` 定义为「部分和极限存在时取极限，
  否则取 0」。对 `pinnedWStd` 没有证明极限存在，所以 `‖LK‖` 连一个基本界都拿不到。

## 本文件真正证出来的东西

- `theorem11StdEstimates_iff_uniform_bound`：四项估计 ↔ 单一均匀界；
- `theorem11StdEstimates_top_eq`：四项估计 ⇒ `S_K(⊤) = 主项(⊤)`；
- `not_theorem11StdEstimates_of_top_ne`：只要 `S_K(⊤) ≠ 主项(⊤)`，
  `Theorem11StdEstimates` 就假；
- `SKStd_rat_top`：`S_ℚ(⊤) = 0`；
- `mainTermStd_rat_top`：`主项_ℚ(⊤) = ζ_ℚ(2)`；
- `theorem11StdEstimates_rat_imp_zetaTwo_eq_zero`：
  `Theorem11StdEstimates ℚ → ζ_ℚ(2) = 0`；
- `not_theorem11StdEstimates_rat_of_zetaTwo_ne`：
  `ζ_ℚ(2) ≠ 0 → ¬ Theorem11StdEstimates ℚ`；
- **修正版** `Theorem11StdEstimatesThreshold`（加上论文本来就有的阈值 `Q₀`）
  以及 `theorem_1_1_std_of_threshold`：
  **修正版 ⇒ 定理 1.1 的完整陈述**（`Theorem11StdStatement`）。

修正方向很清楚：把 `Theorem11StdEstimates` 的 `∀ q ≠ ⊥` 加上论文本来就有的
阈值 `Q₀ ≤ N𝔮`（也就是 `Theorem11StdConclusion` 的形状），
`N𝔮 = 1` 的精确等式就不会被要求。本文件第五节已经把修正版
`Theorem11StdEstimatesThreshold` 写成具名命题，并证明它足以推出定理 1.1；
条件
`2 ≤ Q₀` 与 `Q₀ ≤ N𝔮` 都是论文原文带的，不是新加的技术假设。
-/



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 零、两个辅助事实

`N𝔮 > 0` 与 `log N𝔮 ≥ 0`。第二个是「四项估计 ⇒ 单一界」时把四条界相加所需的
非负性（论文的 `Q₀ ≥ 2` 让 `log Q ≥ log 2 > 0`，而本文件要处理没有阈值的情形）。 -/

/-- 非零理想的绝对范数为正（`EulerPhiMul` 已有同名定理，这里只是取个短名字）。 -/
theorem std_absNorm_pos {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) : 0 < Ideal.absNorm q :=
  absNorm_pos_of_ne_bot hq

/-- 非零理想的 `log N𝔮` 非负。 -/
theorem std_log_absNorm_nonneg {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm q : ℝ) := by
  apply Real.log_nonneg
  have h := std_absNorm_pos K hq
  exact_mod_cast h

/-! ## 一、四项估计等价于「单一均匀界」

`Theorem11StdEstimates` 要求把 `S_K` 拆成四项并给四条 `O(log Q)` 界。
但 `I2 = I3 = I4 = 0`、`I1 = S_K` 总可以取，所以三条余项界和分解本身
**不提供任何信息**；它等价于下面这个「单一均匀界」。

这一步也说明了：要证 `Theorem11StdEstimates`，就必须证出 `I1` 那一条界，
即 `|S_K − 主项| = O(log Q)`，没有旁路可走。 -/

/-- **四项估计 ↔ 单一均匀界。** -/
theorem theorem11StdEstimates_iff_uniform_bound :
    Theorem11StdEstimates K ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
        |SKStd K q - mainTermStd K q| ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  constructor
  · -- 正向：四条界加三角形不等式就是一条界。
    rintro ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hest⟩
    refine ⟨C1 + C2 + C3 + C4, by linarith, fun q hq => ?_⟩
    obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := hest q hq
    have hlog := std_log_absNorm_nonneg K hq
    -- 先把 `S_K − 主项` 写成「四项偏差」的和。
    have htri : |SKStd K q - mainTermStd K q|
        ≤ |I1 - mainTermStd K q| + |I2| + |I3| + |I4| := by
      rw [hS]
      calc |I1 + I2 + I3 + I4 - mainTermStd K q|
          = |(I1 - mainTermStd K q) + I2 + I3 + I4| := by
            congr 1; ring
        _ = |((I1 - mainTermStd K q) + I2) + (I3 + I4)| := by
            congr 1; ring
        _ ≤ |(I1 - mainTermStd K q) + I2| + |I3 + I4| := abs_add_le _ _
        _ ≤ (|I1 - mainTermStd K q| + |I2|) + (|I3| + |I4|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = |I1 - mainTermStd K q| + |I2| + |I3| + |I4| := by ring
    calc |SKStd K q - mainTermStd K q|
        ≤ |I1 - mainTermStd K q| + |I2| + |I3| + |I4| := htri
      _ ≤ C1 * Real.log (Ideal.absNorm q : ℝ) + C2 * Real.log (Ideal.absNorm q : ℝ)
            + C3 * Real.log (Ideal.absNorm q : ℝ) + C4 * Real.log (Ideal.absNorm q : ℝ) := by
          linarith
      _ = (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) := by ring
  · -- 反向：有单一界时取 `I1 = S_K`，`I2 = I3 = I4 = 0`。
    rintro ⟨C, hC, hb⟩
    refine ⟨C, 0, 0, 0, hC, le_refl 0, le_refl 0, le_refl 0, fun q hq => ?_⟩
    refine ⟨SKStd K q, 0, 0, 0, by ring, ?_, ?_, ?_, ?_⟩
    · simpa using hb q hq
    · simp
    · simp
    · simp

/-! ## 二、`𝔮 = ⊤` 处退化成一个精确等式

`N(⊤) = 1`，所以 `log N(⊤) = 0`，四条界全部变成 `≤ 0`：
`|I1 − 主项| ≤ 0`、`|Ij| ≤ 0`。于是 `I1 = 主项`、`I2 = I3 = I4 = 0`，
合起来就是 `S_K(⊤) = 主项(⊤)`。

这是本文件最重要的诊断：`Theorem11StdEstimates` 没有论文里的阈值 `Q₀`，
于是被迫在 `N𝔮 = 1` 上给出精确等式。 -/

omit [NumberField K] in
/-- `⊤` 是合法的非零理想。 -/
theorem std_top_ne_bot : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := by
  intro h
  rw [← Ideal.one_eq_top] at h
  exact one_ne_zero h

/-- **四项估计在 `𝔮 = ⊤` 处强迫精确等式。** -/
theorem theorem11StdEstimates_top_eq (h : Theorem11StdEstimates K) :
    SKStd K ⊤ = mainTermStd K ⊤ := by
  obtain ⟨C1, C2, C3, C4, _hC1, _hC2, _hC3, _hC4, hest⟩ := h
  obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := hest ⊤ (std_top_ne_bot K)
  -- `log N(⊤) = log 1 = 0`。
  have hL : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℝ) = 0 := by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
  have h1' : I1 = mainTermStd K ⊤ := by
    have := h1
    rw [hL, mul_zero] at this
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
  have h2' : I2 = 0 := by
    have := h2
    rw [hL, mul_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have h3' : I3 = 0 := by
    have := h3
    rw [hL, mul_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have h4' : I4 = 0 := by
    have := h4
    rw [hL, mul_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  calc SKStd K ⊤ = I1 + I2 + I3 + I4 := hS
    _ = mainTermStd K ⊤ := by rw [h1', h2', h3', h4']; ring

/-- **诊断：只要 `S_K(⊤) ≠ 主项(⊤)`，四项估计就假。** -/
theorem not_theorem11StdEstimates_of_top_ne
    (h : SKStd K ⊤ ≠ mainTermStd K ⊤) : ¬ Theorem11StdEstimates K :=
  fun hE => h (theorem11StdEstimates_top_eq K hE)

/-! ## 三、把 `K = ℚ` 上的两个值算出来

这一节证明 `𝔮 = ⊤` 时：
- `S_ℚ(⊤) = 0`：`ℚ` 的理想类群平凡，所以 `Cl_⊤ = I(⊤)/P_⊤` 平凡，
  非主特征集为空，平方和为空和；
- `主项_ℚ(⊤) = ζ_ℚ(2)`：`h_⊤ = 1`、`E_⊤ = 1`、`η_⊤ = 0`。

把所有 `⊤` 相关的量都算出来，是这一节的技术核心。 -/

/-- **与 `𝔮 = ⊤` 互素是空条件**：没有素理想整除单位理想 `⊤ = 1`。 -/
theorem std_isCoprimeTo_top
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : IsCoprimeTo K ⊤ I := by
  intro p hp
  exfalso
  obtain ⟨J, hJ⟩ := hp
  have hle : (⊤ : Ideal (𝓞 K)) ≤ p.asIdeal := by
    calc (⊤ : Ideal (𝓞 K)) = p.asIdeal * J := hJ
      _ ≤ p.asIdeal := Ideal.mul_le_right
  exact p.isPrime.ne_top (eq_top_iff.mpr hle)

/-- `I(⊤)` 是全体可逆分式理想。 -/
theorem std_Ifrac_top : Ifrac K ⊤ = ⊤ := by
  rw [eq_top_iff]
  intro I _
  exact std_isCoprimeTo_top K I

/-- **`α ≡ 1 (mod ⊤)` 是空条件**。 -/
theorem std_isOneMod_top (α : K) : IsOneMod K ⊤ α := by
  intro p hp
  exfalso
  obtain ⟨J, hJ⟩ := hp
  have hle : (⊤ : Ideal (𝓞 K)) ≤ p.asIdeal := by
    calc (⊤ : Ideal (𝓞 K)) = p.asIdeal * J := hJ
      _ ≤ p.asIdeal := Ideal.mul_le_right
  exact p.isPrime.ne_top (eq_top_iff.mpr hle)

/-- `U_⊤ = Kˣ`：模 `⊤` 的同余没有约束。 -/
theorem std_Uq_top : Uq K ⊤ = ⊤ := by
  rw [eq_top_iff]
  intro u _
  exact std_isOneMod_top K (u : K)

/-- `ℚ` 的理想类群平凡。

`𝓞 ℚ ≃+* ℤ`（`Rat.ringOfIntegersEquiv`），`ClassGroup.mulEquiv` 把 `ℤ` 的
类群搬到 `𝓞 ℚ` 上；`ℤ` 是主理想整环，其类群基数为 1。 -/
theorem std_classGroup_rat_subsingleton : Subsingleton (ClassGroup (𝓞 ℚ)) := by
  have hZ : Subsingleton (ClassGroup ℤ) := by
    have hcard := card_classGroup_eq_one (R := ℤ)
    exact Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  have e := ClassGroup.mulEquiv Rat.ringOfIntegersEquiv
  exact ⟨fun x y => e.injective (Subsingleton.elim (e x) (e y))⟩

/-- `ℚ` 的每个可逆分式理想都是主理想，即 `principalUnit` 满射。 -/
theorem std_principalUnit_rat_surjective : Function.Surjective (principalUnit ℚ) := by
  haveI : Subsingleton (ClassGroup (𝓞 ℚ)) := std_classGroup_rat_subsingleton
  intro I
  -- 类群平凡 ⇒ 每个分式理想的类都是 `1` ⇒ 它是主理想。
  have hmk : ClassGroup.mk ℚ I = 1 := Subsingleton.elim _ _
  have hp : (I : Submodule (𝓞 ℚ) ℚ).IsPrincipal := ClassGroup.mk_eq_one_iff.mp hmk
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal (I : Submodule (𝓞 ℚ) ℚ)
  have hI0 : (I : FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) ≠ 0 := units_val_ne_zero ℚ I
  -- 把主理想相等性从 `Submodule` 抬到 `FractionalIdeal`。
  have hx' : (I : FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ)
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) x := by
    apply Subtype.ext
    change (↑↑I : Submodule (𝓞 ℚ) ℚ) = ((FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) x :
      FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) : Submodule (𝓞 ℚ) ℚ)
    rw [FractionalIdeal.coe_spanSingleton]
    exact hx
  have hxne : x ≠ 0 := by
    have h0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) x ≠ 0 := by
      rw [← hx']
      exact hI0
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mp h0
  refine ⟨Units.mk0 x hxne, ?_⟩
  apply Units.ext
  show (principalUnit ℚ (Units.mk0 x hxne) : FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ)
      = (I : FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ)
  rw [show (principalUnit ℚ (Units.mk0 x hxne) : FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ)
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) x from rfl]
  exact hx'.symm

/-- `P_⊤ = ⊤`：模 `⊤` 的射线主理想就是全体主分式理想，
而 `ℚ` 上每个分式理想都主。 -/
theorem std_Pq_rat_top : Pq ℚ ⊤ = ⊤ := by
  rw [eq_top_iff]
  intro I _
  rw [show Pq ℚ ⊤ = Subgroup.map (principalUnit ℚ) (Uq ℚ ⊤) from rfl, Subgroup.mem_map]
  obtain ⟨u, hu⟩ := std_principalUnit_rat_surjective I
  exact ⟨u, by rw [std_Uq_top]; exact Subgroup.mem_top u, hu⟩

/-- **`Cl_⊤ = I(⊤)/P_⊤` 对 `ℚ` 是平凡群。** -/
theorem std_rayClassGroupStd_rat_top_subsingleton :
    Subsingleton (rayClassGroupStd ℚ ⊤) := by
  have h1 : rayClassGroupStd ℚ ⊤
      = (↥(Ifrac ℚ ⊤) ⧸ ((Pq ℚ ⊤).subgroupOf (Ifrac ℚ ⊤))) := rfl
  rw [h1, QuotientGroup.subsingleton_iff]
  rw [std_Pq_rat_top, std_Ifrac_top]
  exact Subgroup.top_subgroupOf ⊤

/-- **`Cl_⊤` 平凡 ⇒ 所有特征都是主特征。** -/
theorem std_rayCharStd_rat_top_subsingleton : Subsingleton (RayCharStd ℚ ⊤) := by
  haveI : Subsingleton (rayClassGroupStd ℚ ⊤) := std_rayClassGroupStd_rat_top_subsingleton
  refine ⟨fun χ ψ => ?_⟩
  apply MonoidHom.ext
  intro g
  rw [Subsingleton.elim g 1]
  simp

/-- **`S_ℚ(⊤) = 0`**：非主特征集为空，平方和为空和。 -/
theorem SKStd_rat_top : SKStd ℚ ⊤ = 0 := by
  have hq : (⊤ : Ideal (𝓞 ℚ)) ≠ ⊥ := std_top_ne_bot ℚ
  haveI : Subsingleton (RayCharStd ℚ ⊤) := std_rayCharStd_rat_top_subsingleton
  rw [SKStd_eq_sum ℚ ⊤ hq]
  have hempty : nonPrincipalCharsStd ℚ ⊤ hq = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨χ, hχ⟩
    rw [mem_nonPrincipalCharsStd] at hχ
    exact hχ (Subsingleton.elim χ 1)
  rw [hempty]
  simp

/-- `⊤` 没有素因子。 -/
theorem std_primeDivs_rat_top : primeDivs ℚ (⊤ : Ideal (𝓞 ℚ)) = ∅ := by
  unfold primeDivs
  rw [show (⊤ : Ideal (𝓞 ℚ)) = 1 from (Ideal.one_eq_top).symm,
    UniqueFactorizationMonoid.factors_one]
  simp

/-- `E_⊤ = ∏_{𝔭∣⊤}(1 − 1/(N𝔭)²) = 1`（空乘积）。 -/
theorem std_eulerFactor_rat_top : eulerFactor ℚ ⊤ = 1 := by
  unfold eulerFactor
  rw [std_primeDivs_rat_top]
  simp

/-- `φ_ℚ(⊤) = |(𝓞 ℚ / ⊤)^×| = 1`（零环的单位群平凡）。 -/
theorem std_eulerPhi_rat_top : eulerPhi ℚ ⊤ = 1 := by
  unfold eulerPhi
  haveI : Subsingleton (𝓞 ℚ ⧸ (⊤ : Ideal (𝓞 ℚ))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩, ⟨1⟩⟩

/-- `Σ_⊤ = 0`（空和）。 -/
theorem std_sigmaQ_rat_top : sigmaQ ℚ ⊤ = 0 := by
  unfold sigmaQ
  rw [std_primeDivs_rat_top]
  simp

/-- `h_⊤ = |Cl_⊤| = 1`。 -/
theorem std_rayClassNumberStd_rat_top : rayClassNumberStd ℚ ⊤ = 1 := by
  unfold rayClassNumberStd
  exact Nat.card_eq_one_iff_unique.mpr ⟨std_rayClassGroupStd_rat_top_subsingleton, ⟨1⟩⟩

/-- `η_⊤ = λ_ℚ·(φ_ℚ(⊤)/N⊤)·(log N⊤ + Σ_⊤) = 0`。 -/
theorem std_eta_rat_top : eta ℚ ⊤ = 0 := by
  unfold eta
  rw [std_eulerPhi_rat_top, std_sigmaQ_rat_top, Ideal.absNorm_top, Nat.cast_one, Real.log_one]
  norm_num

/-- **`主项_ℚ(⊤) = ζ_ℚ(2)`**。 -/
theorem mainTermStd_rat_top : mainTermStd ℚ ⊤ = zetaTwo ℚ := by
  rw [mainTermStd_eq_hzeta_minus_eta, std_rayClassNumberStd_rat_top,
    std_eulerFactor_rat_top, std_eta_rat_top]
  norm_num

/-! ## 四、`Theorem11StdEstimates` 无法无条件成立

把上一节的两个值代进 `theorem11StdEstimates_top_eq`，就得到
「`Theorem11StdEstimates ℚ` ⇒ `ζ_ℚ(2) = 0`」。而 `ζ_ℚ(2) = π²/6 ≠ 0`
是标准事实；本文件把「只差这一条」形式化出来。 -/

/-- **`Theorem11StdEstimates ℚ` 推出 `ζ_ℚ(2) = 0`。** -/
theorem theorem11StdEstimates_rat_imp_zetaTwo_eq_zero
    (h : Theorem11StdEstimates ℚ) : zetaTwo ℚ = 0 := by
  have htop := theorem11StdEstimates_top_eq ℚ h
  rw [SKStd_rat_top, mainTermStd_rat_top] at htop
  exact htop.symm

/-- **只要 `ζ_ℚ(2) ≠ 0`，`Theorem11StdEstimates ℚ` 就是假的。**

`ζ_ℚ(2) = π²/6 ≠ 0`，所以这条定理的实际含义是：本工程里的
`Theorem11StdEstimates`（没有 `N𝔮 ≥ Q₀` 阈值）**是一个假命题**，
不能作为定理证出来。论文的定理 1.1 只要求 `N𝔮 ≥ Q₀`，没有这个毛病。 -/
theorem not_theorem11StdEstimates_rat_of_zetaTwo_ne
    (h : zetaTwo ℚ ≠ 0) : ¬ Theorem11StdEstimates ℚ :=
  fun hE => h (theorem11StdEstimates_rat_imp_zetaTwo_eq_zero hE)

/-! ## 五、修正版：把论文本来就有的阈值 `Q₀` 加回去

`Theorem11StdEstimates` 的问题只在「对所有 `𝔮 ≠ 0`」——`N𝔮 = 1` 时
`log N𝔮 = 0`，四项估计退化成精确等式。论文的定理 1.1 本来就带阈值
`Q₀ ≤ N𝔮`（`Q₀` 可以取 `exp 2`），`N𝔮 = 1` 根本不在讨论范围内。

下面把修正版写成具名命题 `Theorem11StdEstimatesThreshold`（多一个 `Q₀ ≥ 2`
和前提 `Q₀ ≤ N𝔮`），并证明它足以推出定理 1.1 的结论。这条命题才是
「最后一个缺口」应有的形状：原来的 `Theorem11StdEstimates` 太强、是假的，
修正版和论文一致、不退化。 -/

/-- **修正版四项估计（带阈值 `Q₀`）**。

与 `Theorem11StdEstimates` 的唯一区别：`∀ q ≠ ⊥` 改成
`∀ q ≠ ⊥, Q₀ ≤ N𝔮 → ...`，并多要求 `2 ≤ Q₀`。
这样 `N𝔮 = 1` 处的退化精确等式不再被要求。 -/
def Theorem11StdEstimatesThreshold : Prop :=
  ∃ C1 C2 C3 C4 Q0 : ℝ, 0 < C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧ 0 ≤ C4 ∧ 2 ≤ Q0 ∧
    ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
      ∃ I1 I2 I3 I4 : ℝ,
        SKStd K q = I1 + I2 + I3 + I4 ∧
        |I1 - mainTermStd K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ)

/-- **原（过强）估计推出修正版**：阈值取 `Q₀ = 2` 即可。 -/
theorem theorem11StdEstimatesThreshold_of_estimates
    (h : Theorem11StdEstimates K) : Theorem11StdEstimatesThreshold K := by
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hest⟩ := h
  exact ⟨C1, C2, C3, C4, 2, hC1, hC2, hC3, hC4, le_refl 2,
    fun q hq _hQ => hest q hq⟩

/-- **修正版估计 ⇒ 定理 1.1 的结论**。

证明与 `theorem_1_1_std_of_estimates` 相同（`error_accumulation_log` 合并误差），
只是阈值取 `max Q₀ (exp 2)`：`N𝔮 ≥ exp 2` 保证 `log N𝔮 ≥ 2 ≥ 1`。 -/
theorem theorem11StdConclusion_of_threshold [IsTotallyComplex K]
    (_hfin : Module.finrank ℚ K = 2) (h : Theorem11StdEstimatesThreshold K) :
    Theorem11StdConclusion K := by
  obtain ⟨C1, C2, C3, C4, Q0, hC1, hC2, hC3, hC4, hQ0, hest⟩ := h
  refine ⟨C1 + C2 + C3 + C4 + 1, by linarith, max Q0 (Real.exp 2), ?_, ?_⟩
  · exact le_trans hQ0 (le_max_left _ _)
  · intro q hq hQ
    -- 阈值足够大，四项估计可用。
    have hQ0' : Q0 ≤ (Ideal.absNorm q : ℝ) := le_trans (le_max_left _ _) hQ
    obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := hest q hq hQ0'
    -- `N𝔮 ≥ exp 2` 保证 `log N𝔮 ≥ 1`。
    have hL : 1 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      have hexp : Real.exp 2 ≤ (Ideal.absNorm q : ℝ) := le_trans (le_max_right _ _) hQ
      have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      have hlog : Real.log (Real.exp 2) ≤ Real.log (Ideal.absNorm q : ℝ) :=
        Real.log_le_log hpos hexp
      rw [Real.log_exp] at hlog
      linarith
    have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by linarith
    have hmain : |SKStd K q - mainTermStd K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) :=
      error_accumulation_log (SKStd K q) (mainTermStd K q) I1 I2 I3 I4
        C1 C2 C3 C4 _ hS h1 h2 h3 h4 hL
    calc |SKStd K q - mainTermStd K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) := hmain
      _ ≤ (C1 + C2 + C3 + C4 + 1) * Real.log (Ideal.absNorm q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          linarith

/-- **修正版估计 ⇒ 定理 1.1 的完整陈述**（`[IsTotallyComplex K]`、
`finrank ℚ K = 2` 作为结论内部的前提保留，与 `theorem_1_1_std_of_estimates_full`
逐字对应）。 -/
theorem theorem_1_1_std_of_threshold (h : Theorem11StdEstimatesThreshold K) :
    Theorem11StdStatement K := by
  intro hTC hfin
  letI := hTC
  exact theorem11StdConclusion_of_threshold K hfin h

/-! ## 六、公理审计

预期只出现 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`，
**不应出现 `sorryAx`**——本文件没有用任何 `sorry` / `admit` / 自定义公理。 -/

#print axioms theorem11StdEstimates_iff_uniform_bound
#print axioms theorem11StdEstimates_top_eq
#print axioms not_theorem11StdEstimates_of_top_ne
#print axioms std_Pq_rat_top
#print axioms std_rayClassGroupStd_rat_top_subsingleton
#print axioms SKStd_rat_top
#print axioms mainTermStd_rat_top
#print axioms theorem11StdEstimates_rat_imp_zetaTwo_eq_zero
#print axioms not_theorem11StdEstimates_rat_of_zetaTwo_ne
#print axioms theorem11StdEstimatesThreshold_of_estimates
#print axioms theorem11StdConclusion_of_threshold
#print axioms theorem_1_1_std_of_threshold

end RayClassHeckeMoment
