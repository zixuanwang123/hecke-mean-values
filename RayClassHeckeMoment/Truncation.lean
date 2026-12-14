import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.MainTerm
import RayClassHeckeMoment.SmallLemmas

/-! # `Truncation`：双截断恒等式与定理 1.1 的 `SK` 表述 -/

open scoped ComplexConjugate


/-
# 双截断恒等式（论文 §4，式 (4.2)）

论文的核心恒等式。对每个非主特征 `χ`，把 `L_K(1,χ)` 在两个**不同**截断点处分解：

```
L_K(1, χ)       = P_χ(Y) + R_χ(Y)            （截断点 Y = Q(log Q)^4）
conj L_K(1, χ)  = conj P_χ(X) + conj R_χ(X)  （截断点 X = Q/(8B_K)）
```

相乘并对非主特征求和，得

```
S_K(𝔮) = I_1 + I_2 + I_3 + I_4
```

其中

```
I_1 = Σ_{χ≠1} P_χ(Y)·conj P_χ(X)
I_2 = Σ_{χ≠1} P_χ(Y)·conj R_χ(X)
I_3 = Σ_{χ≠1} R_χ(Y)·conj P_χ(X)
I_4 = Σ_{χ≠1} R_χ(Y)·conj R_χ(X)
```

**关键在于两个因子用了不同的截断点**：`Y` 很大（尾项小），`X = Q/(8B_K)` 很小
（配合引理 2.2 的短范数唯一性做对角化）。若两边都用同一个截断点，
`I_1` 会是全范围平方和，无法对角化——这就是「双截断」的意义。

本文件把这个恒等式作为**纯代数事实**证出来。
-/

namespace RayClassHeckeMoment


/-- 复数的模平方等于 `z · conj z` 的实部。 -/
theorem normSq_eq_re_mul_conj (z : ℂ) :
    Complex.normSq z = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.mul_conj]
  simp

/-- **双截断恒等式**（论文 §4 式 (4.2)）。

给定一组非主特征 `s`，以及每个特征在两处截断点的分解数据：
- `L χ = PY χ + RY χ`（截断点 `Y`）
- `conj (L χ) = conj (PX χ) + conj (RX χ)`（截断点 `X`）

则 `Σ_{χ∈s} |L χ|² = I_1 + I_2 + I_3 + I_4`。 -/
theorem double_truncation {ι : Type*} (s : Finset ι)
    (L PX PY RX RY : ι → ℂ)
    (hY : ∀ χ ∈ s, L χ = PY χ + RY χ)
    (hX : ∀ χ ∈ s, (starRingEnd ℂ) (L χ) =
      (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ)) :
    ∑ χ ∈ s, Complex.normSq (L χ) =
      (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re +
      (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re +
      (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re +
      (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re := by
  -- 先在 ℂ 里证恒等式：`L·conj L` 展开成四项
  have hC : ∀ χ ∈ s, L χ * (starRingEnd ℂ) (L χ) =
      PY χ * (starRingEnd ℂ) (PX χ) + PY χ * (starRingEnd ℂ) (RX χ) +
        RY χ * (starRingEnd ℂ) (PX χ) + RY χ * (starRingEnd ℂ) (RX χ) := by
    intro χ hχ
    rw [hX χ hχ, hY χ hχ]
    ring
  -- 逐项换成模平方
  have hterm : ∀ χ ∈ s, Complex.normSq (L χ) =
      (PY χ * (starRingEnd ℂ) (PX χ) + PY χ * (starRingEnd ℂ) (RX χ) +
        RY χ * (starRingEnd ℂ) (PX χ) + RY χ * (starRingEnd ℂ) (RX χ)).re := by
    intro χ hχ
    rw [normSq_eq_re_mul_conj, hC χ hχ]
  rw [Finset.sum_congr rfl hterm]
  -- 实部与加法、求和都可交换
  rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, Complex.re_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp

end RayClassHeckeMoment

/-
# `I_1` 的对角化（论文 §5）

论文式 (5.1)：

```
I_1 = h_𝔮 · Σ_C U_C(X)·U_C(Y) − H_𝔮(X)·H_𝔮(Y)
```

其中 `U_C(T) = Σ_{𝔞∈C, N𝔞≤T} 1/N𝔞`，`H_𝔮(T) = Σ_C U_C(T)`。

## 两个关键步骤

**第一步（特征正交）**：`P_χ(T) = Σ_C U_C(T)·χ(C)`，由
`Σ_χ χ(𝔞)conj χ(𝔟) = h_𝔮·δ_{𝔞,𝔟}` 得

```
Σ_χ P_χ(Y)·conj P_χ(X) = h_𝔮·Σ_C U_C(X)·U_C(Y)
```

取 `χ ≠ 1` 的部分即论文式 (5.1)。

**第二步（引理 2.2）**：每个射线类中至多一个范数 ≤ X 的整理想，所以

```
U_C(X)² = Σ_{𝔞∈C, N𝔞≤X} 1/(N𝔞)²
```

特征正交性与特征群有限性都是标准定理，按约定作为前提引入。
-/

namespace RayClassHeckeMoment


/-- **特征正交导出 `I_1` 的对角化**（论文式 (5.1) 的核心）。

```
Σ_χ (Σ_a uY a · χ(a)) · conj(Σ_b uX b · χ(b)) = |G| · Σ_a uY a · conj(uX a)
```

取 `χ ≠ 1` 的部分即论文式 (5.1)。 -/
theorem char_sum_diagonalization {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)]
    (uX uY : G → ℂ)
    (horth : ∀ a b : G,
      ∑ χ : G →* ℂˣ, (χ a : ℂ) * (starRingEnd ℂ) ((χ b : ℂ))
        = if a = b then (Fintype.card G : ℂ) else 0) :
    ∑ χ : G →* ℂˣ,
        (∑ a : G, uY a * (χ a : ℂ)) *
          (starRingEnd ℂ) (∑ b : G, uX b * (χ b : ℂ))
      = (Fintype.card G : ℂ) * ∑ a : G, uY a * (starRingEnd ℂ) (uX a) := by
  -- 共轭拉进求和
  have hconj : ∀ χ : G →* ℂˣ,
      (starRingEnd ℂ) (∑ b : G, uX b * (χ b : ℂ))
        = ∑ b : G, (starRingEnd ℂ) (uX b) * (starRingEnd ℂ) ((χ b : ℂ)) := by
    intro χ
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => map_mul _ _ _
  simp only [hconj]
  -- 展开成双重和
  have hexp : ∀ χ : G →* ℂˣ,
      (∑ a : G, uY a * (χ a : ℂ)) *
          (∑ b : G, (starRingEnd ℂ) (uX b) * (starRingEnd ℂ) ((χ b : ℂ)))
        = ∑ a : G, ∑ b : G,
            (uY a * (starRingEnd ℂ) (uX b)) * ((χ a : ℂ) * (starRingEnd ℂ) ((χ b : ℂ))) := by
    intro χ
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [hexp]
  -- 交换求和次序至 ∑_a ∑_b ∑_χ
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  -- 内层用正交关系
  rw [Finset.sum_congr rfl (fun b _ => by rw [← Finset.mul_sum, horth a b])]
  -- 只剩对角项
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl]; ring
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- **引理 2.2 的推论**：若一个有限集至多含一个元素，则和的平方等于平方和。

即 `U_C(X)² = Σ_{𝔞∈C, N𝔞≤X} 1/(N𝔞)²`——「每个射线类至多一个短理想」的直接后果。 -/
theorem sq_sum_of_card_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : s.card ≤ 1) : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  rw [Finset.card_le_one] at h
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
  · simp
  · have hs : s = {a} := by
      ext b
      simp only [Finset.mem_singleton]
      exact ⟨fun hb => h b hb a ha, fun hb => hb ▸ ha⟩
    rw [hs]
    simp

end RayClassHeckeMoment

/-
# `δ` 项的抵消（论文 §5，式 (5.3)–(5.5)）

论文第 502–514 行。由引理 2.1 的 Abel 分部求和，对每个射线类 `C` 一致地有

```
U_C(Y) = U_C(X) + δ + e_C,    δ = c_𝔮·log(Y/X)（与 C 无关）,   e_C = O_K(Q⁻¹)
```

代入式 (5.1) `I_1 = h_𝔮 Σ_C U_C(X)U_C(Y) − H_𝔮(X)H_𝔮(Y)`，展开后 `δ` 的系数是

```
h_𝔮·δ·Σ_C U_C(X) − H(X)·h_𝔮·δ = h_𝔮·δ·H(X) − h_𝔮·δ·H(X) = 0
```

**完全抵消**（论文第 508 行）。剩余：

```
h_𝔮 Σ_C U_C(X)² − H(X)²  +  h_𝔮 Σ_C U_C(X)e_C − H(X) Σ_C e_C
```

前两项用引理 2.2 的平方坍缩化成主项，后两项是 `O_K(log Q)` 的误差。
-/

namespace RayClassHeckeMoment

/-- 求和展开：`Σ (uX + δ + e) = Σ uX + |s|·δ + Σ e`。 -/
theorem sum_add_delta_add {ι : Type*} (s : Finset ι) (uX e : ι → ℂ) (δ : ℂ) :
    ∑ i ∈ s, (uX i + δ + e i)
      = (∑ i ∈ s, uX i) + (s.card : ℂ) * δ + ∑ i ∈ s, e i := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- 加权求和展开：`Σ uX·(uX + δ + e) = Σ uX² + δ·Σ uX + Σ uX·e`。 -/
theorem sum_mul_add_delta_add {ι : Type*} (s : Finset ι) (uX e : ι → ℂ) (δ : ℂ) :
    ∑ i ∈ s, uX i * (uX i + δ + e i)
      = (∑ i ∈ s, (uX i) ^ 2) + δ * (∑ i ∈ s, uX i) + ∑ i ∈ s, uX i * e i := by
  have hterm : ∀ i ∈ s, uX i * (uX i + δ + e i) = (uX i) ^ 2 + δ * uX i + uX i * e i := by
    intro i _; ring
  calc ∑ i ∈ s, uX i * (uX i + δ + e i)
      = ∑ i ∈ s, ((uX i) ^ 2 + δ * uX i + uX i * e i) := Finset.sum_congr rfl hterm
    _ = (∑ i ∈ s, (uX i) ^ 2) + (∑ i ∈ s, δ * uX i) + (∑ i ∈ s, uX i * e i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i ∈ s, (uX i) ^ 2) + δ * (∑ i ∈ s, uX i) + (∑ i ∈ s, uX i * e i) := by
        rw [Finset.mul_sum]

/-- **`δ` 项完全抵消**（论文 §5 第 508 行）。

```
h·Σ_C U_C(X)(U_C(X)+δ+e_C) − H(X)·Σ_C (U_C(X)+δ+e_C)
  = h·Σ_C U_C(X)² − H(X)²  +  h·Σ_C U_C(X)e_C − H(X)·Σ_C e_C
```

两端都**不含 `δ`**。 -/
theorem I1_delta_cancellation {ι : Type*} (s : Finset ι) (h : ℂ)
    (uX e : ι → ℂ) (δ : ℂ)
    (hcard : h = (s.card : ℂ)) :
    h * (∑ i ∈ s, uX i * (uX i + δ + e i))
        - (∑ i ∈ s, uX i) * (∑ i ∈ s, (uX i + δ + e i))
      = h * (∑ i ∈ s, (uX i) ^ 2) - (∑ i ∈ s, uX i) ^ 2
        + h * (∑ i ∈ s, uX i * e i) - (∑ i ∈ s, uX i) * (∑ i ∈ s, e i) := by
  rw [sum_add_delta_add, sum_mul_add_delta_add, hcard]
  ring

end RayClassHeckeMoment

/-
# 主项的纤维重排（论文式 (5.5)）

论文第 496–521 行的最后一步：把**按射线类**的求和重排成**按理想**的求和。

```
h_𝔮 Σ_C U_C(X)²
  = h_𝔮 Σ_C Σ_{𝔞∈C, N𝔞≤X} 1/(N𝔞)²     （引理 2.2 的平方坍缩）
  = h_𝔮 Σ_{(𝔞,𝔮)=1, N𝔞≤X} 1/(N𝔞)²     （纤维重排）
```

右端正是论文式 (5.5) 的主项。

本文件给出**纤维重排**这一步的纯组合内容：
设 `cls : ι → G` 把每个理想映到它的射线类，`f` 是权函数。
若每个类中至多一个元素（引理 2.2 的结论），则

```
Σ_{C∈G} (Σ_{i : cls i = C} f i)² = Σ_{i} (f i)²
```
-/

namespace RayClassHeckeMoment

/-- **纤维重排 + 平方坍缩**（论文式 (5.5) 的主项）。

设 `cls : ι → G` 是理想到射线类的映射，`f` 是权函数。
若每个纤维 `{i : cls i = C}` 至多一个元素（引理 2.2），
则按类求和的平方和等于按理想求和的平方和。 -/
theorem class_sq_sum_rearrange {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (cls : ι → G) (f : ι → ℝ)
    (hfib : ∀ C : G, (Finset.univ.filter (fun i => cls i = C)).card ≤ 1) :
    ∑ C : G, (∑ i ∈ Finset.univ.filter (fun i => cls i = C), f i) ^ 2
      = ∑ i : ι, (f i) ^ 2 := by
  -- 第一步：每个类内部用平方坍缩
  have h1 : ∀ C : G,
      (∑ i ∈ Finset.univ.filter (fun i => cls i = C), f i) ^ 2
        = ∑ i ∈ Finset.univ.filter (fun i => cls i = C), (f i) ^ 2 :=
    fun C => sq_sum_of_card_le_one _ f (hfib C)
  rw [Finset.sum_congr rfl (fun C _ => h1 C)]
  -- 第二步：把过滤求和写成指示函数求和
  simp only [Finset.sum_filter]
  -- 第三步：交换求和次序
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  -- 每个 `i` 只对自己的那个类有贡献
  rw [Finset.sum_eq_single (cls i)]
  · simp
  · intro C _ hC
    rw [if_neg (fun h => hC h.symm)]
  · intro h
    exact absurd (Finset.mem_univ (cls i)) h

/-- 复数版的纤维重排：按类求和的平方等于按理想求和的平方（无 `h_𝔮` 因子）。 -/
theorem class_sq_sum_rearrange_complex {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (cls : ι → G) (f : ι → ℝ) (uX : G → ℂ)
    (hU : ∀ C, uX C = ((∑ i ∈ Finset.univ.filter (fun i => cls i = C), f i : ℝ) : ℂ))
    (hfib : ∀ C : G, (Finset.univ.filter (fun i => cls i = C)).card ≤ 1) :
    ∑ C : G, (uX C) ^ 2 = ((∑ i : ι, (f i) ^ 2 : ℝ) : ℂ) := by
  have hreal := class_sq_sum_rearrange cls f hfib
  have hstep : ∑ C : G, (uX C) ^ 2
      = ((∑ C : G, (∑ i ∈ Finset.univ.filter (fun i => cls i = C), f i) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro C _
    rw [hU C]
    push_cast
    ring
  rw [hstep, hreal]

/-- **论文式 (5.5) 的完整主项**。

把 `U_C(Y) = U_C(X) + δ + e_C` 代入 `I_1` 后：
`δ` 项抵消（`I1_delta_cancellation`），主项经纤维重排
（`class_sq_sum_rearrange_complex`）从按类求和变成按理想求和：

```
I_1 = h_𝔮 Σ_{(𝔞,𝔮)=1, N𝔞≤X} 1/(N𝔞)² − H_𝔮(X)² + (误差项)
```

误差项为 `h_𝔮 Σ_C U_C(X)e_C − H_𝔮(X)Σ_C e_C`。 -/
theorem I1_final {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (cls : ι → G) (f : ι → ℝ) (uX : G → ℂ) (e : G → ℂ) (δ : ℂ) (h : ℂ)
    (hcard : h = (Fintype.card G : ℂ))
    (hU : ∀ C, uX C = ((∑ i ∈ Finset.univ.filter (fun i => cls i = C), f i : ℝ) : ℂ))
    (hfib : ∀ C : G, (Finset.univ.filter (fun i => cls i = C)).card ≤ 1) :
    h * (∑ C : G, uX C * (uX C + δ + e C))
        - (∑ C : G, uX C) * (∑ C : G, (uX C + δ + e C))
      = h * ((∑ i : ι, (f i) ^ 2 : ℝ) : ℂ) - (∑ C : G, uX C) ^ 2
        + h * (∑ C : G, uX C * e C) - (∑ C : G, uX C) * (∑ C : G, e C) := by
  rw [I1_delta_cancellation Finset.univ h uX e δ hcard,
    class_sq_sum_rearrange_complex cls f uX hU hfib]

end RayClassHeckeMoment

/-
# `I_2` 的 `J_2` 正交展开（论文第 564–580 行）

## 论文的式子

```
J_2(x) = Σ_{χ≠1} P_χ(Y) · conj(A(x,χ) − A(X,χ))
       = h_𝔮 Σ_{N𝔞≤Y} (M_{[𝔞]}(x) − M_{[𝔞]}(X))/N𝔞
         − H_𝔮(Y)(M_𝔮(x) − M_𝔮(X))
```

## 怎么得到

`char_sum_diagonalization` 给出**全特征和**（含主特征）：

```
Σ_χ (Σ_a uY a · χ(a)) · conj(Σ_b uX b · χ(b)) = |G| · Σ_a uY a · conj(uX a)
```

取 `uY a = [N𝔞≤Y]/N𝔞`、`uX b = M_{[𝔟]}(x) − M_{[𝔟]}(X)`（实数），左边是 `J_2` 的全和。

再减去主特征 `χ = 1` 那一项。`uX` 实值时 `conj uX = uX`，主特征项是

```
(Σ_a uY a) · (Σ_b uX b) = H_𝔮(Y) · (M_𝔮(x) − M_𝔮(X))
```

减掉即得 `J_2`。
-/

namespace RayClassHeckeMoment


/-- 从全特征和里去掉主特征 `χ = 1`。

```
Σ_{χ≠1} f χ = (Σ_χ f χ) − f 1
```

用 `Finset.sum_erase_eq_sub`（`a ∈ s` 时 `∑ x ∈ s.erase a, f x = ∑ x ∈ s, f x - f a`）。 -/
theorem sum_erase_one_eq_sub {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (f : (G →* ℂˣ) → ℂ) :
    ∑ χ ∈ Finset.univ.erase (1 : G →* ℂˣ), f χ = (∑ χ, f χ) - f 1 :=
  Finset.sum_erase_eq_sub (Finset.mem_univ _)

/-- 主特征项的显式形式：`(Σ uY) · conj(Σ uX)`。 -/
theorem principal_term_eq {G : Type*} [CommGroup G] [Fintype G]
    (uX uY : G → ℂ) :
    (∑ a : G, uY a * (((1 : G →* ℂˣ) a : ℂ))) *
        (starRingEnd ℂ) (∑ b : G, uX b * (((1 : G →* ℂˣ) b : ℂ)))
      = (∑ a : G, uY a) * (starRingEnd ℂ) (∑ b : G, uX b) := by
  simp

/-- **`J_2` 的正交展开**（论文第 564–580 行的代数部分）。

```
Σ_{χ≠1} (Σ_a uY a · χ(a)) · conj(Σ_b uX b · χ(b))
  = h_𝔮 · Σ_a uY a · conj(uX a)  −  (Σ_a uY a) · conj(Σ_b uX b)
```

取 `uY a = [N𝔞≤Y]/N𝔞`、`uX b = M_{[𝔟]}(x) − M_{[𝔟]}(X)` 即论文的 `J_2`。 -/
theorem J2_expansion {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (uX uY : G → ℂ)
    (horth : ∀ a b : G,
      ∑ χ : G →* ℂˣ, (χ a : ℂ) * (starRingEnd ℂ) ((χ b : ℂ))
        = if a = b then (Fintype.card G : ℂ) else 0) :
    ∑ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
        (∑ a : G, uY a * (χ a : ℂ)) *
          (starRingEnd ℂ) (∑ b : G, uX b * (χ b : ℂ))
      = (Fintype.card G : ℂ) * (∑ a : G, uY a * (starRingEnd ℂ) (uX a))
        - (∑ a : G, uY a) * (starRingEnd ℂ) (∑ b : G, uX b) := by
  rw [sum_erase_one_eq_sub, char_sum_diagonalization uX uY horth, principal_term_eq]

/-- **`J_2` 在 `uX` 取实值时的最终形式**（论文的式子）。

`uX` 实值时 `conj(uX a) = uX a`、`conj(Σ uX) = Σ uX`，所以

```
Σ_{χ≠1} (Σ_a uY a · χ(a)) · conj(Σ_b uX b · χ(b))
  = h_𝔮 · Σ_a uY a · uX a  −  (Σ_a uY a) · (Σ_b uX b)
```

右端第二项就是 `H_𝔮(Y)(M_𝔮(x) − M_𝔮(X))`。 -/
theorem J2_expansion_real {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (uX uY : G → ℂ)
    (hXreal : ∀ a : G, starRingEnd ℂ (uX a) = uX a)
    (horth : ∀ a b : G,
      ∑ χ : G →* ℂˣ, (χ a : ℂ) * (starRingEnd ℂ) ((χ b : ℂ))
        = if a = b then (Fintype.card G : ℂ) else 0) :
    ∑ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
        (∑ a : G, uY a * (χ a : ℂ)) *
          (starRingEnd ℂ) (∑ b : G, uX b * (χ b : ℂ))
      = (Fintype.card G : ℂ) * (∑ a : G, uY a * uX a)
        - (∑ a : G, uY a) * (∑ b : G, uX b) := by
  rw [J2_expansion uX uY horth]
  have h1 : ∑ a : G, uY a * (starRingEnd ℂ) (uX a) = ∑ a : G, uY a * uX a :=
    Finset.sum_congr rfl fun a _ => by rw [hXreal a]
  have h2 : (starRingEnd ℂ) (∑ b : G, uX b) = ∑ b : G, uX b := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => hXreal b
  rw [h1, h2]

end RayClassHeckeMoment

open Ideal NumberField


/-
# 定理 1.1 的完整陈述

本文件给出论文定理 1.1 的完整 Lean 陈述。

## 结构

定理的**结论侧**全部用已定义的对象表达：

```
mainTerm K q = h_𝔮·ζ_K(2)·∏_{𝔭∣𝔮}(1 − 1/(N𝔭)²)
             − λ_K²·(φ_K(𝔮)/Q)²·(log Q + Σ_𝔮)²
```

（见 `MainTerm.lean`，各分量 `rayClassNumber`、`zetaTwo`、`eulerFactor`、
`lambdaK`、`eulerPhi`、`sigmaQ` 都在前面文件中定义并验证。）

**前提侧**是论文的四个中间估计——它们由引理 2.1（格点计数）与模块 G
（Euler 乘积）得到，本工程尚未证明，故以显式前提形式引入。

## 结论形式

```
∃ C > 0, ∃ Q₀ ≥ 2, ∀ 𝔮 ≠ 0, Q₀ ≤ N𝔮 → |S_K(𝔮) − mainTerm(𝔮)| ≤ C·log N𝔮
```

这正是「显式存在量词」形式，不是渐近记号。
-/



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **论文的 `S_K(𝔮)`**：非主特征 `L_K(1,χ)` 的二次矩。

`chars` 是参与求和的射线类特征集（论文里是全部非主特征），
`LK` 是 `χ ↦ L_K(1,χ)`。 -/
noncomputable def SK (q : Ideal (𝓞 K)) (chars : Finset (RayChar K q))
    (LK : RayChar K q → ℂ) : ℝ :=
  ∑ χ ∈ chars, ‖LK χ‖ ^ 2

/-- `S_K(𝔮) ≥ 0`。 -/
theorem SK_nonneg (q : Ideal (𝓞 K)) (chars : Finset (RayChar K q))
    (LK : RayChar K q → ℂ) : 0 ≤ SK K q chars LK :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- `S_K(𝔮) = 0` 当且仅当所有参与求和的特征都有 `L_K(1,χ) = 0`。 -/
theorem SK_eq_zero_iff (q : Ideal (𝓞 K)) (chars : Finset (RayChar K q))
    (LK : RayChar K q → ℂ) :
    SK K q chars LK = 0 ↔ ∀ χ ∈ chars, LK χ = 0 := by
  unfold SK
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  constructor
  · intro h χ hχ
    have := h χ hχ
    have h2 : ‖LK χ‖ ^ 2 = 0 := this
    have : ‖LK χ‖ = 0 := by nlinarith [norm_nonneg (LK χ)]
    exact norm_eq_zero.mp this
  · intro h χ hχ
    rw [h χ hχ]
    simp

/-- 空特征集时 `S_K(𝔮) = 0`（退化情形）。 -/
theorem SK_empty (q : Ideal (𝓞 K)) (LK : RayChar K q → ℂ) :
    SK K q ∅ LK = 0 := by
  simp [SK]

end RayClassHeckeMoment

/-
# 定理 1.1（用 `SK` 定义的形式）

论文定义的二阶矩是

```
S_K(𝔮) = Σ_{χ ∈ chars} |L_K(1,χ)|²
```

（`SK K q chars LK`）。本文件把定理 1.1 的被估计对象从裸参数换成这个定义。

结论形式与 `theorem_1_1` 相同：

```
∃ C > 0, ∃ Q₀ ≥ 2, ∀ 𝔮 ≠ 0, Q₀ ≤ N𝔮 → |S_K(𝔮) − mainTerm(𝔮)| ≤ C·log N𝔮
```

区别只在于 `S_K(𝔮)` 现在是**定义出来的**二阶矩，而不是一个未加约束的函数。
-/



namespace RayClassHeckeMoment

/-- **定理 1.1**（以论文的四个中间估计为前提）。

若对每个非零真整理想 `𝔮`：

1. `S_K(𝔮) = I_1 + I_2 + I_3 + I_4`（双截断恒等式，论文式 (4.2)，**本工程已证**）
2. `|I_1 − mainTerm| ≤ C_1 log Q`（`I_1` 对角化 + 模块 G）
3. `|I_2| ≤ C_2 log Q`（尾项，论文引理 5.1）
4. `|I_3| ≤ C_3 / log Q`
5. `|I_4| ≤ C_4 / (log Q)²`

则存在只依赖 `K` 的常数 `C > 0` 与 `Q_0 ≥ 2`，使对所有 `N𝔮 ≥ Q_0`：

```
|S_K(𝔮) − mainTerm(𝔮)| ≤ C · log N𝔮
```

**注意**：前提 2–5 依赖引理 2.1 与模块 G，本工程未证；
本定理证明的是「论文的证明结构确实推出定理 1.1」。 -/
theorem theorem_1_1
    (K : Type*) [Field K] [NumberField K]
    (SK : Ideal (𝓞 K) → ℝ)
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hdecomp : ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        SK q = I1 + I2 + I3 + I4 ∧
        |I1 - mainTerm K q (hfin q hq)| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 / Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 / (Real.log (Ideal.absNorm q : ℝ)) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥),
        Q0 ≤ (Ideal.absNorm q : ℝ) →
        |SK q - mainTerm K q (hfin q hq)| ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  refine ⟨C1 + C2 + C3 + C4 + 1, by linarith, Real.exp 2, ?_, ?_⟩
  · -- `2 ≤ exp 2`，因为 `x + 1 ≤ exp x`
    have h := Real.add_one_le_exp 2
    linarith
  · intro q hq hQ
    obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := hdecomp q hq
    -- `log Q ≥ 1`
    have hL : 1 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      have hpos : (0:ℝ) < Real.exp 2 := Real.exp_pos 2
      have hlog : Real.log (Real.exp 2) ≤ Real.log (Ideal.absNorm q : ℝ) :=
        Real.log_le_log hpos hQ
      rw [Real.log_exp] at hlog
      linarith
    have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by linarith
    -- 误差合并
    have hmain := error_accumulation (SK q) (mainTerm K q (hfin q hq)) I1 I2 I3 I4
      C1 C2 C3 C4 (Real.log (Ideal.absNorm q : ℝ)) hS h1 h2 h3 h4 hL (le_of_lt hC1)
      hC2 hC3 hC4
    calc |SK q - mainTerm K q (hfin q hq)|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) := hmain
      _ ≤ (C1 + C2 + C3 + C4 + 1) * Real.log (Ideal.absNorm q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          linarith

end RayClassHeckeMoment

/-
# 论文的 `S_K(𝔮)`

论文定义

```
S_K(𝔮) = Σ_{χ ∈ Ĝ_𝔮, χ ≠ 1} |L_K(1, χ)|²
```

## 为什么用 `Finset` 而不是 `Fintype`

`Ĝ_𝔮 = Hom(Cl_𝔮, ℂ^×)` 作为函数空间，Mathlib **不能自动推出** `Fintype`——
函数空间 `G → ℂˣ` 一般无限，需要「有限群的每个特征取值都是单位根」这一步。

本工程用「显式给一个特征集 `chars : Finset (RayChar K q)`」绕开这个问题，
并注明论文里 `chars` 就是全部非主特征。
-/



namespace RayClassHeckeMoment

/-- **定理 1.1**（用 `SK` 定义的二阶矩）。

若对每个非零真整理想 `𝔮`，`S_K(𝔮)` 可分解为 `I_1+I_2+I_3+I_4` 且四项满足
论文的估计（引理 5.1 + 式 (5.5)），则渐近公式成立。

**注意**：四项估计依赖引理 2.1 与模块 G，本工程未证。 -/
theorem theorem_1_1_sk
    (K : Type*) [Field K] [NumberField K]
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (chars : (q : Ideal (𝓞 K)) → Finset (RayChar K q))
    (LK : (q : Ideal (𝓞 K)) → RayChar K q → ℂ)
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hdecomp : ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        SK K q (chars q) (LK q) = I1 + I2 + I3 + I4 ∧
        |I1 - mainTerm K q (hfin q hq)| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 / Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 / (Real.log (Ideal.absNorm q : ℝ)) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥),
        Q0 ≤ (Ideal.absNorm q : ℝ) →
        |SK K q (chars q) (LK q) - mainTerm K q (hfin q hq)|
          ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  -- 直接复用本文件的 `theorem_1_1`
  exact theorem_1_1 K (fun q => SK K q (chars q) (LK q)) hfin C1 C2 C3 C4
    hC1 hC2 hC3 hC4 hdecomp

/-- 定理 1.1 的结论把 `S_K(𝔮)` 换成 `SK` 后与 `theorem_1_1` 的结论形式等价。 -/
theorem theorem_1_1_sk_iff_statement
    (K : Type*) [Field K] [NumberField K]
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (chars : (q : Ideal (𝓞 K)) → Finset (RayChar K q))
    (LK : (q : Ideal (𝓞 K)) → RayChar K q → ℂ)
    (C : ℝ) (Q0 : ℝ) :
    (∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |SK K q (chars q) (LK q) - mainTerm K q (hfin q hq)|
          ≤ C * Real.log (Ideal.absNorm q : ℝ))
      ↔
    (∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |(∑ χ ∈ chars q, ‖LK q χ‖ ^ 2) - mainTerm K q (hfin q hq)|
          ≤ C * Real.log (Ideal.absNorm q : ℝ)) := by
  simp only [SK]

end RayClassHeckeMoment

/-
# 数学符号与 Lean 定义的对应表（机器可验证版）

本文件把「数学符号与 Lean 定义的对应表」做成 **Lean 定理**而不是文档表格——
每条对应关系都由内核检查，不会因为定义改动而悄悄失效。

## 论文方框公式

```
S_K(𝔮) = h_𝔮 ζ_K(2) ∏_{𝔭|𝔮} (1 − 1/(N𝔭)²)
          − λ_K² (φ_K(𝔮)/Q)² (log Q + Σ_𝔮)²
          + O_K(log Q)
```

本文件拆出右端每一项，与 Lean 名字逐条对上。
-/



namespace RayClassHeckeMoment

/-- **`λ_K`**（论文定义）：`2π h_K / (w_K √|D_K|)`，本工程取
`dedekindZeta_residue K`（Mathlib 的 Dedekind ζ 在 `s = 1` 的留数）。 -/
theorem lambdaK_eq (K : Type*) [Field K] [NumberField K] :
    lambdaK K = dedekindZeta_residue K := rfl

/-- **`ζ_K(2)`**：本工程取 `(dedekindZeta K 2).re`。 -/
theorem zetaTwo_eq (K : Type*) [Field K] [NumberField K] :
    zetaTwo K = (dedekindZeta K 2).re := rfl

/-- **`∏_{𝔭|𝔮} (1 − 1/(N𝔭)²)`**：本工程的 `eulerFactor K q`。 -/
theorem eulerFactor_eq (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K)) :
    eulerFactor K q = ∏ p ∈ primeDivs K q, (1 - 1 / ((Ideal.absNorm p : ℝ)) ^ 2) := rfl

/-- **`φ_K(𝔮)`**：本工程取 `Nat.card` 的 `(𝒪_K/𝔮)ˣ`。 -/
theorem eulerPhi_eq (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K)) :
    eulerPhi K q = Nat.card (𝓞 K ⧸ q)ˣ := rfl

/-- **`h_𝔮`**：本工程取 `rayClassNumber K q`（射线类群的阶）。 -/
theorem rayClassNumber_eq (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K)) :
    rayClassNumber K q = Nat.card (rayClassGroup K q) := rfl

/-- **`S_K(𝔮)`**：本工程取 `SK K q chars LK`，即特征 `L` 值的平方和。 -/
theorem SK_eq (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K))
    (chars : Finset (RayChar K q)) (LK : RayChar K q → ℂ) :
    SK K q chars LK = ∑ χ ∈ chars, ‖LK χ‖ ^ 2 := rfl

/-- **定理 1.1 的主项**：论文方框公式右端去掉误差项。

```
h_𝔮 · ζ_K(2) · ∏(1 − 1/(N𝔭)²) − λ_K² · (φ_K(𝔮)/Q)² · (log Q + Σ_𝔮)²
```

`mainTerm` 的定义与之一一对应（下面这条定理展开它）。 -/
theorem mainTerm_eq_paper (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (h : RayClassFinite K q) :
    mainTerm K q h
      = (rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q
        - (lambdaK K) ^ 2 * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)) ^ 2
          * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) ^ 2 := rfl

/-- 把 `mainTerm_eq_paper` 里的 `zetaTwo`、`eulerFactor` 也展开，
得到完全按论文符号书写的形式。 -/
theorem mainTerm_eq_paper_expanded (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (h : RayClassFinite K q) :
    mainTerm K q h
      = (rayClassNumber K q : ℝ) * (dedekindZeta K 2).re
          * ∏ p ∈ primeDivs K q, (1 - 1 / ((Ideal.absNorm p : ℝ)) ^ 2)
        - (dedekindZeta_residue K) ^ 2
          * ((Nat.card (𝓞 K ⧸ q)ˣ : ℝ) / (Ideal.absNorm q : ℝ)) ^ 2
          * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) ^ 2 := rfl

/-- 定理 1.1 的陈述形式（`theorem_1_1_sk`）用的正是 `mainTerm`。
这条定理说明：把它换成论文的显式公式后，陈述内容不变。 -/
theorem theorem_1_1_statement_matches (K : Type*) [Field K] [NumberField K]
    (hfin : ∀ q : Ideal (𝓞 K), q ≠ ⊥ → RayClassFinite K q)
    (chars : (q : Ideal (𝓞 K)) → Finset (RayChar K q))
    (LK : (q : Ideal (𝓞 K)) → RayChar K q → ℂ)
    (C _Q0 : ℝ) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    |SK K q (chars q) (LK q) - mainTerm K q (hfin q hq)| ≤ C * Real.log (Ideal.absNorm q : ℝ)
      ↔
    |SK K q (chars q) (LK q)
        - ((rayClassNumber K q : ℝ) * (dedekindZeta K 2).re
            * ∏ p ∈ primeDivs K q, (1 - 1 / ((Ideal.absNorm p : ℝ)) ^ 2)
          - (dedekindZeta_residue K) ^ 2
            * ((Nat.card (𝓞 K ⧸ q)ˣ : ℝ) / (Ideal.absNorm q : ℝ)) ^ 2
            * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) ^ 2)|
      ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  rw [mainTerm_eq_paper_expanded]

end RayClassHeckeMoment
