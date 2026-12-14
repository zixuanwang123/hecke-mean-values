import RayClassHeckeMoment.Basic

/-!
# 定理 1.1 的主项

本文件定义论文定理 1.1 里出现的三个量：

- `eulerFactor K q = ∏_{𝔭 ∣ 𝔮} (1 - 1 / (N𝔭)²)`：只在 `𝔮` 的素理想因子上取的 Euler 因子；
- `zetaTwo K = ζ_K(2)`：数域 Dedekind ζ 函数在 `s = 2` 的取值；
- `mainTerm K q`：定理 1.1 的主项。

另外证明 `φ_K(𝔮) / N𝔮` 落在区间 `(0, 1]` 内。
-/


open NumberField



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 论文中的 Euler 因子 `∏_{𝔭 ∣ 𝔮} (1 - 1/(N𝔭)²)`。 -/
noncomputable def eulerFactor (q : Ideal (𝓞 K)) : ℝ :=
  ∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2)

/-- 论文中的 `ζ_K(2)`；`s = 2` 处值为实数，这里取复数的实部。 -/
noncomputable def zetaTwo : ℝ :=
  (dedekindZeta K 2).re

/-- 定理 1.1 的主项：

`h_𝔮 · ζ_K(2) · ∏_{𝔭 ∣ 𝔮}(1 - 1/(N𝔭)²) - λ_K² · (φ_K(𝔮)/N𝔮)² · (log N𝔮 + Σ_𝔮)²`。 -/
noncomputable def mainTerm (q : Ideal (𝓞 K)) (_h : RayClassFinite K q) : ℝ :=
  (rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q -
    lambdaK K ^ 2 * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)) ^ 2 *
      (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) ^ 2

/-- `(𝓞 K / 𝔮)^×` 非空，因此 `φ_K(𝔮) > 0`；再除以正的 `N𝔮`，得到 `φ_K(𝔮)/N𝔮 > 0`。 -/
theorem eulerPhi_div_absNorm_pos (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    0 < (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ) := by
  have h1 : (0 : ℝ) < (eulerPhi K q : ℝ) := by
    exact_mod_cast eulerPhi_pos K q hq
  have hN0 : Ideal.absNorm q ≠ 0 := fun h => hq (Ideal.absNorm_eq_zero_iff.mp h)
  have h2 : (0 : ℝ) < (Ideal.absNorm q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN0
  exact div_pos h1 h2

/-- 单位群是商环的子集，故 `φ_K(𝔮) ≤ N𝔮`；除以正的 `N𝔮` 得 `φ_K(𝔮)/N𝔮 ≤ 1`。 -/
theorem eulerPhi_div_absNorm_le_one (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ) ≤ 1 := by
  have hle : (eulerPhi K q : ℝ) ≤ (Ideal.absNorm q : ℝ) := by
    exact_mod_cast eulerPhi_le_absNorm K q hq
  have hN0 : Ideal.absNorm q ≠ 0 := fun h => hq (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < (Ideal.absNorm q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN0
  exact (div_le_one hN).mpr hle

end RayClassHeckeMoment

/-
# Euler 因子的基本性质

本文件研究单个因子 `1 - 1/(N𝔭)²` 以及 Euler 因子

`eulerFactor K q = ∏_{𝔭 ∣ 𝔮} (1 - 1/(N𝔭)²)`

的正性与上界。这里只用到一个事实：`𝔮` 的素理想因子都满足 `N𝔭 ≥ 2`。
-/


open NumberField



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 对任意理想 `𝔭`（包括零理想，此时 Lean 中 `1/0 = 0`）都有 `1 - 1/(N𝔭)² ≤ 1`。 -/
theorem one_sub_div_sq_le_one (p : Ideal (𝓞 K)) :
    1 - 1 / (Ideal.absNorm p : ℝ) ^ 2 ≤ 1 := by
  have h : (0 : ℝ) ≤ 1 / (Ideal.absNorm p : ℝ) ^ 2 := by positivity
  linarith

/-- `N𝔭 ≥ 2` 时单个 Euler 因子严格为正。 -/
theorem one_sub_div_sq_pos_of_two_le (p : Ideal (𝓞 K)) (h2 : 2 ≤ Ideal.absNorm p) :
    0 < 1 - 1 / (Ideal.absNorm p : ℝ) ^ 2 := by
  have hn : (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast h2
  have hs : (1 : ℝ) < (Ideal.absNorm p : ℝ) ^ 2 := by nlinarith
  have hq : (0 : ℝ) < (Ideal.absNorm p : ℝ) ^ 2 := by linarith
  rw [sub_pos, div_lt_one hq]
  exact hs

/-- `N𝔭 ≥ 2` 时单个 Euler 因子非负。 -/
theorem one_sub_div_sq_nonneg (p : Ideal (𝓞 K)) (h2 : 2 ≤ Ideal.absNorm p) :
    0 ≤ 1 - 1 / (Ideal.absNorm p : ℝ) ^ 2 :=
  le_of_lt (one_sub_div_sq_pos_of_two_le K p h2)

/-- Euler 因子是其全部因子的乘积，每个因子都为正，故 `eulerFactor K q > 0`。 -/
theorem eulerFactor_pos (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) : 0 < eulerFactor K q := by
  unfold eulerFactor
  exact Finset.prod_pos fun p hp =>
    one_sub_div_sq_pos_of_two_le K p (primeDivs_absNorm_ge_two K hp)

/-- Euler 因子是其全部因子的乘积，每个因子都在 `[0, 1]` 内，故 `eulerFactor K q ≤ 1`。 -/
theorem eulerFactor_le_one (q : Ideal (𝓞 K)) : eulerFactor K q ≤ 1 := by
  unfold eulerFactor
  refine Finset.prod_le_one ?_ ?_
  · intro p hp
    exact one_sub_div_sq_nonneg K p (primeDivs_absNorm_ge_two K hp)
  · intro p _
    exact one_sub_div_sq_le_one K p

/-- Euler 因子非负。 -/
theorem eulerFactor_nonneg (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : 0 ≤ eulerFactor K q :=
  le_of_lt (eulerFactor_pos K q hq)

end RayClassHeckeMoment

open NumberField


/-!
# 主项的代数整理

这个文件把 `I₁` 与主项比较时出现的两个代数问题整理清楚：

1. `I1_approaches_mainTerm`：把 `h_𝔮·S − H²` 与 `h_𝔮·ζ_K(2)·E − η²` 的差
   写成「`h_𝔮·(S − ζ_K(2)·E)` 减去 `(H − η)(H + η)`」，再分别用两个已知的
   误差界控制；
2. `mainTerm_eq`：主项定义里 `λ_K²·(φ_K(𝔮)/N𝔮)²·(log N𝔮 + Σ_𝔮)²`
   与 `(λ_K·(φ_K(𝔮)/N𝔮)·(log N𝔮 + Σ_𝔮))²` 是同一个量，两种写法随时可换。
-/


namespace RayClassHeckeMoment

/-- **`I₁` 的代数重组**。

设 `|S − ζ·E| ≤ e₁`、`|H − η| ≤ e₂`、`|H + η| ≤ K`。因为

`h_𝔮·S − H² − (h_𝔮·ζ·E − η²)
 = h_𝔮·(S − ζ·E) − (H − η)·(H + η)`，

用三角不等式与乘积的绝对值不等式，就得到

`|h_𝔮·S − H² − (h_𝔮·ζ·E − η²)| ≤ |h_𝔮|·e₁ + e₂·K`。

这一步把「`H²` 的误差」化归成「`H` 自身的两个误差」，是 `I₁` 估计的代数核心。 -/
theorem I1_approaches_mainTerm (hq zeta E HX eta SX e1 e2 K : ℝ)
    (h1 : |SX - zeta * E| ≤ e1) (h2 : |HX - eta| ≤ e2) (h3 : |HX + eta| ≤ K) :
    |hq * SX - HX ^ 2 - (hq * zeta * E - eta ^ 2)| ≤ |hq| * e1 + e2 * K := by
  -- 先做代数重组：平方差写成两个误差的乘积
  have hkey :
      hq * SX - HX ^ 2 - (hq * zeta * E - eta ^ 2) =
        hq * (SX - zeta * E) - (HX - eta) * (HX + eta) := by
    ring
  rw [hkey]
  have h1' : |hq * (SX - zeta * E)| ≤ |hq| * e1 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg hq)
  have h2' : |(HX - eta) * (HX + eta)| ≤ e2 * K := by
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) (le_trans (abs_nonneg _) h2)
  have htri :
      |hq * (SX - zeta * E) - (HX - eta) * (HX + eta)| ≤
        |hq * (SX - zeta * E)| + |(HX - eta) * (HX + eta)| := by
    have h := abs_add_le (hq * (SX - zeta * E)) (-((HX - eta) * (HX + eta)))
    rwa [sub_eq_add_neg, abs_neg] at h
  linarith

/-- **主项的等价写法**。

`mainTerm` 的定义写成 `λ_K²·(φ_K(𝔮)/N𝔮)²·(log N𝔮 + Σ_𝔮)²`，
但推导里更常用把它整体写成 `(λ_K·(φ_K(𝔮)/N𝔮)·(log N𝔮 + Σ_𝔮))²`。
两种写法相等，展开定义后用 `ring` 归一化即可。 -/
theorem mainTerm_eq (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) (h : RayClassFinite K q) :
    mainTerm K q h =
      (rayClassNumber K q : ℝ) * zetaTwo K * eulerFactor K q -
        (lambdaK K * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)) *
          (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)) ^ 2 := by
  unfold mainTerm
  ring

end RayClassHeckeMoment

/-
# 射线计数函数的渐近形式

本文件把「射线类中范数不超过 `x` 的理想个数」的渐近式

`M_𝔮(x) = (λ_K · φ_K(𝔮) / (h_𝔮 · N𝔮)) · x + O(√(x/N𝔮) + 1)`

记录成一个命题 `RayCountAsymptotic`，并给出它的展开形式与主项系数的等价写法。
-/


open NumberField



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- `M_𝔮(x)` 以 `λ_K φ_K(𝔮) / (h_𝔮 N𝔮)` 为主项系数、误差 `O(√(x/N𝔮) + 1)` 的渐近式。

具体地：对每个非零整理想 `𝔮` 和每个 `x ≥ 1`，都有
`|M_𝔮(x) - λ_K φ_K(𝔮) / (h_𝔮 N𝔮) · x| ≤ C (√(x/N𝔮) + 1)`，
其中常数 `C` 与 `𝔮`、`x` 无关。 -/
def RayCountAsymptotic (C : ℝ) (M : Ideal (𝓞 K) → ℝ → ℝ) : Prop :=
  ∀ q : Ideal (𝓞 K), q ≠ ⊥ → ∀ x : ℝ, 1 ≤ x →
    |M q x -
        lambdaK K * (eulerPhi K q : ℝ) / ((rayClassNumber K q : ℝ) * (Ideal.absNorm q : ℝ)) *
          x| ≤
      C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1)

/-- `RayCountAsymptotic` 的展开形式：主项系数写成 `(λ_K φ_K(𝔮) / N𝔮) / h_𝔮`。

两种写法只差 `(a / (b * c)) = (a / b) / c` 这一步，命题等价。 -/
theorem rayCountAsymptotic_iff (C : ℝ) (M : Ideal (𝓞 K) → ℝ → ℝ) :
    RayCountAsymptotic K C M ↔
      ∀ q : Ideal (𝓞 K), q ≠ ⊥ → ∀ x : ℝ, 1 ≤ x →
        |M q x -
            lambdaK K * (eulerPhi K q : ℝ) / (rayClassNumber K q : ℝ) /
              (Ideal.absNorm q : ℝ) * x| ≤
          C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
  constructor
  · intro h q hq x hx
    have h' := h q hq x hx
    simpa only [div_div] using h'
  · intro h q hq x hx
    have h' := h q hq x hx
    simpa only [div_div] using h'

/-- 主项系数的两种写法相同：

`λ_K φ_K(𝔮) / (h_𝔮 N𝔮) = λ_K (φ_K(𝔮) / N𝔮) / h_𝔮`。 -/
theorem rayCount_main_coefficient_eq (q : Ideal (𝓞 K)) :
    lambdaK K * (eulerPhi K q : ℝ) / ((rayClassNumber K q : ℝ) * (Ideal.absNorm q : ℝ)) =
      lambdaK K * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)) /
        (rayClassNumber K q : ℝ) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

end RayClassHeckeMoment
