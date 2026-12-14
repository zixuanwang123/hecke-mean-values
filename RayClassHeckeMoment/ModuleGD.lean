import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.IBound
import RayClassHeckeMoment.MainTerm

/-! # `ModuleGD`：正确范围的模块 D 与模块 G -/

open Filter
open Ideal NumberField
open scoped BigOperators
open scoped Classical


/-
# 模块 D 与模块 G：正确范围版（论文引理 2.4、§6）

## 这个文件要解决什么

工程里的 `ModuleD`（`IBound.lean`）把论文引理 2.4 写成了

```
∃ C > 0, ∀ q ≠ ⊥, ∀ X : ℝ, 1 ≤ X → |H q X − η_𝔮| ≤ C。
```

但 **`∀ X ≥ 1` 这个范围是错的**：引理 2.4 只在
`X = Q/(8B_K)`（`Q = N𝔮`）附近成立，`X` 与 `Q` 同阶。反例：`X = 1`、
`q = (2)^k` 时 `H_𝔮(1) = 1`，而 `η_𝔮 → ∞`。

本文件用**正确的范围**重做模块 D，并把模块 G（论文 §6 第 676–727 行）
写成「尾和 `O_K(1/X)`」的形状。

## 本文件证了什么

| Lean 名字 | 内容 |
|---|---|
| `ModuleDOnGD` | 目标 3 要求的结构，范围 `N𝔮/8 ≤ X ≤ N𝔮` |
| `ModuleDOnPaper` | 论文真正的范围：`N𝔮/(8B) ≤ X ≤ N𝔮`（`B ≥ 1` 是 Minkowski 常数） |
| `ModuleDOnPaper.toModuleDOnGD` | `B` 版（范围更宽）蕴含目标 3 的版本 |
| `ModuleDOnPaper.at_paper_point` | `X = Q/(8B)` 落在 `ModuleDOnPaper` 的范围内 |
| `ModuleDOnPaper.lemma_2_4` | 引理 2.4 的逐字版本：在 `X = Q/(8B)` 处误差 `≤ C` |
| `sigmaQ_le_log_absNorm` | 论文第 714 行 `Σ_𝔮 ≤ log Q` |
| `eta_abs_le` | `|η_𝔮| ≤ 2λ_K log Q` |
| `ModuleDOnPaper.sq_error` | 论文 (2.5)：`|H_𝔮(X)² − η_𝔮²| = O_K(log Q)` |
| `ModuleDOnPaper.I1_bound` / `ModuleDOnGD.I1_bound` | 把正确范围的模块 D 接进 `I_1` 的主项估计 |
| `HqCoprime_one` | 反例的 Lean 版本：`H_𝔮(1) = 1` |
| `HqCoprimeSq` | 具体的截断平方和 `S_𝔮(T) = Σ_{N𝔞≤T,(𝔞,𝔮)=1} 1/(N𝔞)²` |
| `HqCoprimeSq_eq_sum_fiber` | 按范数分层：`S_𝔮(T) = Σ_{i<T} c_i/(i+1)²` |
| `sum_Ico_mul_inv_sq_le` | **Abel 分部求和核心**：`Σ_{i=T}^{T'-1} c_i/(i+1)² ≤ 4C/T` |
| `HqCoprimeSq_tail_diff` | **论文第 684–689 行真证**：`S_𝔮(T') − S_𝔮(T) ≪_K 1/T` |
| `ModuleGOn` | 模块 G 的结构（唯一缺口是 Euler 乘积字段） |
| `ModuleGOn.tail_bound` | **目标 2**：`|S_𝔮(X) − ζ_K(2)E_𝔮| ≤ C/X` |

## 关于 `B_K` 的一个必须指出的细节

论文第 220 行说 `B_K ≥ 1`，第 227 行取 `X = Q/(8B_K)`。因此

```
X = Q/(8B_K) ≤ Q/8。
```

**所以 `X = Q/(8B_K)` 并不落在目标 3 要求的区间 `[N𝔮/8, N𝔮]` 里**
（除非 `B_K = 1`）。本文件因此提供两个结构：

* `ModuleDOnGD`：用户指定的 `[N𝔮/8, N𝔮]`，是 `B = 1` 的特例；
* `ModuleDOnPaper`：带参数 `B ≥ 1` 的 `[N𝔮/(8B), N𝔮]`，**这才是包含论文取值的范围**。

`ModuleDOnPaper.toModuleDOnGD` 说明前者是后者的弱化，所以两者可以并存；
但只有后者能在 `X = Q/(8B_K)` 处给出引理 2.4。

## 还缺什么（详见文件末尾）

* 模块 D 的**分析核心**（引理 2.3 的逐点误差 + Möbius 反演到实数截断 `X`）
  不在本文件：本文件只封装引理 2.4（作为结构字段），并证明它下游用到的
  全部代数步骤。引理 2.3 与 2.4 的无条件版本在 `Lemma23Uncond.lean` /
  `Lemma24.lean` 里。
* 模块 G 的**Euler 乘积恒等式** `Σ 1/(N𝔞)² = ζ_K(2)∏(1−1/(N𝔭)²)` 需要
  Dedekind ζ 的 Euler 乘积。本文件把这条单独抽成一个具名字段，
  并**真证**了余下的尾和 `O_K(1/X)`（见文件末尾 `ModuleGOn`）。
-/

namespace RayClassHeckeMoment



variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、模块 D：正确范围的结构 -/

/-- **模块 D（目标 3 要求的结构）**：理想调和和的渐近，范围 `N𝔮/8 ≤ X ≤ N𝔮`。

论文引理 2.4：

```
H_𝔮(X) = (λ_K φ_K(𝔮)/Q)(log Q + Σ_𝔮) + O_K(1)，   X = Q/(8B_K)。
```

右端主项正是 `eta K q`。误差常数 `C` 只依赖 `K`。

**注意**：`B_K ≥ 1`（论文第 220 行），所以论文的 `X = Q/(8B_K)` 实际落在
`(0, Q/8]`，并不在 `[Q/8, Q]` 里（除非 `B_K = 1`）。真正包含论文取值的是下面的
`ModuleDOnPaper`；这个结构是它的 `B = 1` 特例，作为「正确范围」的最小版本保留。 -/
structure ModuleDOnGD (K : Type*) [Field K] [NumberField K] where
  /-- 调和和 `H_𝔮(X)` -/
  H : Ideal (𝓞 K) → ℝ → ℝ
  /-- 误差一致有界，范围 `N𝔮/8 ≤ X ≤ N𝔮` -/
  bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ,
    (Ideal.absNorm q : ℝ) / 8 ≤ X → X ≤ (Ideal.absNorm q : ℝ) → |H q X - eta K q| ≤ C

/-- **模块 D（论文真正的范围）**：带 Minkowski 常数 `B ≥ 1`，
范围 `N𝔮/(8B) ≤ X ≤ N𝔮`。

论文第 220 行给出只依赖 `K` 的 `B_K ≥ 1`，第 227 行取 `X = Q/(8B_K)`；
这个 `X` 正好是下面范围的**左端点**（因为 `X = Q/(8B)`）。 -/
structure ModuleDOnPaper (K : Type*) [Field K] [NumberField K] where
  /-- 调和和 `H_𝔮(X)` -/
  H : Ideal (𝓞 K) → ℝ → ℝ
  /-- Minkowski 常数 `B_K ≥ 1` -/
  B : ℝ
  /-- `B ≥ 1`（论文第 220 行） -/
  B_ge_one : 1 ≤ B
  /-- 误差一致有界，范围 `N𝔮/(8B) ≤ X ≤ N𝔮` -/
  bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ,
    (Ideal.absNorm q : ℝ) / (8 * B) ≤ X → X ≤ (Ideal.absNorm q : ℝ) → |H q X - eta K q| ≤ C

/-- `Q/(8B) ≤ Q/8`（`Q ≥ 0`、`B ≥ 1`）。 -/
theorem div_eight_mul_le_div_eight {Q B : ℝ} (hQ : 0 ≤ Q) (hB : 1 ≤ B) :
    Q / (8 * B) ≤ Q / 8 := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  have h8B : (0 : ℝ) < 8 * B := by positivity
  have hle : (8 : ℝ) ≤ 8 * B := by nlinarith
  have hinv : 1 / (8 * B) ≤ 1 / 8 := one_div_le_one_div_of_le h8 hle
  calc Q / (8 * B) = Q * (1 / (8 * B)) := by ring
    _ ≤ Q * (1 / 8) := mul_le_mul_of_nonneg_left hinv hQ
    _ = Q / 8 := by ring

/-- `Q/(8B) ≤ Q`（`Q ≥ 0`、`B ≥ 1`）。 -/
theorem div_eight_mul_le_self {Q B : ℝ} (hQ : 0 ≤ Q) (hB : 1 ≤ B) :
    Q / (8 * B) ≤ Q := by
  have h8B : (0 : ℝ) < 8 * B := by positivity
  have h1 : 1 / (8 * B) ≤ 1 := by
    rw [div_le_one h8B]; nlinarith
  calc Q / (8 * B) = Q * (1 / (8 * B)) := by ring
    _ ≤ Q * 1 := mul_le_mul_of_nonneg_left h1 hQ
    _ = Q := by ring

/-- **`ModuleDOnPaper`（论文范围）蕴含 `ModuleDOnGD`（`[N𝔮/8, N𝔮]`）**。

因为 `B ≥ 1` 时 `N𝔮/(8B) ≤ N𝔮/8`，论文范围比目标 3 的范围更大，
所以后者是前者的特例。 -/
def ModuleDOnPaper.toModuleDOnGD (D : ModuleDOnPaper K) : ModuleDOnGD K where
  H := D.H
  bound := by
    obtain ⟨C, hC, hbd⟩ := D.bound
    refine ⟨C, hC, fun q hq X hX1 hX2 => ?_⟩
    have hQ : (0 : ℝ) ≤ (Ideal.absNorm q : ℝ) := Nat.cast_nonneg _
    exact hbd q hq X (le_trans (div_eight_mul_le_div_eight hQ D.B_ge_one) hX1) hX2

/-- **`X = Q/(8B)` 落在 `ModuleDOnPaper` 的范围里**（它是范围的左端点）。 -/
theorem ModuleDOnPaper.at_paper_point (D : ModuleDOnPaper K)
    (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥)
    (hQ : 0 < (Ideal.absNorm q : ℝ)) :
    (Ideal.absNorm q : ℝ) / (8 * D.B) ≤ (Ideal.absNorm q : ℝ) / (8 * D.B) ∧
      (Ideal.absNorm q : ℝ) / (8 * D.B) ≤ (Ideal.absNorm q : ℝ) :=
  ⟨le_refl _, div_eight_mul_le_self (le_of_lt hQ) D.B_ge_one⟩

/-- **引理 2.4（论文第 302–309 行的逐字版本）**。

取 `X = Q/(8B_K)`，则对每个非零整理想 `𝔮`，

```
|H_𝔮(X) − η_𝔮| ≤ C，   η_𝔮 = (λ_K φ_K(𝔮)/Q)(log Q + Σ_𝔮)。
```

常数 `C` 只依赖 `K`（与 `𝔮` 无关）——这正是论文的 `O_K(1)`。 -/
theorem ModuleDOnPaper.lemma_2_4 (D : ModuleDOnPaper K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ →
      |D.H q ((Ideal.absNorm q : ℝ) / (8 * D.B)) - eta K q| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := D.bound
  refine ⟨C, hC, fun q hq => ?_⟩
  have hQ : (0 : ℝ) ≤ (Ideal.absNorm q : ℝ) := Nat.cast_nonneg _
  exact hbd q hq _ (le_refl _) (div_eight_mul_le_self hQ D.B_ge_one)

/-- **`ModuleDOnGD` 的误差界（在 `[N𝔮/8, N𝔮]` 上）**，即论文的 `O_K(1)`。 -/
theorem ModuleDOnGD.exists_uniform_bound (D : ModuleDOnGD K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ,
      (Ideal.absNorm q : ℝ) / 8 ≤ X → X ≤ (Ideal.absNorm q : ℝ) → |D.H q X - eta K q| ≤ C :=
  D.bound

/-! ## 二、`Σ_𝔮` 的对数上界（论文第 710–716 行） -/

/-- `primeDivs K q` 就是 Mathlib 的 `primeFactors q`（两者都表示 `q` 的素因子集合）。 -/
theorem primeDivs_eq_primeFactors (q : Ideal (𝓞 K)) :
    primeDivs K q = UniqueFactorizationMonoid.primeFactors q := by
  unfold primeDivs
  unfold UniqueFactorizationMonoid.primeFactors
  rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
  rfl

/-- **理想的范数等于素因子范数的幂乘积**：`N𝔮 = ∏_{𝔭∣𝔮} (N𝔭)^{e_𝔭}`。

这是 `prod_primeFactors_pow_eq_self`（理想分解）在范数上的像，
用到 `Ideal.absNorm` 是幺半群同态（Mathlib 的 `cardQuot_mul`）。 -/
theorem absNorm_eq_prod_primeDivs_pow (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Ideal.absNorm q = ∏ p ∈ primeDivs K q, (Ideal.absNorm p) ^ factorization q p := by
  have hfac : q = ∏ p ∈ primeDivs K q, p ^ factorization q p := by
    rw [primeDivs_eq_primeFactors K q]
    exact prod_primeFactors_pow_eq_self q hq
  conv_lhs => rw [hfac]
  rw [map_prod]
  exact Finset.prod_congr rfl fun p _ => map_pow (Ideal.absNorm) p _

/-- **`∏_{𝔭∣𝔮} N𝔭 ≤ N𝔮`**（`𝔮 ≠ 0`）。

因为每个素因子重数 `e_𝔭 ≥ 1`，而 `N𝔭 ≥ 1`。 -/
theorem prod_primeDivs_absNorm_le_absNorm (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ∏ p ∈ primeDivs K q, Ideal.absNorm p ≤ Ideal.absNorm q := by
  rw [absNorm_eq_prod_primeDivs_pow K q hq]
  refine Finset.prod_le_prod (fun p _ => Nat.zero_le _) fun p hp => ?_
  -- 重数至少是 1
  have hmem : p ∈ (UniqueFactorizationMonoid.factors q).toFinset := by
    simpa only [primeDivs] using hp
  have hcount : 0 < Multiset.count p (UniqueFactorizationMonoid.normalizedFactors q) := by
    rw [← UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hmem)
  have he : 1 ≤ factorization q p := by
    rw [factorization_eq_count]
    omega
  -- `N𝔭 > 0`
  have hne : p ≠ ⊥ := by
    have hpr := UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hmem)
    simpa [Ideal.zero_eq_bot] using hpr.ne_zero
  have hpos : 0 < Ideal.absNorm p := Nat.pos_of_ne_zero (absNorm_ne_zero K hne)
  have hone : 1 ≤ Ideal.absNorm p := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
  simpa using pow_le_pow_right₀ hone he

/-- 实数版：`∏_{𝔭∣𝔮} (N𝔭 : ℝ) ≤ (N𝔮 : ℝ)`。 -/
theorem prod_primeDivs_absNorm_le_absNorm_real (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ) ≤ (Ideal.absNorm q : ℝ) := by
  have h := prod_primeDivs_absNorm_le_absNorm K q hq
  rw [← Nat.cast_prod]
  exact_mod_cast h

/-- 素因子范数为正。 -/
theorem primeDivs_absNorm_pos {q : Ideal (𝓞 K)} {p : Ideal (𝓞 K)} (hp : p ∈ primeDivs K q) :
    (0 : ℝ) < (Ideal.absNorm p : ℝ) := by
  have h2 := primeDivs_absNorm_ge_two K hp
  have : (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast h2
  linarith

/-- **论文第 714 行：`Σ_𝔮 ≤ log Q`**。

`Σ_𝔮 = Σ_{𝔭∣𝔮} log(N𝔭)/(N𝔭 − 1)`。因为 `N𝔭 ≥ 2` 有
`log(N𝔭)/(N𝔭 − 1) ≤ log(N𝔭)`，再对素因子求和取对数，
用 `∏_{𝔭∣𝔮} N𝔭 ≤ N𝔮` 收尾。 -/
theorem sigmaQ_le_log_absNorm (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    sigmaQ K q ≤ Real.log (Ideal.absNorm q : ℝ) := by
  -- 逐项 `log(N𝔭)/(N𝔭 − 1) ≤ log(N𝔭)`
  have hterm : ∀ p ∈ primeDivs K q,
      Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1)
        ≤ Real.log (Ideal.absNorm p : ℝ) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
      exact_mod_cast primeDivs_absNorm_ge_two K hp
    have hpos : (0 : ℝ) < (Ideal.absNorm p : ℝ) - 1 := by linarith
    have hlog : 0 ≤ Real.log (Ideal.absNorm p : ℝ) := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ hpos]
    nlinarith
  -- 求和变乘积的对数
  have hne : ∀ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ) ≠ 0 :=
    fun p hp => ne_of_gt (primeDivs_absNorm_pos K hp)
  have hlogprod : ∑ p ∈ primeDivs K q, Real.log (Ideal.absNorm p : ℝ)
      = Real.log (∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ)) :=
    (Real.log_prod hne).symm
  calc sigmaQ K q
      ≤ ∑ p ∈ primeDivs K q, Real.log (Ideal.absNorm p : ℝ) := Finset.sum_le_sum hterm
    _ = Real.log (∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ)) := hlogprod
    _ ≤ Real.log (Ideal.absNorm q : ℝ) := by
        refine Real.log_le_log ?_ (prod_primeDivs_absNorm_le_absNorm_real K q hq)
        exact Finset.prod_pos fun p hp => primeDivs_absNorm_pos K hp

/-! ## 三、`η_𝔮` 的界（论文第 709–716 行） -/

/-- `eta` 的等价写法：把 `(λ_K φ)/Q` 写成 `λ_K·(φ/Q)`。 -/
theorem eta_eq (q : Ideal (𝓞 K)) :
    eta K q = lambdaK K * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ))
      * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) := by
  unfold eta
  ring

/-- `λ_K > 0`（`ζ_K` 在 `s = 1` 的留数为正）。 -/
theorem lambdaK_pos : 0 < lambdaK K := by
  rw [lambdaK_def]
  exact dedekindZeta_residue_pos K

/-- `η_𝔮 ≥ 0`（三个因子都非负：`λ_K > 0`、`0 ≤ φ/Q ≤ 1`、`0 ≤ log Q + Σ_𝔮`）。 -/
theorem eta_nonneg (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : 0 ≤ eta K q := by
  rw [eta_eq K q]
  have hlam : 0 ≤ lambdaK K := le_of_lt (lambdaK_pos K)
  have hphi : 0 ≤ (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlog : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero K hq)
  exact mul_nonneg (mul_nonneg hlam hphi) (by linarith [sigmaQ_nonneg K q])

/-- **`η_𝔮 ≤ 2λ_K log Q`**：`φ/Q ≤ 1`、`Σ_𝔮 ≤ log Q`。 -/
theorem eta_le (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    eta K q ≤ 2 * lambdaK K * Real.log (Ideal.absNorm q : ℝ) := by
  rw [eta_eq K q]
  have hlam : 0 ≤ lambdaK K := le_of_lt (lambdaK_pos K)
  have hphi : (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ) ≤ 1 :=
    eulerPhi_div_absNorm_le_one K q hq
  have hphi0 : 0 ≤ (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlog : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero K hq)
  have hsig : sigmaQ K q ≤ Real.log (Ideal.absNorm q : ℝ) := sigmaQ_le_log_absNorm K q hq
  have hsum0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q := by linarith [sigmaQ_nonneg K q]
  have hsum : Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q
      ≤ 2 * Real.log (Ideal.absNorm q : ℝ) := by linarith
  calc lambdaK K * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ))
        * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)
      ≤ lambdaK K * 1 * (2 * Real.log (Ideal.absNorm q : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hphi hlam) hsum hsum0
          (mul_nonneg hlam zero_le_one)
    _ = 2 * lambdaK K * Real.log (Ideal.absNorm q : ℝ) := by ring

/-- **`|η_𝔮| ≤ 2λ_K log Q`**（`η_𝔮 ≥ 0` 且上式）。 -/
theorem eta_abs_le (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    |eta K q| ≤ 2 * lambdaK K * Real.log (Ideal.absNorm q : ℝ) := by
  rw [abs_of_nonneg (eta_nonneg K q hq)]
  exact eta_le K q hq

/-- 由 `|H − η| ≤ Cd` 推出 `|H + η| ≤ Cd + 4λ_K log Q`（论文 (2.5) 的中间步骤）。 -/
theorem abs_H_add_eta_le (D : ModuleDOnPaper K) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (X Cd : ℝ) (hD : |D.H q X - eta K q| ≤ Cd) :
    |D.H q X + eta K q| ≤ Cd + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ) := by
  have hsplit : D.H q X + eta K q = (D.H q X - eta K q) + 2 * eta K q := by ring
  rw [hsplit]
  have h2 : |(D.H q X - eta K q) + 2 * eta K q|
      ≤ |D.H q X - eta K q| + |2 * eta K q| := abs_add_le _ _
  have h3 : |(2 : ℝ) * eta K q| = 2 * |eta K q| := by rw [abs_mul]; norm_num
  have h4 : 2 * |eta K q| ≤ 2 * (2 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)) := by
    have := eta_abs_le K q hq
    nlinarith
  linarith

/-- **论文 (2.5)**：`|H_𝔮(X)² − η_𝔮²| ≪_K log Q`。

`H² − η² = (H−η)(H+η)`，第一个因子 `≤ C`（模块 D），
第二个因子 `≤ C + 4λ_K log Q`（上一行），常数只依赖 `K`。 -/
theorem ModuleDOnPaper.sq_error (D : ModuleDOnPaper K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ,
      (Ideal.absNorm q : ℝ) / (8 * D.B) ≤ X → X ≤ (Ideal.absNorm q : ℝ) →
      |D.H q X ^ 2 - (eta K q) ^ 2| ≤ C * (Real.log (Ideal.absNorm q : ℝ) + 1) := by
  obtain ⟨C, hC, hbd⟩ := D.bound
  refine ⟨C * (C + 4 * lambdaK K), ?_, fun q hq X hX1 hX2 => ?_⟩
  · have hlam := lambdaK_pos K
    nlinarith
  · have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero K hq)
    have hD : |D.H q X - eta K q| ≤ C := hbd q hq X hX1 hX2
    have hK := abs_H_add_eta_le K D q hq X C hD
    have hfactor : D.H q X ^ 2 - (eta K q) ^ 2
        = (D.H q X - eta K q) * (D.H q X + eta K q) := by ring
    rw [hfactor, abs_mul]
    have h1 : |D.H q X + eta K q| ≤ (C + 4 * lambdaK K) * (Real.log (Ideal.absNorm q : ℝ) + 1) := by
      have hstep : C + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)
          ≤ (C + 4 * lambdaK K) * (Real.log (Ideal.absNorm q : ℝ) + 1) := by
        nlinarith [lambdaK_pos K]
      linarith
    calc |D.H q X - eta K q| * |D.H q X + eta K q|
        ≤ C * ((C + 4 * lambdaK K) * (Real.log (Ideal.absNorm q : ℝ) + 1)) :=
          mul_le_mul hD h1 (abs_nonneg _) (le_of_lt hC)
      _ = C * (C + 4 * lambdaK K) * (Real.log (Ideal.absNorm q : ℝ) + 1) := by ring

/-! ## 四、接进 `I_1` 的主项估计 -/

/-- **正确范围的模块 D 直接给出 `|H + η|` 的界**。

`I1_mainTerm_bound` 需要 `|H + η| ≤ Kb`。论文 (2.5) 用的正是
`|H + η| ≤ C + 4λ_K log Q ≤ (C + 4λ_K)(log Q + 1)`。 -/
theorem ModuleDOnPaper.exists_H_add_eta_bound (D : ModuleDOnPaper K) :
    ∃ Kb : ℝ, 0 < Kb ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ,
      (Ideal.absNorm q : ℝ) / (8 * D.B) ≤ X → X ≤ (Ideal.absNorm q : ℝ) →
      |D.H q X + eta K q| ≤ Kb * (Real.log (Ideal.absNorm q : ℝ) + 1) := by
  obtain ⟨C, hC, hbd⟩ := D.bound
  refine ⟨C + 4 * lambdaK K, ?_, fun q hq X hX1 hX2 => ?_⟩
  · have := lambdaK_pos K
    linarith
  · have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero K hq)
    have hK := abs_H_add_eta_le K D q hq X C (hbd q hq X hX1 hX2)
    have hstep : C + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)
        ≤ (C + 4 * lambdaK K) * (Real.log (Ideal.absNorm q : ℝ) + 1) := by
      nlinarith [lambdaK_pos K]
    linarith

/-- **把正确范围的模块 D 接进 `I_1` 的主项估计（论文 §5）**。

输入：模块 G 的误差 `hG`（Euler 乘积截断）、模块 D 在正确范围
`N𝔮/(8B) ≤ X ≤ N𝔮` 上的误差。结论：

```
|I_1 − (h_𝔮·ζ_K(2)E_𝔮 − η_𝔮²)| ≤ |h_𝔮|·Cg + Cd·(Cd + 4λ_K log Q) + |err|。
```

`Cd` 是模块 D 的误差常数（只依赖 `K`）。 -/
theorem ModuleDOnPaper.I1_bound
    (D : ModuleDOnPaper K) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (X : ℝ)
    (hX1 : (Ideal.absNorm q : ℝ) / (8 * D.B) ≤ X)
    (hX2 : X ≤ (Ideal.absNorm q : ℝ))
    (I1 hq' SX err Cg : ℝ)
    (hI1 : I1 = hq' * SX - (D.H q X) ^ 2 + err)
    (hG : |SX - zetaTwo K * eulerFactor K q| ≤ Cg) :
    ∃ Cd : ℝ, 0 < Cd ∧
      |I1 - (hq' * zetaTwo K * eulerFactor K q - (eta K q) ^ 2)|
        ≤ |hq'| * Cg + Cd * (Cd + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)) + |err| := by
  obtain ⟨Cd, hCd, hbd⟩ := D.bound
  have hD : |D.H q X - eta K q| ≤ Cd := hbd q hq X hX1 hX2
  exact ⟨Cd, hCd,
    I1_mainTerm_bound I1 hq' SX (D.H q X) (zetaTwo K) (eulerFactor K q) (eta K q)
      (Cd + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)) Cg Cd err hI1 hG hD
      (abs_H_add_eta_le K D q hq X Cd hD)⟩

/-- **目标 3 的结构版**：把 `ModuleDOnGD` 在 `[N𝔮/8, N𝔮]` 上的误差接进 `I_1`。 -/
theorem ModuleDOnGD.I1_bound
    (D : ModuleDOnGD K) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (X : ℝ)
    (hX1 : (Ideal.absNorm q : ℝ) / 8 ≤ X)
    (hX2 : X ≤ (Ideal.absNorm q : ℝ))
    (I1 hq' SX err Cg : ℝ)
    (hI1 : I1 = hq' * SX - (D.H q X) ^ 2 + err)
    (hG : |SX - zetaTwo K * eulerFactor K q| ≤ Cg) :
    ∃ Cd : ℝ, 0 < Cd ∧
      |I1 - (hq' * zetaTwo K * eulerFactor K q - (eta K q) ^ 2)|
        ≤ |hq'| * Cg + Cd * (Cd + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)) + |err| := by
  obtain ⟨Cd, hCd, hbd⟩ := D.bound
  have hD : |D.H q X - eta K q| ≤ Cd := hbd q hq X hX1 hX2
  have hsplit : D.H q X + eta K q = (D.H q X - eta K q) + 2 * eta K q := by ring
  have hK : |D.H q X + eta K q| ≤ Cd + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ) := by
    rw [hsplit]
    have h2 : |(D.H q X - eta K q) + 2 * eta K q| ≤ |D.H q X - eta K q| + |2 * eta K q| :=
      abs_add_le _ _
    have h3 : |(2 : ℝ) * eta K q| = 2 * |eta K q| := by rw [abs_mul]; norm_num
    have h4 : 2 * |eta K q| ≤ 2 * (2 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)) := by
      have := eta_abs_le K q hq
      nlinarith
    have h5 : |2 * eta K q| ≤ 2 * (2 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)) := by
      rw [h3]; exact h4
    linarith
  exact ⟨Cd, hCd,
    I1_mainTerm_bound I1 hq' SX (D.H q X) (zetaTwo K) (eulerFactor K q) (eta K q)
      (Cd + 4 * lambdaK K * Real.log (Ideal.absNorm q : ℝ)) Cg Cd err hI1 hG hD hK⟩

/-! ## 五、模块 G：Euler 乘积与截断尾（论文第 676–727 行）

论文这里要证两件事：

```
Σ_{(𝔞,𝔮)=1} 1/(N𝔞)² = ζ_K(2)·∏_{𝔭∣𝔮}(1 − 1/(N𝔭)²)          （Euler 乘积）
Σ_{N𝔞 > X} 1/(N𝔞)²   ≪_K X⁻¹                                （尾和）
```

第二件（尾和）本文件**真证**：从 `exists_idealCount_bound`
（`#理想 ≪_K t`）出发做 Abel 分部求和。第一件（Euler 乘积）需要
**Dedekind ζ 的 Euler 乘积**，Mathlib 当前 pin 没有，故单独抽成
`ModuleGOn` 的一个具名字段。 -/


/-- 范数恰为 `n`、且与 `𝔮` 互素的整理想个数。 -/
noncomputable def coprimeNormFiber (q : Ideal (𝓞 K)) (n : ℕ) : ℕ :=
  ((normFiber K n).filter (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I))).card

/-- 论文的截断平方和 `S_𝔮(T) = Σ_{N𝔞 ≤ T, (𝔞,𝔮)=1} 1/(N𝔞)²`（`T : ℕ`）。 -/
noncomputable def HqCoprimeSq (q : Ideal (𝓞 K)) (T : ℕ) : ℝ :=
  ∑ I ∈ (idealsUpTo K T).filter (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I)),
    1 / (Ideal.absNorm I : ℝ) ^ 2

/-- 实数截断点的版本：`S_𝔮(X) = Σ_{N𝔞 ≤ X, (𝔞,𝔮)=1} 1/(N𝔞)²`。 -/
noncomputable def HqCoprimeSqR (q : Ideal (𝓞 K)) (X : ℝ) : ℝ :=
  HqCoprimeSq K q ⌊X⌋₊

/-! ### 5.1 按范数分层 -/

/-- 加上「与 `𝔮` 互素」的筛选后，`idealsUpTo K T` 仍然按范数分层。 -/
theorem idealsUpTo_filter_eq_biUnion (q : Ideal (𝓞 K)) (T : ℕ) :
    (idealsUpTo K T).filter (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I))
      = (Finset.range T).biUnion
          (fun i => (normFiber K (i + 1)).filter
            (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I))) := by
  classical
  rw [idealsUpTo_eq_biUnion K T]
  ext I
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, hI⟩, hP⟩
    exact ⟨i, hi, hI, hP⟩
  · rintro ⟨i, hi, hI, hP⟩
    exact ⟨⟨i, hi, hI⟩, hP⟩

/-- 不同范数的「互素纤维」互不相交。 -/
theorem pairwiseDisjoint_coprimeNormFiber (q : Ideal (𝓞 K)) (T : ℕ) :
    (↑(Finset.range T) : Set ℕ).PairwiseDisjoint
      (fun i => (normFiber K (i + 1)).filter
        (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I))) := by
  classical
  intro a ha b hb hab
  show Disjoint ((normFiber K (a + 1)).filter _) ((normFiber K (b + 1)).filter _)
  rw [Finset.disjoint_left]
  intro I hIa hIb
  exact Finset.disjoint_left.mp (pairwiseDisjoint_normFiber K T ha hb hab)
    (Finset.mem_filter.mp hIa).1 (Finset.mem_filter.mp hIb).1

/-- **按范数分层**：`S_𝔮(T) = Σ_{i<T} c_i/(i+1)²`，`c_i` 是范数为 `i+1`、与 `𝔮` 互素的理想个数。 -/
theorem HqCoprimeSq_eq_sum_fiber (q : Ideal (𝓞 K)) (T : ℕ) :
    HqCoprimeSq K q T
      = ∑ i ∈ Finset.range T,
          (coprimeNormFiber K q (i + 1) : ℝ) * (1 / ((i : ℝ) + 1) ^ 2) := by
  classical
  unfold HqCoprimeSq
  rw [idealsUpTo_filter_eq_biUnion K q T]
  rw [Finset.sum_biUnion (pairwiseDisjoint_coprimeNormFiber K q T)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ I ∈ (normFiber K (i + 1)).filter
      (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I)),
      (1 : ℝ) / (Ideal.absNorm I : ℝ) ^ 2 = 1 / ((i : ℝ) + 1) ^ 2 := by
    intro I hI
    have hN : Ideal.absNorm I = i + 1 :=
      (mem_normFiber K).mp (Finset.mem_filter.mp hI).1 |>.2
    rw [hN]
    push_cast
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- 互素纤维的基数不超过普通纤维的基数。 -/
theorem coprimeNormFiber_le (q : Ideal (𝓞 K)) (n : ℕ) :
    coprimeNormFiber K q n ≤ (normFiber K n).card := by
  simpa only [coprimeNormFiber] using Finset.card_filter_le (normFiber K n)
    (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I))

/-! ### 5.2 一般序列的 Abel 分部求和（尾和的核心） -/

/-- `1/(i+1)² − 1/(i+2)²` 乘以 `(i+2)` 不超过 `3/((i+1)(i+2))`。 -/
theorem diff_inv_sq_mul_le (i : ℕ) :
    ((1 : ℝ) / ((i : ℝ) + 1) ^ 2 - 1 / ((i : ℝ) + 2) ^ 2) * ((i : ℝ) + 2)
      ≤ 3 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  field_simp
  nlinarith

/-- `1/(i+1)² − 1/(i+2)² ≥ 0`（`1/n²` 递减）。 -/
theorem inv_sq_sub_nonneg (i : ℕ) :
    0 ≤ (1 : ℝ) / ((i : ℝ) + 1) ^ 2 - 1 / ((i : ℝ) + 2) ^ 2 := by
  have h : ((i : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + 2) ^ 2 := by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : (0 : ℝ) < ((i : ℝ) + 1) ^ 2 := by positivity
  have := one_div_le_one_div_of_le hpos h
  linarith

/-- **裂项**：`Σ_{i=a}^{b-1} 1/((i+1)(i+2)) = 1/(a+1) − 1/(b+1)`。 -/
theorem sum_Ico_inv_mul_succ_inv (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))
      = 1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1) := by
  have hrange : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))
        = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        have key : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))
            = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
          field_simp
          ring
        rw [key, hcast]
        ring
  rw [Finset.sum_Ico_eq_sub _ hab, hrange b, hrange a]
  ring

/-- **尾和估计（Abel 分部求和的核心引理）**。

设 `c ≥ 0`，部分和 `G(N) = Σ_{i<N} c_i ≤ C·N`。则对 `1 ≤ T < T'`，

```
Σ_{i=T}^{T'-1} c_i/(i+1)² ≤ 4C/T。
```

证明用 `Finset.sum_Ico_by_parts` 把和写成
`f(T'-1)G(T') − f(T)G(T) + Σ (f i − f(i+1))G(i+1)`，
三项分别用 `G ≤ C·N`、`f` 递减、以及 `f i − f(i+1) ≤ 3/((i+1)(i+2)(i+2))` 估计。 -/
theorem sum_Ico_mul_inv_sq_le (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    {C : ℝ} (hC : 0 < C)
    (hA : ∀ N : ℕ, (∑ i ∈ Finset.range N, c i) ≤ C * (N : ℝ))
    {T T' : ℕ} (hT : 1 ≤ T) (hTT' : T < T') :
    ∑ i ∈ Finset.Ico T T', c i * (1 / ((i : ℝ) + 1) ^ 2) ≤ 4 * C / T := by
  classical
  set f : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1) ^ 2 with hf
  set G : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, c i with hG
  have hGbound : ∀ N : ℕ, G N ≤ C * (N : ℝ) := fun N => hA N
  have hf_eq : ∀ i : ℕ, f i = 1 / ((i : ℝ) + 1) ^ 2 := fun i => rfl
  -- 分部求和恒等式
  have hparts := Finset.sum_Ico_by_parts (f := f) (g := c) hTT'
  simp only [smul_eq_mul] at hparts
  have hrepr : ∑ i ∈ Finset.Ico T T', c i * (1 / ((i : ℝ) + 1) ^ 2)
      = f (T' - 1) * G T' - f T * G T
        + ∑ i ∈ Finset.Ico T (T' - 1), (f i - f (i + 1)) * G (i + 1) := by
    have hcomm : ∑ i ∈ Finset.Ico T T', f i * c i
        = ∑ i ∈ Finset.Ico T T', c i * (1 / ((i : ℝ) + 1) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf_eq i]
      ring
    rw [← hcomm, hparts]
    have hneg : ∑ i ∈ Finset.Ico T (T' - 1), (f (i + 1) - f i) * G (i + 1)
        = -∑ i ∈ Finset.Ico T (T' - 1), (f i - f (i + 1)) * G (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hneg]
    ring
  -- 三项分别估计
  have hL : f (T' - 1) * G T' ≤ C / T := by
    have hfT'm1 : f (T' - 1) = 1 / ((T' : ℝ)) ^ 2 := by
      simp only [hf_eq]
      have hcast : ((T' - 1 : ℕ) : ℝ) + 1 = (T' : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ T')]
        push_cast
        ring
      rw [hcast]
    rw [hfT'm1]
    have hGT' := hGbound T'
    have hT'pos : (0 : ℝ) < (T' : ℝ) := by
      have : (0 : ℕ) < T' := by omega
      exact_mod_cast this
    have h1 : (1 : ℝ) / (T' : ℝ) ^ 2 * G T' ≤ (1 / (T' : ℝ) ^ 2) * (C * (T' : ℝ)) :=
      mul_le_mul_of_nonneg_left hGT' (by positivity)
    have h2 : (1 / (T' : ℝ) ^ 2) * (C * (T' : ℝ)) = C / (T' : ℝ) := by
      field_simp
    have hinv : (1 : ℝ) / (T' : ℝ) ≤ 1 / (T : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (T : ℝ))
      exact_mod_cast (le_of_lt hTT')
    have h3 : C / (T' : ℝ) ≤ C / (T : ℝ) := by
      calc C / (T' : ℝ) = C * (1 / (T' : ℝ)) := by ring
        _ ≤ C * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left hinv (le_of_lt hC)
        _ = C / (T : ℝ) := by ring
    linarith
  have hM : - f T * G T ≤ 0 := by
    have h1 : 0 ≤ f T := by positivity
    have h2 : 0 ≤ G T := Finset.sum_nonneg fun i _ => hc i
    nlinarith
  have hR : ∑ i ∈ Finset.Ico T (T' - 1), (f i - f (i + 1)) * G (i + 1) ≤ 3 * C / T := by
    have hterm : ∀ i ∈ Finset.Ico T (T' - 1),
        (f i - f (i + 1)) * G (i + 1) ≤ C * (3 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := by
      intro i _
      have hnonneg : 0 ≤ f i - f (i + 1) := by
        simp only [hf_eq]
        have hcast : (((i + 1 : ℕ)) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        exact inv_sq_sub_nonneg i
      have hGle : G (i + 1) ≤ C * ((i : ℝ) + 2) := by
        have h := hGbound (i + 1)
        have hcast : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
        rw [hcast] at h
        nlinarith
      have hkey : (f i - f (i + 1)) * ((i : ℝ) + 2)
          ≤ 3 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
        simp only [hf_eq]
        have hcast : (((i + 1 : ℕ)) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        exact diff_inv_sq_mul_le i
      calc (f i - f (i + 1)) * G (i + 1)
          ≤ (f i - f (i + 1)) * (C * ((i : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hGle hnonneg
        _ = C * ((f i - f (i + 1)) * ((i : ℝ) + 2)) := by ring
        _ ≤ C * (3 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hkey (le_of_lt hC)
    calc ∑ i ∈ Finset.Ico T (T' - 1), (f i - f (i + 1)) * G (i + 1)
        ≤ ∑ i ∈ Finset.Ico T (T' - 1),
            C * (3 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := Finset.sum_le_sum hterm
      _ = 3 * C * ∑ i ∈ Finset.Ico T (T' - 1),
            (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = 3 * C * (1 / ((T : ℝ) + 1) - 1 / (((T' - 1 : ℕ) : ℝ) + 1)) := by
          rw [sum_Ico_inv_mul_succ_inv T (T' - 1) (by omega)]
      _ ≤ 3 * C / T := by
          have hb : (((T' - 1 : ℕ)) : ℝ) + 1 = (T' : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ T')]
            push_cast
            ring
          rw [hb]
          have h1 : (1 : ℝ) / ((T : ℝ) + 1) ≤ 1 / (T : ℝ) := by
            apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (T : ℝ))
            linarith
          have h2 : (0 : ℝ) ≤ 1 / (T' : ℝ) := by positivity
          have h3 : (1 : ℝ) / ((T : ℝ) + 1) - 1 / (T' : ℝ) ≤ 1 / (T : ℝ) := by linarith
          calc 3 * C * (1 / ((T : ℝ) + 1) - 1 / (T' : ℝ))
              ≤ 3 * C * (1 / (T : ℝ)) := by
                apply mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = 3 * C / T := by ring
  calc ∑ i ∈ Finset.Ico T T', c i * (1 / ((i : ℝ) + 1) ^ 2)
      = f (T' - 1) * G T' - f T * G T
          + ∑ i ∈ Finset.Ico T (T' - 1), (f i - f (i + 1)) * G (i + 1) := hrepr
    _ ≤ C / T - 0 + 3 * C / T := by linarith
    _ = 4 * C / T := by ring

/-! ### 5.3 截断平方和的尾差 `O_K(1/T)` -/

/-- **`S_𝔮` 对截断点单调**（被加项都非负）。 -/
theorem HqCoprimeSq_mono (q : Ideal (𝓞 K)) : Monotone (HqCoprimeSq K q) := by
  intro T T' hTT'
  rw [HqCoprimeSq_eq_sum_fiber K q T, HqCoprimeSq_eq_sum_fiber K q T']
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · rw [Finset.range_subset_range]
    exact hTT'
  · intro i _ _
    positivity

/-- **尾差估计（论文第 684–689 行）**：`S_𝔮(T') − S_𝔮(T) ≪_K 1/T`。

把 `sum_Ico_mul_inv_sq_le` 用到 `c_i = #{N𝔞 = i+1, (𝔞,𝔮)=1}` 上；
`c` 的部分和被 `#理想 ≪_K N` 控制。 -/
theorem HqCoprimeSq_tail_diff :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ T T' : ℕ, 1 ≤ T → T ≤ T' →
      HqCoprimeSq K q T' - HqCoprimeSq K q T ≤ C / T := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_idealCount_bound K
  refine ⟨4 * C₀, by positivity, fun q _hq T T' hT hTT' => ?_⟩
  set c : ℕ → ℝ := fun i => (coprimeNormFiber K q (i + 1) : ℝ) with hc_def
  have hc : ∀ n, 0 ≤ c n := fun n => Nat.cast_nonneg _
  have hA : ∀ N : ℕ, (∑ i ∈ Finset.range N, c i) ≤ C₀ * (N : ℝ) := by
    intro N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hstep : ∑ i ∈ Finset.range N, c i
          ≤ ∑ i ∈ Finset.range N, ((normFiber K (i + 1)).card : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := coprimeNormFiber_le K q (i + 1)
        have h' : (coprimeNormFiber K q (i + 1) : ℝ) ≤ ((normFiber K (i + 1)).card : ℝ) := by
          exact_mod_cast h
        simpa only [hc_def] using h'
      rw [sum_normFiber_card K N] at hstep
      have hle1 : ((idealsUpTo K N).card : ℝ) ≤ (idealCount K (N : ℝ) : ℝ) := by
        exact_mod_cast idealsUpTo_card_le_idealCount K N
      have hle2 : (idealCount K (N : ℝ) : ℝ) ≤ C₀ * (N : ℝ) :=
        hC₀ (N : ℝ) (by exact_mod_cast hN)
      linarith
  rcases lt_or_eq_of_le hTT' with hlt | heq
  · have hsum : HqCoprimeSq K q T' - HqCoprimeSq K q T
        = ∑ i ∈ Finset.Ico T T', c i * (1 / ((i : ℝ) + 1) ^ 2) := by
      rw [HqCoprimeSq_eq_sum_fiber K q T', HqCoprimeSq_eq_sum_fiber K q T]
      rw [← Finset.sum_Ico_eq_sub
        (fun i => (coprimeNormFiber K q (i + 1) : ℝ) * (1 / ((i : ℝ) + 1) ^ 2))
        (le_of_lt hlt)]
    rw [hsum]
    exact sum_Ico_mul_inv_sq_le c hc hC₀pos hA hT hlt
  · subst heq
    simp only [sub_self]
    positivity

/-! ### 5.4 模块 G 的结构与结论 -/

/-- **模块 G（论文 §6）的正确版本**。

截断和 `S_𝔮(T)` 由 `HqCoprimeSq` 具体给出，**不是自由函数**。
唯一未证的输入是 **Euler 乘积恒等式**：

```
lim_{T→∞} Σ_{N𝔞≤T,(𝔞,𝔮)=1} 1/(N𝔞)² = ζ_K(2)·∏_{𝔭∣𝔮}(1 − 1/(N𝔭)²)。
```

这条需要 Dedekind ζ 的 Euler 乘积（Mathlib pin `c5ea00351c28e24afc9f0f84379aa41082b1188f`
没有；`dedekindZeta` 在那里只有 L-级数定义与类数公式，没有 Euler 乘积），
所以作为结构字段显式给出。

**尾和 `O_K(1/X)` 不需要这个字段**：它由 `HqCoprimeSq_tail_diff` 真证。 -/
structure ModuleGOn (K : Type*) [Field K] [NumberField K] where
  /-- Euler 乘积恒等式（论文第 676–683 行）——本工程唯一的缺口 -/
  eulerProduct : ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ →
    Tendsto (fun T : ℕ => HqCoprimeSq K q T) atTop (nhds (zetaTwo K * eulerFactor K q))

/-- **模块 G 的结论（论文第 684–701 行）**：

```
|Σ_{N𝔞≤X,(𝔞,𝔮)=1} 1/(N𝔞)² − ζ_K(2)·∏(1−1/(N𝔭)²)| ≤ C/X，   X ≥ 1。
```

`C` 只依赖 `K`。证明分三步：

1. Euler 乘积（结构字段）给出 `S_𝔮(T) → ζ_K(2)E_𝔮`；
2. 本文件证的尾差 `S(T')−S(T) ≤ C₀/T` 结合单调性给出 `|lim − S(T)| ≤ C₀/T`；
3. 取 `T = ⌊X⌋₊`，由 `X ≥ 1` 得 `X ≤ 2⌊X⌋₊`，故 `1/T ≤ 2/X`。 -/
theorem ModuleGOn.tail_bound (G : ModuleGOn K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
      |HqCoprimeSqR K q X - zetaTwo K * eulerFactor K q| ≤ C / X := by
  obtain ⟨C₀, hC₀pos, htail⟩ := HqCoprimeSq_tail_diff K
  refine ⟨2 * C₀, by positivity, fun q hq X hX => ?_⟩
  set L : ℝ := zetaTwo K * eulerFactor K q with hL
  set T : ℕ := ⌊X⌋₊ with hTdef
  have hconv : Tendsto (fun T : ℕ => HqCoprimeSq K q T) atTop (nhds L) :=
    G.eulerProduct q hq
  have hmono := HqCoprimeSq_mono K q
  have hTge1 : 1 ≤ T := by
    rw [hTdef]
    exact Nat.le_floor (n := 1) (by exact_mod_cast hX)
  have hXpos : 0 < X := lt_of_lt_of_le one_pos hX
  -- (2a) `L − S(T) ≤ C₀/T`
  have hupper : L - HqCoprimeSq K q T ≤ C₀ / T := by
    have hle : L ≤ HqCoprimeSq K q T + C₀ / T := by
      refine le_of_tendsto hconv ?_
      filter_upwards [eventually_atTop.mpr ⟨T, fun b hb => hb⟩] with b hb
      have h := htail q hq T b hTge1 hb
      linarith
    linarith
  -- (2b) `S(T) ≤ L`
  have hlower : HqCoprimeSq K q T - L ≤ 0 := by
    have hneg : Tendsto (fun T : ℕ => -HqCoprimeSq K q T) atTop (nhds (-L)) := hconv.neg
    have hle : -L ≤ -HqCoprimeSq K q T := by
      refine le_of_tendsto hneg ?_
      filter_upwards [eventually_atTop.mpr ⟨T, fun b hb => hb⟩] with b hb
      have h := hmono hb
      linarith
    linarith
  have habs : |HqCoprimeSq K q T - L| ≤ C₀ / (T : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  -- (3) 把 `1/T` 换成 `2/X`
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : (0 : ℕ) < T := by omega
    exact_mod_cast this
  have hXle : X ≤ 2 * (T : ℝ) := by
    have h1 : (T : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
    have h2 : X < (T : ℝ) + 1 := by
      rw [hTdef]; exact Nat.lt_floor_add_one X
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTge1
    nlinarith
  have hbound : C₀ / (T : ℝ) ≤ 2 * C₀ / X := by
    have hinv : (1 : ℝ) / (T : ℝ) ≤ 2 / X := by
      have h := one_div_le_one_div_of_le hXpos hXle
      have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      have h2 : (2 : ℝ) * (1 / (2 * (T : ℝ))) = 1 / (T : ℝ) := by field_simp
      have h3 : (2 : ℝ) * (1 / X) = 2 / X := by ring
      linarith
    calc C₀ / (T : ℝ) = C₀ * (1 / (T : ℝ)) := by ring
      _ ≤ C₀ * (2 / X) := mul_le_mul_of_nonneg_left hinv (le_of_lt hC₀pos)
      _ = 2 * C₀ / X := by ring
  have hfinal : HqCoprimeSqR K q X = HqCoprimeSq K q T := by
    simp only [HqCoprimeSqR, hTdef]
  rw [hfinal]
  calc |HqCoprimeSq K q T - L| ≤ C₀ / (T : ℝ) := habs
    _ ≤ 2 * C₀ / X := hbound

/-! ## 六、论文反例的 Lean 版本：`H_𝔮(1) = 1` -/

/-- 范数不超过 `1` 的非零整理想只有单位理想。 -/
theorem idealsUpTo_one : idealsUpTo K 1 = {⊤} := by
  classical
  ext I
  rw [mem_idealsUpTo]
  constructor
  · rintro ⟨hI, hle⟩
    have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (absNorm_ne_zero K hI)
    have hone : Ideal.absNorm I = 1 := by omega
    simpa using Ideal.absNorm_eq_one_iff.mp hone
  · intro hI
    rw [Finset.mem_singleton] at hI
    subst hI
    refine ⟨?_, ?_⟩
    · intro h0
      have habs : Ideal.absNorm (⊤ : Ideal (𝓞 K)) = 0 := by
        rw [h0]
        simp
      rw [Ideal.absNorm_top] at habs
      exact one_ne_zero habs
    · simp

/-- **反例的关键一步**：`X = 1` 时只数到单位理想，`H_𝔮(1) = 1`。

而 `η_𝔮 = (λ_K φ_K/Q)(log Q + Σ_𝔮)` 随 `Q = N𝔮` **无界增长**（例如取
`𝔮 = 𝔭^k` 时 `φ_K/Q = 1 − 1/N𝔭` 固定，`log Q` 增长）。
所以把引理 2.4 的范围写成 `∀ X ≥ 1`（旧 `ModuleD`）对真正的调和和是错的。 -/
theorem HqCoprime_one (q : Ideal (𝓞 K)) : HqCoprime K q 1 = 1 := by
  classical
  unfold HqCoprime
  rw [idealsUpTo_one K]
  have hp : ∀ p ∈ primeDivs K q, ¬ (p ∣ (⊤ : Ideal (𝓞 K))) := by
    intro p hp hpdvd
    have hle : (⊤ : Ideal (𝓞 K)) ≤ p := Ideal.dvd_iff_le.mp hpdvd
    have hptop : p = ⊤ := le_antisymm le_top hle
    have h2 := primeDivs_absNorm_ge_two K hp
    rw [hptop, Ideal.absNorm_top] at h2
    omega
  have hfilter : ({⊤} : Finset (Ideal (𝓞 K))).filter
      (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I)) = {⊤} := by
    apply Finset.filter_true_of_mem
    intro I hI
    rw [Finset.mem_singleton] at hI
    subst hI
    exact hp
  rw [hfilter]
  simp [Ideal.absNorm_top]

/-! ## 七、公理审计：没有 `sorryAx`，没有自定义公理 -/

#print axioms sigmaQ_le_log_absNorm
#print axioms eta_abs_le
#print axioms ModuleDOnPaper.lemma_2_4
#print axioms ModuleDOnPaper.sq_error
#print axioms ModuleDOnPaper.I1_bound
#print axioms ModuleDOnGD.I1_bound
#print axioms sum_Ico_mul_inv_sq_le
#print axioms HqCoprimeSq_eq_sum_fiber
#print axioms HqCoprimeSq_tail_diff
#print axioms HqCoprimeSq_mono
#print axioms ModuleGOn.tail_bound

/-! ## 八、缺口清单

### 缺口 1：模块 D 的分析核心不在本文件

论文引理 2.4 的证明链是

```
引理 2.3  H_K(x) = λ_K log x + κ_K + O_K(x^{-1/2})
        → Abel 分部求和
        → Möbius 反演去掉 (𝔞,𝔮)=1
        → 取 X = Q/(8B_K) 得引理 2.4
```

引理 2.3 与 2.4 的**无条件版本**在工程里已经证出：

* `Lemma23Uncond.lemma_2_3`（`Translated.lean` 第 1790 行附近）；
* `Lemma24.lemma_2_4`（`StdBridge.lean` 第 3087 行附近）。

本文件**不重做这两条**，只封装引理 2.4（作为 `ModuleDOnPaper.bound`），
并**真证**了它下游用到的全部代数步骤：

* `sigmaQ_le_log_absNorm`：`Σ_𝔮 ≤ log Q`（论文第 714 行）；
* `eta_abs_le`：`|η_𝔮| ≤ 2λ_K log Q`；
* `abs_H_add_eta_le`：`|H + η| ≤ C + 4λ_K log Q`；
* `ModuleDOnPaper.sq_error`：论文 (2.5) `|H² − η²| ≪_K log Q`；
* `ModuleDOnPaper.I1_bound` / `ModuleDOnGD.I1_bound`：接进 `I_1` 主项估计。

**为什么本文件不能导入 `Lemma24`**：`Lemma24.lean` 自己 `import ModuleGD`，
从 `ModuleGD` 反向导入会形成模块环，Lean 直接拒绝。

### 缺口 2：模块 G 的 Euler 乘积

论文第 676–683 行的恒等式

```
Σ_{(𝔞,𝔮)=1} 1/(N𝔞)² = ζ_K(2)·∏_{𝔭∣𝔮}(1 − 1/(N𝔭)²)
```

需要 **Dedekind ζ 的 Euler 乘积** `ζ_K(s) = ∏_𝔭 (1 − 1/(N𝔭)^s)^{-1}`。
Mathlib pin `c5ea00351c28e24afc9f0f84379aa41082b1188f` 里 `dedekindZeta`
只有 `LSeries` 定义与 s=1 的类数公式，**没有 Euler 乘积**。所以这条单独抽成
`ModuleGOn.eulerProduct` 字段。

**注意**：工程里已有的 `eulerPhi_div_absNorm_eq_prod` 是
`φ_K(𝔮)/N𝔮 = ∏(1 − 1/N𝔭)`，**不是** `ζ_K(2)∏(1 − 1/(N𝔭)²)`，
两者不是一回事，不能直接拿来当模块 G 的 Euler 乘积。
（这个缺口由 `StdBridge.eulerProduct_coprime` 补上。）

### 缺口 3：目标 3 的区间与论文取值不一致（必须指出）

论文第 220 行「存在 `B_K ≥ 1`」，第 227 行取 `X = Q/(8B_K)`。于是

```
X = Q/(8B_K) ≤ Q/8。
```

**所以 `X = Q/(8B_K)` 不在用户指定的区间 `[N𝔮/8, N𝔮]` 内**（除非 `B_K = 1`）。
本文件因此提供两个结构：

* `ModuleDOnGD`：用户指定的 `[N𝔮/8, N𝔮]`，是 `B = 1` 的特例；
* `ModuleDOnPaper`：带参数 `B ≥ 1` 的 `[N𝔮/(8B), N𝔮]`，**包含论文取值**。

`ModuleDOnPaper.toModuleDOnGD` 说明前者是后者的弱化。要真的覆盖引理 2.4
的取值，下游必须用 `ModuleDOnPaper`（或把 `ModuleDOnGD` 的下界改成
`N𝔮/(8B_K)`）。
-/

end RayClassHeckeMoment
