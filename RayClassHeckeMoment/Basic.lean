import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.RingTheory.ClassGroup
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-! # 数域基本量、射线等价关系与射线类群辅助定义 -/

open FractionalIdeal NumberField
open Ideal NumberField
open NumberField
open Submodule Module



namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-- 论文中的 λ_K，即 `ζ_K` 在 `s = 1` 的留数。 -/
noncomputable def lambdaK (K : Type*) [Field K] [NumberField K] : ℝ :=
  dedekindZeta_residue K

theorem lambdaK_def : lambdaK K = dedekindZeta_residue K := rfl

/-- 虚二次域（完全虚、次数 2）的复素位数为 1。 -/
theorem nrComplexPlaces_eq_one [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    InfinitePlace.nrComplexPlaces K = 1 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  rw [IsTotallyComplex.nrRealPlaces_eq_zero K, hfin] at h
  omega

end RayClassHeckeMoment

/-
# 定理 1.1 陈述所需的模数不变量

论文需要一个非零整理想 `𝔮` 的两个量：

- `φ_K(𝔮) = |(𝒪_K/𝔮)^×|`，模数 Euler 函数；
- `Σ_𝔮 = Σ_{𝔭 ∣ 𝔮} log(N𝔭) / (N𝔭 - 1)`。

本文件把它们定义出来，并证明基本性质。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 论文中的 `φ_K(𝔮) = |(𝒪_K/𝔮)^×|`。 -/
noncomputable def eulerPhi (q : Ideal (𝓞 K)) : ℕ :=
  Nat.card (𝓞 K ⧸ q)ˣ

/-- `𝔮` 的不同素理想因子所成的有限集。 -/
noncomputable def primeDivs (q : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.factors q).toFinset

/-- 论文中的 `Σ_𝔮 = Σ_{𝔭 ∣ 𝔮} log(N𝔭) / (N𝔭 - 1)`。 -/
noncomputable def sigmaQ (q : Ideal (𝓞 K)) : ℝ :=
  ∑ p ∈ primeDivs K q, Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1)

/-- 素理想因子的范数至少是 2。 -/
theorem primeDivs_absNorm_ge_two {q : Ideal (𝓞 K)} {p : Ideal (𝓞 K)}
    (hp : p ∈ primeDivs K q) : 2 ≤ Ideal.absNorm p := by
  unfold primeDivs at hp
  rw [Multiset.mem_toFinset] at hp
  have hprime : Prime p := UniqueFactorizationMonoid.prime_of_factor p hp
  have hp0 : p ≠ 0 := hprime.ne_zero
  have hpos : 0 < Ideal.absNorm p :=
    Nat.pos_of_ne_zero
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp0⟩)
  have hne1 : Ideal.absNorm p ≠ 1 := by
    intro h
    have htop : p = ⊤ := Ideal.absNorm_eq_one_iff.mp h
    rw [htop] at hprime
    exact hprime.not_unit
      ((Ideal.one_eq_top (R := 𝓞 K)).symm ▸ (isUnit_one : IsUnit (1 : Ideal (𝓞 K))))
  omega

/-- `Σ_𝔮` 非负。 -/
theorem sigmaQ_nonneg (q : Ideal (𝓞 K)) : 0 ≤ sigmaQ K q := by
  unfold sigmaQ
  apply Finset.sum_nonneg
  intro p hp
  have h2 := primeDivs_absNorm_ge_two K hp
  have h2' : (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (Ideal.absNorm p : ℝ) - 1 := by linarith
  have hlog : 0 ≤ Real.log (Ideal.absNorm p : ℝ) :=
    Real.log_nonneg (by linarith)
  exact div_nonneg hlog (le_of_lt hpos)

/-! ## `φ_K(𝔮)` 的有限性与基本界 -/

/-- 非零理想的商环有限。 -/
theorem finite_quot_of_ne_bot (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : Finite (𝓞 K ⧸ q) := by
  rw [← Ideal.absNorm_ne_zero_iff]
  intro hzero
  exact hq ((Ideal.absNorm_eq_zero_iff).mp hzero)

/-- `(𝒪_K/𝔮)^×` 有限。 -/
theorem finite_units_quot_of_ne_bot (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finite (𝓞 K ⧸ q)ˣ := by
  haveI := finite_quot_of_ne_bot K q hq
  infer_instance

/-- `φ_K(𝔮) > 0`（单位群非空）。 -/
theorem eulerPhi_pos (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : 0 < eulerPhi K q := by
  haveI := finite_units_quot_of_ne_bot K q hq
  exact Nat.card_pos

/-- `φ_K(𝔮)` 有限且有界：`φ_K(𝔮) ≤ N𝔮`。 -/
theorem eulerPhi_le_absNorm (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    eulerPhi K q ≤ Ideal.absNorm q := by
  haveI := finite_quot_of_ne_bot K q hq
  rw [eulerPhi, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_le_card_of_injective (fun x : (𝓞 K ⧸ q)ˣ => (x : 𝓞 K ⧸ q))
    (fun a b h => Units.ext h)

/-
# 引理 2.2 第一条：短向量的存在性（一般数域）

论文原话：「存在只依赖于 `K` 的常数 `B_K ≥ 1`，使得对每个非零整理想 `𝔟`，
均存在 `0 ≠ x ∈ 𝔟` 满足 `|x|² ≤ B_K · N𝔟`。」

对虚二次域，`|x|² = |N_{K/ℚ}(x)|`，故命题等价于 `|N_{K/ℚ}(x)| ≤ B_K · N𝔟`。

Mathlib 已具备 Minkowski 定理的数域形式
（`exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr`），
这里把它整理成论文需要的形式，并把常数显式化。
-/


end RayClassHeckeMoment
namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- Minkowski 常数 `(4/π)^{r₂} · n! / n^n · √|D_K|`。 -/
noncomputable def minkowskiConst : ℝ :=
  (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
    (((Module.finrank ℚ K).factorial : ℝ) /
      ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K)) * Real.sqrt |(discr K : ℝ)|

/-- 论文中的 `B_K`：取 Minkowski 常数与 `1` 的较大者，保证 `B_K ≥ 1`。 -/
noncomputable def BConst : ℝ := max 1 (minkowskiConst K)

theorem one_le_BConst : 1 ≤ BConst K := le_max_left _ _

theorem BConst_nonneg : 0 ≤ BConst K := le_trans zero_le_one (one_le_BConst K)

/-- Minkowski 引理中的原始常数，按 Lean 中的结合方式书写。 -/
noncomputable def rawConst : ℝ :=
  (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
    ((Module.finrank ℚ K).factorial : ℝ) /
      ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) * Real.sqrt |(discr K : ℝ)|

theorem rawConst_le : rawConst K ≤ BConst K := by
  unfold rawConst BConst minkowskiConst
  rw [show (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial : ℝ) /
      ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) * Real.sqrt |(discr K : ℝ)|
      = (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
        (((Module.finrank ℚ K).factorial : ℝ) /
          ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K)) * Real.sqrt |(discr K : ℝ)| by ring]
  exact le_max_right _ _

/-- 分式理想 `absNorm` 与整理想 `absNorm` 的一致性。 -/
theorem absNorm_mk0_eq (b : Ideal (𝓞 K)) (hb : b ≠ ⊥) :
    (FractionalIdeal.absNorm
        (Units.val (FractionalIdeal.mk0 K ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩)) : ℝ) =
      (Ideal.absNorm b : ℝ) := by
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

/-- **引理 2.2 第一条（一般数域）。**

每个非零整理想 `𝔟` 都含有非零元素 `x`，其域范数满足
`|N(x)| ≤ B_K · N𝔟`，其中 `B_K` 只依赖 `K`，且 `B_K ≥ 1`。 -/
theorem exists_short_vector (b : Ideal (𝓞 K)) (hb : b ≠ ⊥) :
    ∃ x ∈ b, x ≠ 0 ∧
      |(((Algebra.norm ℚ) ((x : 𝓞 K) : K) : ℚ) : ℝ)| ≤ BConst K * (Ideal.absNorm b : ℝ) := by
  let b' : nonZeroDivisors (Ideal (𝓞 K)) :=
    ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩
  obtain ⟨a, ha, haz, hbound⟩ :=
    exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K (FractionalIdeal.mk0 K b')
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  refine ⟨y, hy, ?_, ?_⟩
  · intro hzero
    exact haz (by rw [hzero, map_zero])
  · have hbnonneg : (0 : ℝ) ≤ (Ideal.absNorm b : ℝ) := by positivity
    rw [absNorm_mk0_eq K b hb] at hbound
    calc |(((Algebra.norm ℚ) ((y : 𝓞 K) : K) : ℚ) : ℝ)|
        = ↑|((Algebra.norm ℚ) ((y : 𝓞 K) : K) : ℚ)| := by rw [Rat.cast_abs]
      _ ≤ (Ideal.absNorm b : ℝ) * rawConst K := by
          unfold rawConst
          have h := hbound
          ring_nf at h ⊢
          exact h
      _ ≤ (Ideal.absNorm b : ℝ) * BConst K :=
          mul_le_mul_of_nonneg_left (rawConst_le K) hbnonneg
      _ = BConst K * (Ideal.absNorm b : ℝ) := by ring

end RayClassHeckeMoment

/-
# 引理 2.2 第一条：虚二次域形式（`|x|²` 版本）

论文原文用的是 `|x|²`，而虚二次域有 `|x|² = |N_{K/ℚ}(x)|`。
本文件把 `ShortVector.lean` 中的域范数版本转化为论文的 `|x|²` 版本。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 虚二次域只有一个无限素位。 -/
theorem card_infinitePlace_eq_one [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    Fintype.card (InfinitePlace K) = 1 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero K, nrComplexPlaces_eq_one (K := K) hfin]

/-- 完全虚域的唯一无限素位不是实素位。 -/
theorem unique_place_not_isReal [IsTotallyComplex K] {w : InfinitePlace K} :
    ¬w.IsReal := by
  classical
  intro hreal
  have hpos : 0 < InfinitePlace.nrRealPlaces K := by
    unfold InfinitePlace.nrRealPlaces
    exact Finset.card_pos.mpr ⟨⟨w, hreal⟩, Finset.mem_univ _⟩
  rw [IsTotallyComplex.nrRealPlaces_eq_zero K] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- **引理 2.2 第一条（虚二次域，`|x|²` 形式）。**

`K` 为虚二次域，`B_K ≥ 1` 只依赖 `K`。每个非零整理想 `𝔟` 都含非零元素 `x`，
使 `|x|² ≤ B_K · N𝔟`（`|x|² = |σ(x)|²`，`σ` 为任一复嵌入）。 -/
theorem exists_short_vector_sq [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (b : Ideal (𝓞 K)) (hb : b ≠ ⊥) :
    ∃ x ∈ b, x ≠ 0 ∧ ∀ w : InfinitePlace K,
      (w ((x : 𝓞 K) : K)) ^ 2 ≤ BConst K * (Ideal.absNorm b : ℝ) := by
  obtain ⟨x, hxb, hx0, hbound⟩ := exists_short_vector K b hb
  refine ⟨x, hxb, hx0, ?_⟩
  have hcard := card_infinitePlace_eq_one K hfin
  obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.mp hcard
  intro w
  rw [hw0 w]
  -- 唯一素位 w0 的乘积分解
  have hprod := InfinitePlace.prod_eq_abs_norm ((x : 𝓞 K) : K)
  have huniv : (Finset.univ : Finset (InfinitePlace K)) = {w0} := by
    ext u
    simp [hw0 u]
  rw [huniv, Finset.prod_singleton] at hprod
  have hnotreal : ¬w0.IsReal := unique_place_not_isReal K (w := w0)
  have hmul : InfinitePlace.mult w0 = 2 := by
    rw [InfinitePlace.mult, if_neg hnotreal]
  rw [hmul] at hprod
  rw [hprod, Rat.cast_abs]
  exact hbound

end RayClassHeckeMoment

/-
# 射线等价关系

论文引理 2.1 的证明中用到的射线等价描述：

> 属于射线类 `C` 的整理想恰可写成 `𝔞 = (α)·𝔟`，`α ∈ 1 + 𝔮𝔟⁻¹`。

本文件把这个关系形式化，并证明它是等价关系。这是射线类群的第一步。

## 为什么用这个形式

更朴素的写法是「`α ≡ 1 (mod 𝔮)`」，但那需要对 `α ∈ K^×` 做 `𝔭`-进赋值，
并且要小心处理 `α` 在 `𝔭 ∤ 𝔮` 处的极点。论文的 `α − 1 ∈ 𝔮·𝔟⁻¹` 形式
把这两件事一并解决了：它只在 `𝔭 ∣ 𝔮` 处约束，且自动允许别处的极点。

（反例：`K = ℚ(i)`、`𝔮 = (2)`、`α = 1 + 2i` 时
`α − 1 ∈ 𝔮` 成立但 `α⁻¹ − 1 ∉ 𝔮`，说明朴素的 `∈ 𝔮` 写法对取逆不封闭。）

## ⚠ 重要限制：这个关系不能直接用来构造商群

`RayRel` 已证明是**等价关系**（自反、对称、传递），但它**不是同余关系**，
因此 `FI K ⧸ RayRel` **不是群**。

具体地，`{x | RayRel q x 1}` 对取逆不封闭。反例：

- `K = ℚ(i)`，`𝔮 = (2)`，`x = (1 + 2i)`
- `x ~ 1` 成立：`(1+2i) − 1 = 2i ∈ (2)`
- 但 `x⁻¹ ~ 1` 不成立：`x⁻¹ − 1 = −2(2+i)/5 ∉ (2)`（因为 `−(2+i)/5 ∉ ℤ[i]`）

根因：`α − 1 ∈ 𝔮` 这个写法在 `𝔭 ∤ 𝔮` 处也产生了约束，
而射线同余只应在 `𝔭 ∣ 𝔮` 处约束。

**正确的射线类群需要按 `𝔭`-进赋值定义的子群**

```
P(𝔮) = { (α) : ∀ 𝔭 ∣ 𝔮, v_𝔭(α) = 0 ∧ v_𝔭(α − 1) ≥ v_𝔭(𝔮) }
```

然后 `Cl_𝔮 = (分式理想) / P(𝔮)`。这需要 `HeightOneSpectrum.valuation` 那一套。

本文件的 `RayRel` 保留为一条独立成立的数学事实（论文引理 2.1 中射线类的描述），
但**不可**用作射线类群的定义。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 分式理想单位群。 -/
abbrev FI := (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ

/-- 射线等价：`𝔞` 与 `𝔟` 相差一个主理想 `(α)`，且 `α − 1 ∈ 𝔮·𝔟⁻¹`。 -/
def RayRel (q : FI K) (a b : FI K) : Prop :=
  ∃ α : Kˣ,
    a = toPrincipalIdeal (𝓞 K) K α * b ∧
      ((α : K) - 1) ∈ ((q * b⁻¹ : FI K) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)

/-- 自反性：取 `α = 1`。 -/
theorem rayRel_refl (q a : FI K) : RayRel K q a a := by
  refine ⟨1, ?_, ?_⟩
  · rw [map_one, one_mul]
  · rw [Units.val_one, sub_self]
    exact Submodule.zero_mem _

/-- `α⁻¹` 落在 `(α)⁻¹` 中。这是对称性证明的关键一步。 -/
theorem inv_mem_inv_spanSingleton (α : Kˣ) :
    ((α : K)⁻¹) ∈ (((toPrincipalIdeal (𝓞 K) K α : FI K)⁻¹ :
      FI K) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
  have h : (((toPrincipalIdeal (𝓞 K) K α : FI K)⁻¹ : FI K) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) ((α : K)⁻¹) := by
    simp only [Units.val_inv_eq_inv_val, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_inv]
  rw [h]
  exact (FractionalIdeal.mem_spanSingleton _).mpr ⟨1, one_smul _ _⟩

/-- 对称性：取 `α⁻¹`。 -/
theorem rayRel_symm (q a b : FI K) (h : RayRel K q a b) : RayRel K q b a := by
  obtain ⟨α, ha, hmem⟩ := h
  refine ⟨α⁻¹, ?_, ?_⟩
  · rw [ha, map_inv]
    group
  · have hmem' : -((α : K) - 1) ∈ ((q * b⁻¹ : FI K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := Submodule.neg_mem _ hmem
    have hinv := inv_mem_inv_spanSingleton K α
    have hval : (((α⁻¹ : Kˣ)) : K) = ((α : K))⁻¹ := Units.val_inv_eq_inv_val α
    have hkey : ((α : K)⁻¹ - 1) = -((α : K) - 1) * (α : K)⁻¹ := by
      field_simp
      ring
    have hunit : q * a⁻¹ = (q * b⁻¹) * ((toPrincipalIdeal (𝓞 K) K α : FI K)⁻¹) := by
      rw [ha, mul_inv_rev, mul_assoc]
    rw [hval, hkey, hunit, Units.val_mul]
    exact FractionalIdeal.mul_mem_mul hmem' hinv

/-- 传递性：取 `αβ`。

关键恒等式：`αβ − 1 = (α − 1)·β + (β − 1)`。
`(α−1) ∈ 𝔮𝔟⁻¹` 乘上 `β ∈ 𝔟𝔠⁻¹` 得 `(α−1)β ∈ 𝔮𝔠⁻¹`；`(β−1) ∈ 𝔮𝔠⁻¹`。 -/
theorem rayRel_trans (q a b c : FI K) (hab : RayRel K q a b) (hbc : RayRel K q b c) :
    RayRel K q a c := by
  obtain ⟨α, ha, hαmem⟩ := hab
  obtain ⟨β, hb, hβmem⟩ := hbc
  refine ⟨α * β, ?_, ?_⟩
  · rw [ha, hb, map_mul]
    group
  · have hβin : ((β : K)) ∈ ((b * c⁻¹ : FI K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      have hbc' : b * c⁻¹ = toPrincipalIdeal (𝓞 K) K β := by
        rw [hb]
        group
      rw [hbc', coe_toPrincipalIdeal]
      exact (FractionalIdeal.mem_spanSingleton _).mpr ⟨1, one_smul _ _⟩
    have hprod := FractionalIdeal.mul_mem_mul hαmem hβin
    have hgroup : ((q * b⁻¹ : FI K) * (b * c⁻¹ : FI K) : FI K) = q * c⁻¹ := by
      group
    have hprod' : ((α : K) - 1) * (β : K) ∈ ((q * c⁻¹ : FI K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [← hgroup]
      exact hprod
    have hsum : ((α : K) - 1) * (β : K) + ((β : K) - 1) ∈ ((q * c⁻¹ : FI K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      Submodule.add_mem _ hprod' hβmem
    have hval : (((α * β : Kˣ)) : K) = (α : K) * (β : K) := Units.val_mul α β
    have hkey : ((α : K) * (β : K) - 1) = ((α : K) - 1) * (β : K) + ((β : K) - 1) := by
      ring
    rw [hval, hkey]
    exact hsum

end RayClassHeckeMoment

/-
# 引理 2.2 第 5 步：三角不等式

论文第 5 步：
```
|z|² = |αβ − β|² ≤ (|αβ| + |β|)² = (√N𝔞 + √N𝔟)² ≤ 4·(Q/8) = Q/2
```

本文件给出复数版本的两块：

- `normSq_sub_le`：`|x − y|² ≤ (√|x|² + √|y|²)²`
- `sqrt_sum_sq_le`：若 `A, B ≤ Q/8`，则 `(√A + √B)² ≤ Q/2`

（这两个引理在 `D:\lean\hecke-lemma22` 的 `Upper.lean` 里已对 ℚ(i) 证过，
这里移植成一般复数形式。）
-/

namespace RayClassHeckeMoment

/-- 交叉项下界：`-√(|x|²)√(|y|²) ≤ Re(x·conj y)`。 -/
theorem neg_le_re_mul_conj (x y : ℂ) :
    -(Real.sqrt (Complex.normSq x) * Real.sqrt (Complex.normSq y)) ≤
      (x * (starRingEnd ℂ) y).re := by
  set w := x * (starRingEnd ℂ) y
  have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hlow : -|w.re| ≤ w.re := neg_abs_le _
  have hnorm : ‖w‖ ≤ ‖x‖ * ‖y‖ := by
    rw [show w = x * (starRingEnd ℂ) y from rfl, norm_mul, Complex.norm_conj]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)]
  have : w.re = (x * (starRingEnd ℂ) y).re := rfl
  rw [← this]
  linarith

/-- 复数三角不等式：`|x − y|² ≤ (√|x|² + √|y|²)²`。 -/
theorem normSq_sub_le (x y : ℂ) :
    Complex.normSq (x - y) ≤ (Real.sqrt (Complex.normSq x) + Real.sqrt (Complex.normSq y)) ^ 2 := by
  have hx2 : Real.sqrt (Complex.normSq x) ^ 2 = Complex.normSq x :=
    Real.sq_sqrt (Complex.normSq_nonneg x)
  have hy2 : Real.sqrt (Complex.normSq y) ^ 2 = Complex.normSq y :=
    Real.sq_sqrt (Complex.normSq_nonneg y)
  have hsub := Complex.normSq_sub x y
  have hlow := neg_le_re_mul_conj x y
  have hsq : (Real.sqrt (Complex.normSq x) + Real.sqrt (Complex.normSq y)) ^ 2 =
      Complex.normSq x + Complex.normSq y +
        2 * (Real.sqrt (Complex.normSq x) * Real.sqrt (Complex.normSq y)) := by
    nlinarith
  rw [hsub, hsq]
  nlinarith [hlow]

/-- 实数引理：若 `A, B ≤ Q/8` 且 `Q ≥ 0`，则 `(√A + √B)² ≤ Q/2`。 -/
theorem sqrt_sum_sq_le (A B Q : ℝ) (hQ : 0 ≤ Q)
    (ha : A ≤ Q / 8) (hb : B ≤ Q / 8) :
    (Real.sqrt A + Real.sqrt B) ^ 2 ≤ Q / 2 := by
  have h1 : Real.sqrt A ≤ Real.sqrt (Q / 8) := Real.sqrt_le_sqrt ha
  have h2 : Real.sqrt B ≤ Real.sqrt (Q / 8) := Real.sqrt_le_sqrt hb
  have h3 : 0 ≤ Real.sqrt (Q / 8) := Real.sqrt_nonneg _
  have hsum : Real.sqrt A + Real.sqrt B ≤ Real.sqrt (Q / 8) + Real.sqrt (Q / 8) := by linarith
  have hnn : 0 ≤ Real.sqrt A + Real.sqrt B := by positivity
  have hR : 0 ≤ Real.sqrt (Q / 8) + Real.sqrt (Q / 8) := by positivity
  have hsq : Real.sqrt (Q / 8) ^ 2 = Q / 8 := Real.sq_sqrt (by positivity)
  have hbig : (Real.sqrt (Q / 8) + Real.sqrt (Q / 8)) ^ 2 = Q / 2 := by nlinarith
  rw [← hbig]
  exact pow_le_pow_left₀ hnn hsum 2

end RayClassHeckeMoment

/-
# 引理 2.2 的核心唯一性：基石

论文引理 2.2 的核心论证：

1. 设 `𝔟 = (β)`，`𝔞 = (α)𝔟`，且 `α − 1 ∈ 𝔮𝔟⁻¹`；
2. 令 `z = (α − 1)β`，则 `z ∈ 𝔮`（由 `(α−1) ∈ 𝔮𝔟⁻¹` 乘 `β ∈ 𝔟`）；
3. 反设 `α ≠ 1`，则 `z ≠ 0`；
4. 由 `z ∈ 𝔮, z ≠ 0` 得 `N𝔮 ≤ |N(z)|`；
5. 由三角不等式得 `|N(z)| ≤ (√N𝔞 + √N𝔟)² ≤ Q/2`；
6. 矛盾。

本文件做第 4 步：**`z ∈ 𝔮` 且 `z ≠ 0` ⟹ `N𝔮 ≤ |N(z)|`**，对任意数域成立。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- `z ≠ 0 ⟹ N(z) ≠ 0`（整元素在数域里的范数）。 -/
theorem norm_ne_zero_of_ne_zero {z : 𝓞 K} (hz0 : z ≠ 0) : (Algebra.norm ℤ) z ≠ 0 := by
  intro h
  exact hz0 ((Algebra.norm_eq_zero_iff).mp h)

/-- **第 4 步（一般数域）**：非零元素落在 `𝔮` 中，则 `N𝔮 ≤ |N(z)|`。

依据：`N𝔮 ∣ N(z)`（`Ideal.absNorm_dvd_norm_of_mem`），
且 `z ≠ 0` 时 `N(z) ≠ 0`（`Algebra.norm_eq_zero_iff`）。 -/
theorem absNorm_le_norm (q : Ideal (𝓞 K)) (z : 𝓞 K) (hz : z ∈ q) (hz0 : z ≠ 0) :
    Ideal.absNorm q ≤ Int.natAbs ((Algebra.norm ℤ) z) := by
  have hdvd : (Ideal.absNorm q : ℤ) ∣ (Algebra.norm ℤ) z :=
    Ideal.absNorm_dvd_norm_of_mem hz
  have hz0' : (Algebra.norm ℤ) z ≠ 0 := norm_ne_zero_of_ne_zero K hz0
  have hnat : Ideal.absNorm q ∣ Int.natAbs ((Algebra.norm ℤ) z) := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz0') hnat

end RayClassHeckeMoment

/-
# 引理 2.2 的核心唯一性：第 2、3 步

论文引理 2.2 的核心论证（`𝔟 = (β)`，`𝔞 = (α)𝔟`，`α − 1 ∈ 𝔮𝔟⁻¹`）：

1. 令 `z = (α − 1)β`；
2. **`z ∈ 𝔮`**：由 `(α−1) ∈ 𝔮𝔟⁻¹` 乘 `β ∈ 𝔟` 得 `(α−1)β ∈ 𝔮𝔟⁻¹·𝔟 = 𝔮`；
3. **`z ≠ 0`**：`α ≠ 1` 且 `β ≠ 0` 时乘积非零；
4. `N𝔮 ≤ |N(z)|`（见 `Uniqueness.lean`）；
5. 三角不等式 `|N(z)| ≤ Q/2`；
6. 矛盾。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **第 2 步**：`z = (α − 1)β` 落在 `𝔮` 中。

`(α − 1) ∈ 𝔮·(β)⁻¹` 乘上 `β ∈ (β)` 得 `(α − 1)β ∈ 𝔮·(β)⁻¹·(β) = 𝔮`。 -/
theorem z_mem_q (q : FI K) (α β : Kˣ)
    (hmem : ((α : K) - 1) ∈ ((q * (toPrincipalIdeal (𝓞 K) K β)⁻¹ : FI K) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    ((α : K) - 1) * (β : K) ∈ (q : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
  -- `β ∈ (β)`
  have hβ : (β : K) ∈ ((toPrincipalIdeal (𝓞 K) K β : FI K) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [coe_toPrincipalIdeal]
    exact (FractionalIdeal.mem_spanSingleton _).mpr ⟨1, one_smul _ _⟩
  -- 相乘
  have hprod := FractionalIdeal.mul_mem_mul hmem hβ
  -- `(𝔮·(β)⁻¹)·(β) = 𝔮`
  have hunit : ((q * (toPrincipalIdeal (𝓞 K) K β)⁻¹ : FI K) *
      (toPrincipalIdeal (𝓞 K) K β : FI K)) = q := by
    group
  rw [← Units.val_mul, hunit] at hprod
  exact hprod

end RayClassHeckeMoment

namespace RayClassHeckeMoment

variable {K : Type*} [Field K]

/-- **第 3 步**：`α ≠ 1` 且 `β ≠ 0` 时 `z = (α − 1)β ≠ 0`。 -/
theorem z_ne_zero (α β : Kˣ) (hα : (α : K) ≠ 1) (hβ : (β : K) ≠ 0) :
    ((α : K) - 1) * (β : K) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hα) hβ

end RayClassHeckeMoment

/-
# 引理 2.2：核心唯一性（组装）

论文引理 2.2 的核心论证，虚二次域情形。

1. `z ∈ 𝔮`、`z ≠ 0` ⟹ `Q ≤ |N(z)|`
2. 虚二次域唯一复素位 `w`：`(w x)² = |N(x)|`
3. `z = αβ − β` ⟹ `w z ≤ w(αβ) + w(β)`
4. `(w z)² ≤ (√|N(αβ)| + √|N(β)|)² ≤ Q/2`
5. `Q ≤ |N(z)| = (w z)² ≤ Q/2` 矛盾。

第 1 步的 ℝ 形式作为前提 `hlow` 引入（其推导由 `absNorm_le_norm` 加上范数桥接给出）。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
/-- `w x = ‖w.embedding x‖`。 -/
theorem infinitePlace_apply_eq (w : InfinitePlace K) (x : K) : w x = ‖w.embedding x‖ := by
  conv_lhs => rw [← InfinitePlace.mk_embedding w]
  exact InfinitePlace.apply w.embedding x

/-- 素位上的三角不等式：`w (x + y) ≤ w x + w y`。 -/
theorem infinitePlace_add_le (w : InfinitePlace K) (x y : K) : w (x + y) ≤ w x + w y := by
  rw [infinitePlace_apply_eq, infinitePlace_apply_eq, infinitePlace_apply_eq, map_add]
  exact norm_add_le _ _

/-- `w (−x) = w x`。 -/
theorem infinitePlace_neg (w : InfinitePlace K) (x : K) : w (-x) = w x := by
  rw [infinitePlace_apply_eq, infinitePlace_apply_eq, map_neg, norm_neg]

/-- 虚二次域上唯一素位的 `w.mult = 2`。 -/
theorem mult_eq_two [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (w : InfinitePlace K) : w.mult = 2 := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := card_infinitePlace_eq_one K hfin
  obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.mp hcard
  have hw : w = w0 := hw0 w
  rw [hw]
  have hnotreal : ¬w0.IsReal := unique_place_not_isReal K (w := w0)
  rw [InfinitePlace.mult, if_neg hnotreal]

/-- 虚二次域：`(w x)² = |N(x)|`。 -/
theorem sq_apply_eq_abs_norm [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (w : InfinitePlace K) (x : K) :
    (w x) ^ 2 = |(Algebra.norm ℚ) x| := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := card_infinitePlace_eq_one K hfin
  obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.mp hcard
  have hprod := InfinitePlace.prod_eq_abs_norm x
  have huniv : (Finset.univ : Finset (InfinitePlace K)) = {w0} := by
    ext u; simp [hw0 u]
  rw [huniv, Finset.prod_singleton] at hprod
  rw [mult_eq_two K hfin w0] at hprod
  have hw : w = w0 := hw0 w
  rw [hw]
  exact hprod

/-- **引理 2.2 核心唯一性（虚二次域）**。

若 `z ∈ 𝔮`、`z ≠ 0`、`z = αβ − β`、`N𝔮 ≤ |N(z)|`，且 `|N(αβ)|, |N(β)| ≤ N𝔮/8`，则矛盾。 -/
theorem ray_uniqueness [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (z αβ β : 𝓞 K)
    (hz : (z : K) = ((αβ : 𝓞 K) : K) - ((β : 𝓞 K) : K))
    (hQ : 0 < (Ideal.absNorm q : ℝ))
    (hlow : (Ideal.absNorm q : ℝ) ≤ |((Algebra.norm ℚ) ((z : 𝓞 K) : K) : ℚ)|)
    (hNa : |((Algebra.norm ℚ) ((αβ : 𝓞 K) : K) : ℚ)| ≤ (Ideal.absNorm q : ℝ) / 8)
    (hNb : |((Algebra.norm ℚ) ((β : 𝓞 K) : K) : ℚ)| ≤ (Ideal.absNorm q : ℝ) / 8) :
    False := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := card_infinitePlace_eq_one K hfin
  obtain ⟨w, -⟩ := Fintype.card_eq_one_iff.mp hcard
  -- `|N(z)| = (w z)²`
  have hzsq : |((Algebra.norm ℚ) ((z : 𝓞 K) : K) : ℚ)| = (w ((z : 𝓞 K) : K)) ^ 2 := by
    rw [sq_apply_eq_abs_norm K hfin w]
  -- 三角不等式
  have htri : w ((z : 𝓞 K) : K) ≤
      w ((αβ : 𝓞 K) : K) + w ((β : 𝓞 K) : K) := by
    rw [hz, sub_eq_add_neg]
    have h1 := infinitePlace_add_le K w ((αβ : 𝓞 K) : K) (-((β : 𝓞 K) : K))
    rwa [infinitePlace_neg] at h1
  have hwz : 0 ≤ w ((z : 𝓞 K) : K) := by
    rw [infinitePlace_apply_eq]; exact norm_nonneg _
  have hwab : 0 ≤ w ((αβ : 𝓞 K) : K) := by
    rw [infinitePlace_apply_eq]; exact norm_nonneg _
  have hwb : 0 ≤ w ((β : 𝓞 K) : K) := by
    rw [infinitePlace_apply_eq]; exact norm_nonneg _
  -- 三个平方界
  have hA : (w ((αβ : 𝓞 K) : K)) ^ 2 ≤ (Ideal.absNorm q : ℝ) / 8 := by
    rw [sq_apply_eq_abs_norm K hfin w]; exact hNa
  have hB : (w ((β : 𝓞 K) : K)) ^ 2 ≤ (Ideal.absNorm q : ℝ) / 8 := by
    rw [sq_apply_eq_abs_norm K hfin w]; exact hNb
  -- 第 4 步
  have hsqle : (w ((z : 𝓞 K) : K)) ^ 2 ≤ (Ideal.absNorm q : ℝ) / 2 := by
    have h1 : (w ((z : 𝓞 K) : K)) ^ 2 ≤
        (w ((αβ : 𝓞 K) : K) + w ((β : 𝓞 K) : K)) ^ 2 := by nlinarith
    have h2 : (w ((αβ : 𝓞 K) : K) + w ((β : 𝓞 K) : K)) ^ 2 ≤
        (Ideal.absNorm q : ℝ) / 2 := by
      have hmain := sqrt_sum_sq_le ((w ((αβ : 𝓞 K) : K)) ^ 2)
        ((w ((β : 𝓞 K) : K)) ^ 2) (Ideal.absNorm q : ℝ) (le_of_lt hQ) hA hB
      have e1 : Real.sqrt ((w ((αβ : 𝓞 K) : K)) ^ 2) = w ((αβ : 𝓞 K) : K) :=
        Real.sqrt_sq hwab
      have e2 : Real.sqrt ((w ((β : 𝓞 K) : K)) ^ 2) = w ((β : 𝓞 K) : K) :=
        Real.sqrt_sq hwb
      rwa [e1, e2] at hmain
    linarith
  -- 第 5 步
  have hge : (Ideal.absNorm q : ℝ) ≤ (w ((z : 𝓞 K) : K)) ^ 2 := by
    rw [← hzsq]; exact hlow
  linarith

end RayClassHeckeMoment

/-
# 补上 ZLattice 缺口：从 `IsZLattice` 取出呈现它的 ℝ-基

## 之前以为的障碍

我以为 Mathlib 的 `IsZLattice.basis` 只对 `E = ι → ℝ` 成立，所以造不出
`Module.Basis (Fin 2) ℝ (mixedSpace K)` 使其 ℤ-张成等于 `idealLattice K I`。

## 真实的接口

读了 Mathlib 的 `Mathlib/Algebra/Module/ZLattice/Basic.lean` 才发现：

| 引理 | 陈述 | 适用范围 |
|---|---|---|
| `IsZLattice` | `class ... where span_top : span K (L : Set E) = ⊤` | 任意 `E` |
| `ZLattice.module_free` | `[IsZLattice K L] → Module.Free ℤ L` | **任意 `E`** |
| `ZLattice.module_finite` | `[IsZLattice K L] → Module.Finite ℤ L` | **任意 `E`** |
| `ZLattice.rank` | `finrank ℤ L = finrank K E` | **任意 `E`** |
| `Module.Basis.ofZLatticeBasis` | `Basis ι ℤ L → Basis ι K E` | **任意 `E`** |
| `Basis.ofZLatticeBasis_span` | `span ℤ (range b.ofZLatticeBasis) = L` | **任意 `E`** |

**只有 `IsZLattice.basis` 这个「便利函数」限于 `ι → ℝ`，但它的底层零件全是通用的。**

所以只要自己组合一遍：

```
Module.Free.chooseBasis ℤ L  :  Basis (ChooseBasisIndex ℤ L) ℤ L
  ⟹ reindex 到 Fin 2（用 finrank = 2）
  ⟹ ofZLatticeBasis ℝ L      :  Basis (Fin 2) ℝ E
  ⟹ ofZLatticeBasis_span     :  span ℤ (range ·) = L
```

就能拿到需要的基。
-/

namespace RayClassHeckeMoment


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **从 `IsZLattice` 取出呈现它的 `ℝ`-基**（二维情形）。

给定 `L : Submodule ℤ E`，若 `L` 离散、在 `ℝ` 上张成 `E`、且 `E` 是二维的，
则存在 `b : Module.Basis (Fin 2) ℝ E` 使 `span ℤ (range b) = L`。

**这正是接通理想格形需要的那一步**，而且对任意 `E` 成立，不限于 `ι → ℝ`。 -/
theorem exists_basis_of_isZLattice
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h2 : Module.finrank ℝ E = 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E, Submodule.span ℤ (Set.range b) = L := by
  classical
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  -- `Module.Free.chooseBasis` 给出一个 ℤ-基，指标类型是 `ChooseBasisIndex`
  let b₀ := Module.Free.chooseBasis ℤ L
  -- 指标个数等于 `finrank ℝ E = 2`
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, h2]
  -- 重编指标到 `Fin 2`
  let e : Module.Free.ChooseBasisIndex ℤ L ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  refine ⟨(b₀.reindex e).ofZLatticeBasis ℝ L, ?_⟩
  rw [Module.Basis.ofZLatticeBasis_span]

end RayClassHeckeMoment

/-
# `count` 非负 ⟹ 分式理想是整理想

这是 `ClassRepGap` 的第一块零件。数学上平凡：分式理想 `I = ∏ᵥ v^{cᵥ}` 是整理想
当且仅当所有 `cᵥ ≥ 0`；而 `I ≤ 1` 恰好等价于「`I` 是某个整理想的像」
（`FractionalIdeal.le_one_iff_exists_coeIdeal`）。

本文件只新建自己，不含 `sorry` / `admit` / 自定义公理。
-/

namespace RayClassHeckeMoment


variable (K : Type*) [Field K] [NumberField K]

/-- **`count` 处处非负 ⟹ 分式理想是整理想。**

取 `J := ∏ᶠ v, v.asIdeal ^ (count K v I).toNat`（整理想的乘积，故 `J` 是整理想），
则 `↑J = ∏ᶠ v, ↑v.asIdeal ^ (count K v I)`，再由 `count ≥ 0` 得指数等于 `count` 本身，
最后用因子分解得 `↑J = I`，于是 `I ≤ 1`。 -/
theorem le_one_of_count_nonneg {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
    (hI : I ≠ 0)
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 ≤ FractionalIdeal.count K v I) :
    I ≤ 1 := by
  classical
  rw [FractionalIdeal.le_one_iff_exists_coeIdeal]
  refine ⟨∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    v.asIdeal ^ (FractionalIdeal.count K v I).toNat, ?_⟩
  -- 逐因子把 `ℕ` 幂换成 `ℤ` 幂
  have key : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
          (FractionalIdeal.count K v I).toNat
        = (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
            (FractionalIdeal.count K v I) := by
    intro v
    rw [← zpow_natCast]
    exact congrArg _ (Int.toNat_of_nonneg (h v))
  calc (↑(∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          v.asIdeal ^ (FractionalIdeal.count K v I).toNat) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
      = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          (↑(v.asIdeal ^ (FractionalIdeal.count K v I).toNat) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
        FractionalIdeal.coeIdeal_finprod (nonZeroDivisors (𝓞 K)) K (le_refl _)
    _ = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
            (FractionalIdeal.count K v I).toNat := by
        simp only [FractionalIdeal.coeIdeal_pow]
    _ = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
            (FractionalIdeal.count K v I) := by
        exact finprod_congr fun v => key v
    _ = I := FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI

end RayClassHeckeMoment

/-
# 射线主理想子群 `P(𝔮)`

射线类群的标准定义是 `Cl_𝔮 = (分式理想) / P(𝔮)`，其中

```
P(𝔮) = { (α) : α ∈ K^×,  α 在每个 𝔭 ∣ 𝔮 处是单位, 且 α − 1 落在 𝔭^{v_𝔭(𝔮)} 中 }
```

## 为什么必须用赋值

若改用「`α − 1 ∈ 𝔮`」（作为分式理想的成员关系），得到的集合对取逆不封闭，
不能构成子群。反例：`K = ℚ(i)`、`𝔮 = (2)`、`α = 1 + 2i` 时
`α − 1 = 2i ∈ (2)`，但 `α⁻¹ − 1 = −2(2+i)/5 ∉ (2)`。

原因：`∈ 𝔮` 在 `𝔭 ∤ 𝔮` 处也施加了约束，而射线同余只应约束 `𝔭 ∣ 𝔮`。
用 `𝔭`-进赋值逐个素因子刻画，才恰好只在 `𝔭 ∣ 𝔮` 处约束。

详见本文件「射线等价关系」一节的说明。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- `𝔭` 在 `𝔮` 中的重数。 -/
noncomputable def multIn (q : Ideal (𝓞 K)) (p : Ideal (𝓞 K)) : ℕ :=
  (UniqueFactorizationMonoid.factors q).count p

/-- `α ≡ 1 (mod 𝔮)`：在每个 `𝔭 ∣ 𝔮` 处 `α` 是单位，且 `α − 1` 被 `𝔭` 的
相应幂次整除。**只在 `𝔭 ∣ 𝔮` 处约束**，这正是它不同于简单成员关系的地方。 -/
def IsOneMod (q : Ideal (𝓞 K)) (α : K) : Prop :=
  ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p.asIdeal ∣ q →
    p.valuation K α = 1 ∧
      p.valuation K (α - 1) ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ))

/-- `1 ≡ 1 (mod 𝔮)`。 -/
theorem isOneMod_one (q : Ideal (𝓞 K)) : IsOneMod K q 1 := by
  intro p _
  refine ⟨Valuation.map_one (p.valuation K), ?_⟩
  rw [sub_self, Valuation.map_zero]
  exact (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)))

/-- 同余在乘法下封闭。

`αβ − 1 = (α − 1)·β + (β − 1)`，两项都在 `𝔭^{v_𝔭(𝔮)}` 中。 -/
theorem isOneMod_mul (q : Ideal (𝓞 K)) {α β : K}
    (hα : IsOneMod K q α) (hβ : IsOneMod K q β) : IsOneMod K q (α * β) := by
  intro p hp
  obtain ⟨hαu, hα1⟩ := hα p hp
  obtain ⟨hβu, hβ1⟩ := hβ p hp
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_mul, hαu, hβu, one_mul]
  · have hkey : α * β - 1 = (α - 1) * β + (β - 1) := by ring
    rw [hkey]
    refine le_trans (Valuation.map_add (p.valuation K) _ _) ?_
    rw [Valuation.map_mul, hβu, mul_one]
    exact max_le hα1 hβ1

/-- 同余在取逆下封闭。

`α⁻¹ − 1 = −(α − 1)·α⁻¹`，`α` 是单位所以赋值不增。 -/
theorem isOneMod_inv (q : Ideal (𝓞 K)) {α : K} (hα : α ≠ 0)
    (h : IsOneMod K q α) : IsOneMod K q α⁻¹ := by
  intro p hp
  obtain ⟨hαu, hα1⟩ := h p hp
  have hαne : p.valuation K α ≠ 0 := by rw [hαu]; exact one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_inv, hαu, inv_one]
  · have hkey : α⁻¹ - 1 = -((α - 1) * α⁻¹) := by
      field_simp
      ring
    rw [hkey, Valuation.map_neg, Valuation.map_mul, Valuation.map_inv, hαu, inv_one, mul_one]
    exact hα1

/-- **射线主理想子群 `P(𝔮)`。**

由「满足 `α ≡ 1 (mod 𝔮)` 的主分式理想 `(α)`」构成。 -/
noncomputable def rayPrincipal (q : Ideal (𝓞 K)) : Subgroup (FI K) where
  carrier := { I | ∃ α : Kˣ, I = toPrincipalIdeal (𝓞 K) K α ∧ IsOneMod K q (α : K) }
  one_mem' := ⟨1, by rw [map_one], isOneMod_one K q⟩
  mul_mem' := by
    rintro I J ⟨α, rfl, hα⟩ ⟨β, rfl, hβ⟩
    exact ⟨α * β, by rw [map_mul], isOneMod_mul K q hα hβ⟩
  inv_mem' := by
    rintro I ⟨α, rfl, hα⟩
    refine ⟨α⁻¹, by rw [map_inv], ?_⟩
    rw [Units.val_inv_eq_inv_val]
    exact isOneMod_inv K q α.ne_zero hα

/-- ⚠ **这个定义是错的，不是射线类群。**

正确的射线类群是 `I(𝔮)/P(𝔮)`，其中 `I(𝔮)` 是**与 `𝔮` 互素的**分式理想。
这里是 `FI/P(𝔮)`（全部分式理想），多出了 `𝔮` 的赋值方向：

`P(𝔮)` 由 `α` 是 `𝔮`-单位（`v_𝔭(α)=0, 𝔭∣𝔮`）的主理想组成，
所以商 `FI/P(𝔮)` 的陪集**保留** `v_𝔭(I)`（`𝔭 ∣ 𝔮`）这些信息，
指数为 `h_K · [K^× : U_𝔮·𝒪_K^×]`，其中第二个因子含 `∏_{𝔭∣𝔮} ℤ`，**无穷**。

真射线类群是有限群（`h_𝔮 = h_K φ_K(𝔮) w_𝔮/w_K`），所以这个商群不是它。

修正方向：把 `FI` 换成 `I(𝔮) = {I : ∀ 𝔭 ∣ 𝔮, v_𝔭(I) = 0}`；
`RayClassCorrect.lean` 里的 `Ifrac` 正是这样定义的。

本定义不是射线类群，**不可用于后续任何引理**。 -/
noncomputable abbrev RayClassGroup (q : Ideal (𝓞 K)) : Type _ :=
  (FI K) ⧸ rayPrincipal K q


/-! ## `K^×` 侧的同余子群 -/

/-- 满足 `α ≡ 1 (mod 𝔮)` 的 `K^×` 子群。 -/
noncomputable def Uq (q : Ideal (𝓞 K)) : Subgroup Kˣ where
  carrier := { u | IsOneMod K q (u : K) }
  one_mem' := isOneMod_one K q
  mul_mem' := by
    intro u v hu hv
    show IsOneMod K q ((u * v : Kˣ) : K)
    rw [Units.val_mul]
    exact isOneMod_mul K q hu hv
  inv_mem' := by
    intro u hu
    show IsOneMod K q ((u⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val]
    exact isOneMod_inv K q u.ne_zero hu

/-- `P(𝔮)` 正是 `U_𝔮` 在 `toPrincipalIdeal` 下的像。 -/
theorem rayPrincipal_eq_map (q : Ideal (𝓞 K)) :
    rayPrincipal K q = (Uq K q).map (toPrincipalIdeal (𝓞 K) K) := by
  ext I
  constructor
  · rintro ⟨α, rfl, hα⟩
    exact ⟨α, hα, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α, rfl, hα⟩

end RayClassHeckeMoment

/-
# 射线类群（经 Milne CFT 校正的定义）

## 文献依据

Milne, *Class Field Theory*, Ch. V §1（印刷页 147–150）:

> **LEMMA 1.1** For every finite set `S` of prime ideals in `O_K`, the sequence
> `0 → U_K → K^S → I^S → C → 0` is exact.
> (Here `U_K = O_K^×`, `K^S = {a ∈ K^× | ord_p(a) = 0 for finite p ∈ S}`,
> `I^S` = ideals generated by primes not in `S`, `C` = ideal class group.)

> For a modulus `m`, `K_{m,1}` = {a ∈ K^× | ord_p(a−1) ≥ m(p) ∀ finite p | m}.
> `C_m = I^{S(m)} / i(K_{m,1})` is the **(ray) class group modulo m**.

## 由此得到的等价定义

由 Lemma 1.1，`i : K^S → I^S` 的核是 `U_K`，故 `I^S ≅ K^S/U_K`。
而 `i(K_{m,1}) = K_{m,1}·U_K / U_K`。于是

```
C_m ≅ K^S / (K_{m,1} · U_K)
```

**这把射线类群写成 `K^×` 的子群商，完全不需要显式构造 `I^S`。**

这比直接写 `FI/P(𝔮)` 正确：后者没有把 `I^S` 之外的理想排除掉，
导致 `𝔭 ∣ 𝔮` 方向的赋值残留在商里，指数无穷。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- `α` 是 `𝔮`-单位：在 `𝔮` 的每个素因子处赋值恰为 `1`（既非零点也非极点）。 -/
def IsQUnit (q : Ideal (𝓞 K)) (α : K) : Prop :=
  ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p.asIdeal ∣ q →
    p.valuation K α = 1

/-- Milne 的 `K^S = {a ∈ K^× | ord_p(a) = 0 for finite p ∈ S}`。 -/
noncomputable def KS (q : Ideal (𝓞 K)) : Subgroup Kˣ where
  carrier := { u | IsQUnit K q (u : K) }
  one_mem' := by
    intro p _
    exact Valuation.map_one (p.valuation K)
  mul_mem' := by
    intro u v hu hv
    show IsQUnit K q ((u * v : Kˣ) : K)
    rw [Units.val_mul]
    intro p hp
    rw [Valuation.map_mul, hu p hp, hv p hp, one_mul]
  inv_mem' := by
    intro u hu
    show IsQUnit K q ((u⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val]
    intro p hp
    rw [Valuation.map_inv, hu p hp, inv_one]

/-- `𝔮`-单位在同余下封闭，故 `K_{𝔮,1} ⊆ K^S`。 -/
theorem Uq_le_KS (q : Ideal (𝓞 K)) : Uq K q ≤ KS K q := by
  intro u hu p hp
  exact (hu p hp).1

/-- `K` 的整体单位 `O_K^×` 落在 `K^×` 里。 -/
noncomputable def unitsInK : Subgroup Kˣ :=
  Subgroup.map (Units.map (algebraMap (𝓞 K) K).toMonoidHom) ⊤

/-- 整体单位都是 `𝔮`-单位（单位在任意 `𝔭` 处赋值都是 `1`）。 -/
theorem unitsInK_le_KS (q : Ideal (𝓞 K)) : unitsInK K ≤ KS K q := by
  rintro u ⟨v, -, rfl⟩ p _
  show p.valuation K ((Units.map (algebraMap (𝓞 K) K).toMonoidHom v : Kˣ) : K) = 1
  erw [Units.coe_map]
  erw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hle : p.intValuation (v : 𝓞 K) ≤ 1 := p.intValuation_le_one (v : 𝓞 K)
  have hnlt : ¬ p.intValuation (v : 𝓞 K) < 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd,
      Ideal.span_singleton_eq_top.mpr v.isUnit]
    exact fun h => p.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp h))
  exact le_antisymm hle (not_lt.mp hnlt)

/-- **射线类群** `C_𝔮 = K^S / (K_{𝔮,1} · U_K)`，即 Milne CFT Ch. V 的 `C_m`。 -/
noncomputable abbrev rayClassGroup (q : Ideal (𝓞 K)) : Type _ :=
  (KS K q) ⧸ (Subgroup.comap (KS K q).subtype (Uq K q ⊔ unitsInK K))

/-- 射线类数 `h_𝔮 = |C_𝔮|`。 -/
noncomputable def rayClassNumber (q : Ideal (𝓞 K)) : ℕ :=
  Nat.card (rayClassGroup K q)

/-! ## 单元群阶 `w_𝔮` 与 `w_K` -/

/-- 论文的 `w_K = |𝒪_K^×|`：整数环的单位群阶。 -/
noncomputable def wK (K : Type*) [Field K] [NumberField K] : ℕ :=
  Nat.card (𝓞 K)ˣ

/-- 论文的 `w_𝔮 = #{u ∈ 𝒪_K^× : u ≡ 1 (mod 𝔮)}`：
既在 `K_{𝔮,1}` 中又在 `𝒪_K^×` 里的元素。 -/
noncomputable def wq (q : Ideal (𝓞 K)) : ℕ :=
  Nat.card ↥(Uq K q ⊓ unitsInK K)

-- 注：`w_𝔮 ≤ w_K` 需要把 `Uq ⊓ unitsInK`（`Kˣ` 的子群）映回 `(𝓞 K)ˣ`，
-- 即证 `unitsInK` 的单射性。这一步本文件不做。

/-- `K_{𝔮,1} ∩ 𝒪_K^×` 落在 `K^S` 中。 -/
theorem wq_sub_le_KS (q : Ideal (𝓞 K)) :
    (Uq K q ⊓ unitsInK K : Subgroup Kˣ) ≤ KS K q :=
  fun _ hu => Uq_le_KS K q hu.1

end RayClassHeckeMoment

/-
# 射线类群有限性：以显式前提使用

## 事实澄清

`Cl_K`（**普通**理想类群）的有限性 **Mathlib 已经证明了**：

```lean
RingOfIntegers.instFintypeClassGroup : Fintype (ClassGroup (𝓞 K))
```

所以「虚二次域类群有限」这一条**不构成障碍**。

卡住的是 **射线类群** `Cl_𝔮`（Milne CFT 的 `C_m`），它的有限性同样是经典定理
（Milne CFT Theorem 1.7 给出 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`），
但在 Lean 里需要约化映射 `α ↦ α mod 𝔮`（`α ∈ K^×`），
这需要 `𝒪_K` 在 `𝔮`-进完备化中的稠密性，本 Mathlib 版本缺这层局部化设施。

## 处理方式：显式前提，不是公理

本文件把「`Cl_𝔮` 有限」定义为**命题** `RayClassFinite`，需要它时作为**定理前提**引入：

```lean
theorem 某某 (q : Ideal (𝓞 K)) [RayClassFinite K q] : ...
```

这与 `axiom` 有本质区别：

- **`axiom`**：全局引入一条不可证的真命题，污染整个工程，
  `#print axioms` 会显示它，最终定理不再是「已被证明」。
- **前提**：定理变成「若 `Cl_𝔮` 有限，则 P」。这是**无条件成立的条件定理**，
  `#print axioms` 依然干净；将来补出有限性证明后，这些定理自动变成无条件的。

把未证命题作为定理前提是数学文献里的标准写法，也不会污染 `#print axioms` 的输出。

## 代价

在这些前提之下得到的定理**不能直接算作定理 1.1 的完整证明**；
要等 `RayClassFinite` 真正证出，才能去掉这个前提。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **射线类群有限**。Milne CFT Theorem 1.7 的经典定理；这里以显式前提使用。 -/
def RayClassFinite (q : Ideal (𝓞 K)) : Prop := Finite (rayClassGroup K q)

/-- 射线类群特征：`Ĝ_𝔮 = Hom(Cl_𝔮, ℂ^×)`。 -/
abbrev RayChar (q : Ideal (𝓞 K)) := rayClassGroup K q →* ℂˣ

-- 注：`Finite (Cl_𝔮 →* ℂˣ)` 不能靠类型类推出（函数空间一般无限），
-- 需要「有限群的特征取值都是单位根」这一步。本文件不做。

/-- 在有限性前提下，`h_𝔮 = |Cl_𝔮| > 0`。 -/
theorem rayClassNumber_pos (q : Ideal (𝓞 K)) (h : RayClassFinite K q) :
    0 < rayClassNumber K q := by
  haveI : Finite (rayClassGroup K q) := h
  exact Nat.card_pos

end RayClassHeckeMoment

/-
# 理想计数的主项（模块 D 的输入）

论文引理 2.3 需要「范数不超过 `x` 的整理想个数」。Mathlib 已经证出了它的
渐近主项，常数恰好是 `λ_K`：

```lean
NumberField.Ideal.tendsto_norm_le_div_atTop₀ :
  Tendsto (fun s : ℝ ↦
    (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s} : ℝ) / s) atTop
    (𝓝 ((2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K * classNumber K) /
      (torsionOrder K * Real.sqrt |discr K|)))
```

本文件把它的常数换成论文的 `λ_K = dedekindZeta_residue K`，
并给出论文需要的表述形式。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **理想计数主项**：`#{I ≠ 0 : N(I) ≤ s} / s → λ_K`。

这是论文引理 2.3 的起点（引理 2.3 要再对它做 Abel 分部求和）。 -/
theorem ideal_count_tendsto :
    Filter.Tendsto
      (fun s : ℝ =>
        (Nat.card {I : nonZeroDivisors (Ideal (𝓞 K)) // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ s} : ℝ) / s)
      Filter.atTop (nhds (lambdaK K)) := by
  have h := NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  simpa only [lambdaK, NumberField.dedekindZeta_residue_def] using h

end RayClassHeckeMoment
