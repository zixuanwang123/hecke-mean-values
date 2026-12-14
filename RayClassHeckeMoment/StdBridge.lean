import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic
import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.IBound
import RayClassHeckeMoment.ModuleGD
import RayClassHeckeMoment.Rebuild
import RayClassHeckeMoment.Translated

/-! # `StdBridge`：`S_K` 的双截断分解与 Euler 乘积（标准射线类群） -/
open Filter Ideal NumberField
open Ideal NumberField
open Ideal NumberField Filter Topology
open Ideal NumberField IsDedekindDomain Filter Topology
open scoped BigOperators
open scoped BigOperators ComplexConjugate
open scoped Classical


/-
# `S_K` 的双截断分解在标准射线类群上重建

全部内容建立在标准射线类群

```
rayClassGroupStd K q = I(𝔮)/P_𝔮
```

与由它定义的特征群 `RayCharStd K q = rayClassGroupStd K q →* ℂˣ`（`Rebuild`）之上。
本文件不含 `sorry` / `admit` / 自定义公理。

## 内容

1. **把 `P_χ(T)` 按射线类分组。**
   定义逐类截断调和和
   `uStd K q T C = Σ_{N𝔞≤T, 𝔞 的类 = C} 1/N𝔞`，
   证明 `Pchi K (pinnedWStd K q χ) T = Σ_C χ(C)·uStd K q T C`。
   这一步是 `FinalEstimates.StdFinalGap` 表格里「S_K 与逐类调和和的转移」这一格；
   在 `J/P_𝔮` 上只能把 `HestWiring.hPX/hPY` 作为输入假设，而该群无限，
   那条接线不能搬。这里在有限群上把它变成定理。

2. **`S_K` 的对角化。**
   - 无条件版（逐截断点）：`I1` 的对角化，把
     `Σ_{χ≠1} P_χ(Y)·conj P_χ(X)` 化成
     `h_𝔮·Σ_C u_C(X)u_C(Y) − (Σ_C u_C(X))(Σ_C u_C(Y))`；
   - 极限版：以「逐类极限 ℓ_C 存在」为显式前提，证明
     `Σ_{χ≠1} |L_K(1,χ)|² = h_𝔮·Σ_C |ℓ_C|² − |Σ_C ℓ_C|²`。
   两处都只调用泛型零件 `diagonalization_generic`（它只要求有限交换群）。

3. **双截断四项分解。**
   `SKStd K q = I1 + I2 + I3 + I4`，四个分量由 `double_truncation` 给出，
   并用泛型件 `I2_bound`/`I3_bound`/`I4_bound` 给出三条尾项界。

4. **把对角化接到逐类极限上。**
   `LK_eq_sum_classLimit_of_tendsto` 由「`u_C(T) → ℓ_C`」推出
   `L_K(1,χ) = Σ_C χ(C)ℓ_C`（极限唯一性），
   `SKStd_diagonalization_of_tendsto` 再把它接进对角线公式。

## 哪些零件是泛型的（已 `#check` 确认）

| 零件 | 位置 | 对群的依赖 |
|---|---|---|
| `double_truncation` | `Truncation.lean` | 无（`ι` 完全抽象） |
| `diagonalization_generic` | `RayClassCorrect.lean` | 无（任意有限交换群 `G`） |
| `sum_char_mul_conj_eq` | `RayClassCorrect.lean` | 无（任意有限交换群 `G`） |
| `I2_bound` / `I3_bound` / `I4_bound` | `IBound.lean` | 无（`ι` 完全抽象） |
| `I1_delta_cancels` / `J2_main_term_cancels` | `RayClassCorrect.lean` | 无（`ι` 完全抽象） |
| `sum_erase_one` | `Hest.lean` | 无（任意有限交换群） |
| `card_monoidHom_units_eq` | `CardDual.lean` | 无（任意有限交换群） |

**只适用于 `J/P_𝔮` 的特化版本**是 `char_sum_diagonalization_correct`、
`double_truncation_correct`、`SK_correct_four_terms`（`RayClassCorrect.lean`）
与 `I1_diagonalized`、`I1_reduced_to_diagonal`（`Hest.lean`）。它们的证明本身
没有用到该群的特殊性，这里在有限群上按同样的证明重写。

## 关于 `hconv`

`SKStd_diagonalization_of_tendsto` 需要「逐类极限存在」这一分析前提（`hconv`）。
这不是群论问题，而是「每个射线类的狄利克雷级数在 `s = 1` 收敛」；
这里把它写成具名假设 `hconv`。

另外，`SKStd_four_terms` 的 `I_1` 离主项 `mainTermStd` 的估计（论文 §5 的
主项分析）不在本文件范围内：本文件只把 `S_K` 的分解与对角化接到有限群上。
-/



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、记号：`t` 对应的无平方因子理想与它的范数 -/

/-- 子集 `t ⊆ primeDivs 𝔮` 对应的无平方因子理想 `𝔡_t = ∏_{𝔭∈t} 𝔭`。 -/
noncomputable def radProd (t : Finset (Ideal (𝓞 K))) : Ideal (𝓞 K) :=
  ∏ p ∈ t, p

/-- `𝔡_t` 的范数 `N𝔡_t = ∏_{𝔭∈t} N𝔭`。 -/
noncomputable def radNorm (t : Finset (Ideal (𝓞 K))) : ℕ :=
  ∏ p ∈ t, Ideal.absNorm p

/-- `𝔡_t` 的范数就是 `radNorm t`（`absNorm` 是幺半群同态，见 `map_prod`）。 -/
theorem absNorm_radProd (t : Finset (Ideal (𝓞 K))) :
    Ideal.absNorm (radProd K t) = radNorm K t := by
  unfold radProd radNorm
  exact map_prod (Ideal.absNorm) (fun p => p) t

omit [NumberField K] in
/-- 若 `t` 中每个理想都非零，则 `radProd t ≠ 0`。 -/
theorem radProd_ne_zero {t : Finset (Ideal (𝓞 K))} (h : ∀ p ∈ t, p ≠ ⊥) :
    radProd K t ≠ ⊥ := by
  classical
  induction t using Finset.induction with
  | empty => simp [radProd]
  | insert a s ha ih =>
      have ha0 : a ≠ ⊥ := h a (Finset.mem_insert_self a s)
      have hs0 : ∀ p ∈ s, p ≠ ⊥ := fun p hp => h p (Finset.mem_insert_of_mem hp)
      rw [radProd, Finset.prod_insert ha]
      intro hzero
      rcases Ideal.mul_eq_bot.mp hzero with h1 | h2
      · exact ha0 h1
      · exact ih hs0 h2

/-- `radNorm` 为正（`t` 中元素都非零时）。 -/
theorem radNorm_pos {t : Finset (Ideal (𝓞 K))} (h : ∀ p ∈ t, p ≠ ⊥) :
    0 < radNorm K t := by
  have h0 := radProd_ne_zero K h
  rw [← absNorm_radProd K t]
  exact Nat.pos_of_ne_zero (absNorm_ne_zero K h0)

/-- 若 `p ∈ primeDivs 𝔮`，则 `p` 是素理想。 -/
theorem primeDivs_isPrime {q : Ideal (𝓞 K)} {p : Ideal (𝓞 K)}
    (hp : p ∈ primeDivs K q) : p.IsPrime := by
  unfold primeDivs at hp
  exact Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp))

/-- 若 `p ∈ primeDivs 𝔮`，则 `p ≠ 0`。 -/
theorem primeDivs_ne_zero {q : Ideal (𝓞 K)} {p : Ideal (𝓞 K)}
    (hp : p ∈ primeDivs K q) : p ≠ ⊥ := by
  unfold primeDivs at hp
  have hpr := UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp)
  simpa [Ideal.zero_eq_bot] using hpr.ne_zero

/-! ## 二、每点：`∀ 𝔭∈t, 𝔭 ∣ I` 等价于 `𝔡_t ∣ I` -/

/-- **多个素理想的乘积整除某理想，当且仅当每个素理想都整除它**。

对 `t` 归纳：`t = insert a s` 时，`a` 与 `∏_{p∈s} p` 互素
（不同的极大理想互素），于是由 `IsCoprime.mul_dvd` 合并。 -/
theorem radProd_dvd_iff {t : Finset (Ideal (𝓞 K))}
    (hP : ∀ p ∈ t, p.IsPrime) (h0 : ∀ p ∈ t, p ≠ ⊥) (I : Ideal (𝓞 K)) :
    radProd K t ∣ I ↔ ∀ p ∈ t, p ∣ I := by
  classical
  constructor
  · intro h p hp
    rw [radProd] at h
    exact dvd_trans (Finset.dvd_prod_of_mem (fun p : Ideal (𝓞 K) => p) hp) h
  · intro h
    induction t using Finset.induction with
    | empty => simp [radProd]
    | insert a s ha ih =>
        have haP : a.IsPrime := hP a (Finset.mem_insert_self a s)
        have ha0 : a ≠ ⊥ := h0 a (Finset.mem_insert_self a s)
        have hP' : ∀ p ∈ s, p.IsPrime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
        have h0' : ∀ p ∈ s, p ≠ ⊥ := fun p hp => h0 p (Finset.mem_insert_of_mem hp)
        have hsI : radProd K s ∣ I :=
          ih hP' h0' (fun p hp => h p (Finset.mem_insert_of_mem hp))
        have hcop : IsCoprime a (radProd K s) := by
          rw [radProd]
          refine IsCoprime.prod_right fun p hp => ?_
          have hpP : p.IsPrime := hP' p hp
          have hp0 : p ≠ ⊥ := h0' p hp
          have hne : a ≠ p := by rintro rfl; exact ha hp
          exact Ideal.isCoprime_iff_sup_eq.mpr
            (Ideal.IsMaximal.coprime_of_ne (haP.isMaximal ha0) (hpP.isMaximal hp0) hne)
        have haI : a ∣ I := h a (Finset.mem_insert_self a s)
        have hmul : a * radProd K s ∣ I := IsCoprime.mul_dvd hcop haI hsI
        rw [radProd, Finset.prod_insert ha]
        simpa [radProd] using hmul

/-! ## 三、点态双射：被 `𝔡` 整除的理想 ↔ `𝔡·J` -/

/-- **被 `𝔡_t` 整除的理想的调和和等于 `(1/N𝔡_t)·H_K(⌊T/N𝔡_t⌋)`**。

证明：`J ↦ 𝔡_t·J` 把「范数不超过 `⌊T/N𝔡_t⌋` 的非零理想」双射到
「范数不超过 `T` 且被 `𝔡_t` 整除的非零理想」（`absNorm` 乘性），
再用 `Finset.sum_image`。 -/
theorem sum_dvd_eq_mul_Hq {t : Finset (Ideal (𝓞 K))}
    (h0 : ∀ p ∈ t, p ≠ ⊥) (T : ℕ) :
    (∑ I ∈ (idealsUpTo K T).filter (fun I => radProd K t ∣ I),
        1 / (Ideal.absNorm I : ℝ))
      = (1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t) := by
  classical
  have hD0 : radProd K t ≠ ⊥ := radProd_ne_zero K h0
  have hN0 : 0 < radNorm K t := radNorm_pos K h0
  set s : Finset (Ideal (𝓞 K)) := idealsUpTo K (T / radNorm K t) with hs
  set F : Ideal (𝓞 K) → Ideal (𝓞 K) := fun J => radProd K t * J with hF
  have himage : Finset.image F s = (idealsUpTo K T).filter (fun I => radProd K t ∣ I) := by
    ext I
    constructor
    · intro hI
      obtain ⟨J, hJs, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨hJ0, hNJ⟩ := (mem_idealsUpTo K).mp hJs
      have hmulne : radProd K t * J ≠ ⊥ := by
        intro hzero
        rcases Ideal.mul_eq_bot.mp hzero with h1 | h2
        · exact hD0 h1
        · exact hJ0 h2
      refine Finset.mem_filter.mpr ⟨(mem_idealsUpTo K).mpr ⟨hmulne, ?_⟩,
        dvd_mul_right (radProd K t) J⟩
      rw [map_mul, absNorm_radProd]
      rw [Nat.mul_comm (radNorm K t)]
      exact (Nat.le_div_iff_mul_le hN0).mp hNJ
    · intro hI
      obtain ⟨hIup, hdvd⟩ := Finset.mem_filter.mp hI
      obtain ⟨hI0, hNI⟩ := (mem_idealsUpTo K).mp hIup
      obtain ⟨J, hJ⟩ := hdvd
      have hJ0 : J ≠ ⊥ := by
        intro hJbot
        exact hI0 (by rw [hJ, hJbot]; simp)
      refine Finset.mem_image.mpr ⟨J, (mem_idealsUpTo K).mpr ⟨hJ0, ?_⟩, hJ.symm⟩
      have hnorm : Ideal.absNorm I = radNorm K t * Ideal.absNorm J := by
        rw [hJ, map_mul, absNorm_radProd]
      rw [hnorm] at hNI
      exact (Nat.le_div_iff_mul_le hN0).mpr (by rw [Nat.mul_comm]; exact hNI)
  have hinj : Set.InjOn F ↑s := by
    intro J1 _ J2 _ heq
    simp only [hF] at heq
    exact mul_left_cancel₀ hD0 heq
  rw [← himage, Finset.sum_image hinj]
  unfold Hq
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [hF]
  rw [map_mul, absNorm_radProd, Nat.cast_mul, one_div_mul_one_div]

/-! ## 四、截断点的数值事实：`Hq 0 = 0` 与精确 Möbius 展开 -/

/-- `Hq K 0 = 0`：范数不超过 `0` 的非零理想不存在。 -/
theorem Hq_zero : Hq K 0 = 0 := by
  unfold Hq
  have hempty : idealsUpTo K 0 = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨I, hI⟩ := hne
    obtain ⟨hI0, hIle⟩ := (mem_idealsUpTo K).mp hI
    exact hI0 ((Ideal.absNorm_eq_zero_iff).mp (Nat.le_zero.mp hIle))
  rw [hempty, Finset.sum_empty]

/-- **引理 2.4 的精确 Möbius 展开**（论文 (mobius-harmonic)，第 314–321 行）。

```
H_𝔮(T) = Σ_{t ⊆ primeDivs 𝔮, N𝔡_t ≤ T} μ(t)·(1/N𝔡_t)·H_K(⌊T/N𝔡_t⌋)。
```

注意 `N𝔡_t > T` 的项自动为零（此时 `⌊T/N𝔡_t⌋ = 0`、`H_K(0) = 0`），
所以写成只对 `N𝔡_t ≤ T` 求和不需要额外补项。 -/
theorem HqCoprime_eq_mobius_truncated (q : Ideal (𝓞 K)) (T : ℕ) :
    HqCoprime K q T
      = ∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
          mobiusSign t * ((1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t)) := by
  classical
  set s : Finset (Ideal (𝓞 K)) := primeDivs K q with hs
  have hinner : ∀ t ∈ s.powerset,
      (∑ I ∈ (idealsUpTo K T).filter (fun I => ∀ p ∈ t, p ∣ I),
          1 / (Ideal.absNorm I : ℝ))
        = (1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t) := by
    intro t ht
    have hP : ∀ p ∈ t, p.IsPrime := fun p hp =>
      primeDivs_isPrime K (Finset.mem_powerset.mp ht hp)
    have h0 : ∀ p ∈ t, p ≠ ⊥ := fun p hp =>
      primeDivs_ne_zero K (Finset.mem_powerset.mp ht hp)
    have hf : (idealsUpTo K T).filter (fun I => ∀ p ∈ t, p ∣ I)
        = (idealsUpTo K T).filter (fun I => radProd K t ∣ I) := by
      refine Finset.filter_congr fun I _ => ?_
      exact (radProd_dvd_iff K hP h0 I).symm
    rw [hf, sum_dvd_eq_mul_Hq K h0 T]
  rw [HqCoprime_eq_mobius_sum K q T]
  rw [← hs]
  -- 把 `N𝔡_t > T` 的项扔掉（它们本来就等于 0）
  have hsub : s.powerset.filter (fun t => radNorm K t ≤ T) ⊆ s.powerset :=
    Finset.filter_subset _ _
  have hzero : ∀ t ∈ s.powerset, t ∉ s.powerset.filter (fun t => radNorm K t ≤ T) →
      mobiusSign t * ((1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t)) = 0 := by
    intro t ht hnot
    have hlt : T < radNorm K t := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨ht, le_of_not_gt hle⟩)
    have hdiv : T / radNorm K t = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv, Hq_zero, mul_zero, mul_zero]
  have hstep : (∑ t ∈ s.powerset,
        mobiusSign t * ((1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t)))
      = ∑ t ∈ s.powerset.filter (fun t => radNorm K t ≤ T),
        mobiusSign t * ((1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t)) :=
    (Finset.sum_subset hsub hzero).symm
  have hall : (∑ t ∈ s.powerset,
        mobiusSign t * (∑ I ∈ (idealsUpTo K T).filter (fun I => ∀ p ∈ t, p ∣ I),
          1 / (Ideal.absNorm I : ℝ)))
      = ∑ t ∈ s.powerset,
        mobiusSign t * ((1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hinner t ht]
  rw [hall, hstep]

/-! ## 五、有限 Euler 乘积及对数导数（论文第 350–368 行） -/

/-- `∏_{𝔭∈t} (1/N𝔭) = 1/N𝔡_t`。 -/
theorem prod_one_div_radNorm (t : Finset (Ideal (𝓞 K))) :
    ∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ)) = 1 / (radNorm K t : ℝ) := by
  rw [radNorm, Nat.cast_prod]
  simp only [one_div]
  rw [Finset.prod_inv_distrib]

/-- **Möbius 加权和等于 Euler 乘积**（论文第 358–362 行）：
`Σ_{t} μ(t)/N𝔡_t = F_𝔮`。 -/
theorem sum_mobius_div_radNorm (q : Ideal (𝓞 K)) :
    ∑ t ∈ (primeDivs K q).powerset, mobiusSign t * (1 / (radNorm K t : ℝ))
      = eulerProductF K q := by
  rw [← mobius_eulerProduct K q]
  exact Finset.sum_congr rfl fun t _ => by rw [prod_one_div_radNorm K t]

/-- **有限 Euler 乘积的对数导数**（论文第 363–368 行）：
`−Σ_{t} μ(t)·log(N𝔡_t)/N𝔡_t = F_𝔮·Σ_𝔮`。

由 `mobius_log_eulerProduct` 把 `(∑_{𝔭∈t} log N𝔭)` 写成 `log(N𝔡_t)`、
把 `∏ (1/N𝔭)` 写成 `1/N𝔡_t` 得到。 -/
theorem mobius_log_radNorm_eq (q : Ideal (𝓞 K)) :
    (∑ t ∈ (primeDivs K q).powerset,
        mobiusSign t * (Real.log (radNorm K t : ℝ) * (1 / (radNorm K t : ℝ))))
      = -(eulerProductF K q * sigmaQ K q) := by
  classical
  have hterm : ∀ t ∈ (primeDivs K q).powerset,
      mobiusSign t * ((∑ p ∈ t, Real.log (Ideal.absNorm p : ℝ)) *
          ∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ)))
        = mobiusSign t * (Real.log (radNorm K t : ℝ) * (1 / (radNorm K t : ℝ))) := by
    intro t ht
    congr 1
    have hpos : ∀ p ∈ t, (Ideal.absNorm p : ℝ) ≠ 0 := fun p hp =>
      ne_of_gt (primeDivs_absNorm_pos K (Finset.mem_powerset.mp ht hp))
    have h1 : (∑ p ∈ t, Real.log (Ideal.absNorm p : ℝ))
        = Real.log (radNorm K t : ℝ) := by
      rw [radNorm, Nat.cast_prod, Real.log_prod hpos]
    have h2 : (∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ))) = 1 / (radNorm K t : ℝ) :=
      prod_one_div_radNorm K t
    rw [h1, h2]
  calc (∑ t ∈ (primeDivs K q).powerset,
        mobiusSign t * (Real.log (radNorm K t : ℝ) * (1 / (radNorm K t : ℝ))))
      = ∑ t ∈ (primeDivs K q).powerset,
          mobiusSign t * ((∑ p ∈ t, Real.log (Ideal.absNorm p : ℝ)) *
            ∏ p ∈ t, (1 / (Ideal.absNorm p : ℝ))) :=
        (Finset.sum_congr rfl hterm).symm
    _ = -(eulerProductF K q * sigmaQ K q) := by
        rw [sigmaQ]
        have h := mobius_log_eulerProduct K q
        linarith

/-- `F_𝔮 = φ_K(𝔮)/N𝔮`（论文第 350–356 行）。 -/
theorem eulerProductF_eq (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    eulerProductF K q = (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ) :=
  (eulerPhi_div_absNorm_eq_prod_primeDivs (K := K) q hq).symm

/-- `F_𝔮 ≥ 0`。 -/
theorem eulerProductF_nonneg (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    0 ≤ eulerProductF K q := by
  rw [eulerProductF_eq K q hq]
  positivity

/-- `F_𝔮 ≤ 1`（`φ_K(𝔮) ≤ N𝔮`）。 -/
theorem eulerProductF_le_one (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    eulerProductF K q ≤ 1 := by
  rw [eulerProductF_eq K q hq]
  have hQ : (0 : ℝ) < (Ideal.absNorm q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_ne_zero K hq)
  rw [div_le_one hQ]
  exact_mod_cast eulerPhi_le_absNorm K q hq

/-- `eta` 用 Euler 乘积表示：`η_𝔮 = λ_K·F_𝔮·(log Q + Σ_𝔮)`。 -/
theorem eta_eq_eulerProductF (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    eta K q = lambdaK K * eulerProductF K q
      * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) := by
  rw [eta_eq K q, ← eulerProductF_eq K q hq]

/-! ## 六、初等估计 -/

/-- 子集上的乘积不超过全集上的乘积（因子都 `≥ 1`）。 -/
theorem prod_absNorm_le_prod_of_subset {s t : Finset (Ideal (𝓞 K))} (h : t ⊆ s)
    (hf : ∀ p ∈ s, (1 : ℝ) ≤ (Ideal.absNorm p : ℝ)) :
    ∏ p ∈ t, (Ideal.absNorm p : ℝ) ≤ ∏ p ∈ s, (Ideal.absNorm p : ℝ) := by
  classical
  have h1 : 1 ≤ ∏ p ∈ s \ t, (Ideal.absNorm p : ℝ) :=
    Finset.one_le_prod fun p hp => hf p (Finset.mem_sdiff.mp hp).1
  have h2 : 0 ≤ ∏ p ∈ t, (Ideal.absNorm p : ℝ) :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hf p (h hp))
  calc ∏ p ∈ t, (Ideal.absNorm p : ℝ)
      = 1 * ∏ p ∈ t, (Ideal.absNorm p : ℝ) := (one_mul _).symm
    _ ≤ (∏ p ∈ s \ t, (Ideal.absNorm p : ℝ)) * ∏ p ∈ t, (Ideal.absNorm p : ℝ) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = ∏ p ∈ s, (Ideal.absNorm p : ℝ) := Finset.prod_sdiff h

/-- 素因子范数都 `≥ 1`。 -/
theorem one_le_primeDivs_absNorm {q p : Ideal (𝓞 K)} (hp : p ∈ primeDivs K q) :
    (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
  have h := primeDivs_absNorm_ge_two K hp
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast h
  linarith

/-- **`N𝔡_t ≤ N𝔮`**（`t ⊆ primeDivs 𝔮`，`𝔮 ≠ 0`）。 -/
theorem radNorm_le_absNorm {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    {t : Finset (Ideal (𝓞 K))} (ht : t ⊆ primeDivs K q) :
    (radNorm K t : ℝ) ≤ (Ideal.absNorm q : ℝ) := by
  have hf : ∀ p ∈ primeDivs K q, (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) :=
    fun p hp => one_le_primeDivs_absNorm K hp
  have hprod_le : ∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ)
      ≤ (Ideal.absNorm q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast prod_primeDivs_absNorm_le_absNorm K q hq
  calc (radNorm K t : ℝ) = ∏ p ∈ t, (Ideal.absNorm p : ℝ) := by
        rw [radNorm, Nat.cast_prod]
    _ ≤ ∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ) :=
        prod_absNorm_le_prod_of_subset K ht hf
    _ ≤ (Ideal.absNorm q : ℝ) := hprod_le

/-- **`2^{ω_K(𝔮)} ≤ N𝔮`**（每个素因子的范数 `≥ 2`）。 -/
theorem two_pow_card_le_absNorm (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    (2 : ℝ) ^ (primeDivs K q).card ≤ (Ideal.absNorm q : ℝ) := by
  have hnf : ∀ p ∈ primeDivs K q, (2 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
    intro p hp
    exact_mod_cast primeDivs_absNorm_ge_two K hp
  have hprod_le : ∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ)
      ≤ (Ideal.absNorm q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast prod_primeDivs_absNorm_le_absNorm K q hq
  calc (2 : ℝ) ^ (primeDivs K q).card = ∏ p ∈ primeDivs K q, (2 : ℝ) := by
        rw [Finset.prod_const]
    _ ≤ ∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => by norm_num) hnf
    _ ≤ (Ideal.absNorm q : ℝ) := hprod_le

/-- `1/√(N𝔡_t) = ∏_{𝔭∈t} 1/√(N𝔭)`。 -/
theorem one_div_sqrt_radNorm (t : Finset (Ideal (𝓞 K))) :
    (1 : ℝ) / Real.sqrt (radNorm K t : ℝ)
      = ∏ p ∈ t, (1 / Real.sqrt (Ideal.absNorm p : ℝ)) := by
  have hsqrt : Real.sqrt (radNorm K t : ℝ)
      = ∏ p ∈ t, Real.sqrt (Ideal.absNorm p : ℝ) := by
    rw [radNorm, Nat.cast_prod]
    exact Real.sqrt_prod t (fun p _ => by positivity)
  rw [hsqrt]
  simp only [one_div, Finset.prod_inv_distrib]

/-- **`Σ_{t⊆s} 1/√(N𝔡_t) = ∏_{𝔭∈s} (1 + 1/√(N𝔭))`**。 -/
theorem sum_one_div_sqrt_radNorm (q : Ideal (𝓞 K)) :
    (∑ t ∈ (primeDivs K q).powerset, (1 : ℝ) / Real.sqrt (radNorm K t : ℝ))
      = ∏ p ∈ primeDivs K q, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [one_div_sqrt_radNorm K t]

/-- **常数 `C_K`**：把所有小素理想（`N𝔭 ≤ 15`）的因子吸收进来。

论文说「把范数小于一个固定阈值的有限多个素理想吸收到常数中」，
这里取阈值 `16`（`N𝔭 ≤ 15` 算小，`N𝔭 ≥ 16` 用 `1 + 1/√n ≤ 2 ≤ √√n`）。 -/
noncomputable def smallPrimeConst (K : Type*) [Field K] [NumberField K] : ℝ :=
  ∏ I ∈ (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) 15).toFinset,
    (1 + 1 / Real.sqrt (Ideal.absNorm I : ℝ))

/-- `C_K > 0`。 -/
theorem smallPrimeConst_pos : 0 < smallPrimeConst K := by
  unfold smallPrimeConst
  refine Finset.prod_pos fun I _ => ?_
  have h : 0 ≤ 1 / Real.sqrt (Ideal.absNorm I : ℝ) := by positivity
  linarith

/-- **次多项式界**（论文第 344–348 行）：`2^{ω} ` 的加强版
`∏_{𝔭∣𝔮}(1 + 1/√(N𝔭)) ≪_K N𝔮^{1/4}`。

证明：`N𝔭 ≥ 16` 时 `1 + 1/√n ≤ 2 ≤ √√n`；`N𝔭 ≤ 15` 的只有有限多个，
全部吸收进常数 `smallPrimeConst`。 -/
theorem prod_one_add_inv_sqrt_le (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    (∏ p ∈ primeDivs K q, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
      ≤ smallPrimeConst K * Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)) := by
  classical
  set Sbig : Finset (Ideal (𝓞 K)) :=
    (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) 15).toFinset with hSbig
  set tsmall : Finset (Ideal (𝓞 K)) :=
    (primeDivs K q).filter (fun p => Ideal.absNorm p ≤ 15) with htsmall
  set tlarge : Finset (Ideal (𝓞 K)) :=
    (primeDivs K q).filter (fun p => ¬ Ideal.absNorm p ≤ 15) with htlarge
  -- 分成小素理想与大素理想两部分
  have hsplit : (∏ p ∈ primeDivs K q, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
      = (∏ p ∈ tsmall, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
        * (∏ p ∈ tlarge, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ))) := by
    rw [htsmall, htlarge, Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit]
  -- 小素理想部分：`≤ C_K`
  have hsub : tsmall ⊆ Sbig := by
    intro p hp
    rw [htsmall, Finset.mem_filter] at hp
    rw [hSbig, Set.Finite.mem_toFinset]
    exact hp.2
  have hsmall_le : (∏ p ∈ tsmall, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
      ≤ smallPrimeConst K := by
    have h1 : (1 : ℝ) ≤ ∏ p ∈ Sbig \ tsmall,
        (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)) :=
      Finset.one_le_prod fun p _ => by
        have h : 0 ≤ 1 / Real.sqrt (Ideal.absNorm p : ℝ) := by positivity
        linarith
    have h2 : (0 : ℝ) ≤ ∏ p ∈ tsmall,
        (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)) :=
      Finset.prod_nonneg fun p _ => by
        have h : 0 ≤ 1 / Real.sqrt (Ideal.absNorm p : ℝ) := by positivity
        linarith
    calc (∏ p ∈ tsmall, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
        = 1 * ∏ p ∈ tsmall, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)) :=
          (one_mul _).symm
      _ ≤ (∏ p ∈ Sbig \ tsmall, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
            * ∏ p ∈ tsmall, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ∏ p ∈ Sbig, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)) :=
          Finset.prod_sdiff hsub
      _ = smallPrimeConst K := by rw [hSbig]; rfl
  -- 大素理想部分：逐项 `1 + 1/√n ≤ √√n`
  have hf : ∀ p ∈ tlarge, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ))
      ≤ Real.sqrt (Real.sqrt (Ideal.absNorm p : ℝ)) := by
    intro p hp
    rw [htlarge, Finset.mem_filter] at hp
    have h16nat : 16 ≤ Ideal.absNorm p := by omega
    have h16 : (16 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast h16nat
    have hnpos : (0 : ℝ) < (Ideal.absNorm p : ℝ) := by linarith
    have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (Ideal.absNorm p : ℝ) := by
      have h := Real.sqrt_le_sqrt h16
      rwa [show Real.sqrt (16 : ℝ) = 4 from by norm_num] at h
    have hsqrtpos : (0 : ℝ) < Real.sqrt (Ideal.absNorm p : ℝ) :=
      Real.sqrt_pos_of_pos hnpos
    have h1 : 1 / Real.sqrt (Ideal.absNorm p : ℝ) ≤ 1 :=
      (div_le_one hsqrtpos).mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.sqrt (Real.sqrt (Ideal.absNorm p : ℝ)) := by
      have h := Real.sqrt_le_sqrt hsqrt4
      rwa [show Real.sqrt (4 : ℝ) = 2 from by norm_num] at h
    calc (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)) ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
      _ ≤ Real.sqrt (Real.sqrt (Ideal.absNorm p : ℝ)) := h2
  have hlarge_le : (∏ p ∈ tlarge, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
      ≤ Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)) := by
    have hprod_eq :
        Real.sqrt (Real.sqrt (∏ p ∈ tlarge, (Ideal.absNorm p : ℝ)))
          = ∏ p ∈ tlarge, Real.sqrt (Real.sqrt (Ideal.absNorm p : ℝ)) := by
      rw [Real.sqrt_prod tlarge (fun p _ => by positivity)]
      rw [Real.sqrt_prod tlarge (fun p _ => by positivity)]
    have hprod_le : ∏ p ∈ tlarge, (Ideal.absNorm p : ℝ)
        ≤ (Ideal.absNorm q : ℝ) := by
      have hf1 : ∀ p ∈ primeDivs K q, (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) :=
        fun p hp => one_le_primeDivs_absNorm K hp
      have hsub_t : tlarge ⊆ primeDivs K q := by
        rw [htlarge]; exact Finset.filter_subset _ _
      have h1 : ∏ p ∈ tlarge, (Ideal.absNorm p : ℝ)
          ≤ ∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ) :=
        prod_absNorm_le_prod_of_subset K hsub_t hf1
      have h2 : ∏ p ∈ primeDivs K q, (Ideal.absNorm p : ℝ) ≤ (Ideal.absNorm q : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast prod_primeDivs_absNorm_le_absNorm K q hq
      exact le_trans h1 h2
    calc (∏ p ∈ tlarge, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
        ≤ ∏ p ∈ tlarge, Real.sqrt (Real.sqrt (Ideal.absNorm p : ℝ)) :=
          Finset.prod_le_prod (fun p _ => by positivity) hf
      _ = Real.sqrt (Real.sqrt (∏ p ∈ tlarge, (Ideal.absNorm p : ℝ))) := hprod_eq.symm
      _ ≤ Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hprod_le)
  calc (∏ p ∈ tsmall, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
        * (∏ p ∈ tlarge, (1 + 1 / Real.sqrt (Ideal.absNorm p : ℝ)))
      ≤ smallPrimeConst K * Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)) :=
        mul_le_mul hsmall_le hlarge_le (by positivity) (le_of_lt (smallPrimeConst_pos K))

/-- 开方的算术：`√√Q / √T ≤ √√(8B)`，其中 `Q ≤ 8BT`、`T ≥ 1`。 -/
theorem sqrt_sqrt_div_sqrt_le {Q T B : ℝ} (hT1 : 1 ≤ T)
    (hB : 0 ≤ B) (hQT : Q ≤ 8 * B * T) :
    Real.sqrt (Real.sqrt Q) / Real.sqrt T ≤ Real.sqrt (Real.sqrt (8 * B)) := by
  have hT0 : 0 < T := by linarith
  have h8BT : 0 ≤ 8 * B * T := by positivity
  have h8B : 0 ≤ 8 * B := by positivity
  have h1 : Real.sqrt (Real.sqrt Q) ≤ Real.sqrt (Real.sqrt (8 * B * T)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hQT)
  have h2 : Real.sqrt (Real.sqrt (8 * B * T))
      = Real.sqrt (Real.sqrt (8 * B)) * Real.sqrt (Real.sqrt T) := by
    rw [show (8 * B * T : ℝ) = (8 * B) * T by ring, Real.sqrt_mul h8B,
      Real.sqrt_mul (Real.sqrt_nonneg _)]
  have h3 : Real.sqrt (Real.sqrt T) / Real.sqrt T ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos_of_pos hT0)]
    have hstep : Real.sqrt T ≤ T := by
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (le_of_lt hT0)
      have h1T : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT1
      calc Real.sqrt T = Real.sqrt T * 1 := (mul_one _).symm
        _ ≤ Real.sqrt T * Real.sqrt T :=
            mul_le_mul_of_nonneg_left h1T (Real.sqrt_nonneg _)
        _ = T := hsq
    exact Real.sqrt_le_sqrt hstep
  calc Real.sqrt (Real.sqrt Q) / Real.sqrt T
      ≤ Real.sqrt (Real.sqrt (8 * B * T)) / Real.sqrt T :=
        div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.sqrt (8 * B)) * (Real.sqrt (Real.sqrt T) / Real.sqrt T) := by
        rw [h2]; ring
    _ ≤ Real.sqrt (Real.sqrt (8 * B)) * 1 :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.sqrt (8 * B)) := by ring

/-! ## 七、两个逐项估计（取整误差与 `1/√m`） -/

/-- 截断取整的基本事实：`m = ⌊T/n⌋` 时 `m ≤ T/n < m+1`，且 `T ≤ 2nm`（`n ≤ T`）。 -/
theorem div_floor_basic {T n m : ℕ} (hn0 : 0 < n) (hnT : n ≤ T) (hm : m = T / n) :
    (m:ℝ) ≤ (T:ℝ) / (n:ℝ) ∧ (T:ℝ) / (n:ℝ) < (m:ℝ) + 1 ∧
      (T:ℝ) ≤ 2 * (n:ℝ) * (m:ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le hn0 hnT
  have hT0R : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT0
  have hn0R : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  have hm1 : 1 ≤ m := by rw [hm]; exact (Nat.one_le_div_iff hn0).mpr hnT
  have hm1R : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm1
  have hm0R : (0:ℝ) < (m:ℝ) := by linarith
  have hle : (m:ℝ) ≤ (T:ℝ) / (n:ℝ) := by
    rw [hm]; exact Nat.cast_div_le
  have hlt : T < n * (m + 1) := by
    have hdecomp : n * (T / n) + T % n = T := Nat.div_add_mod T n
    have hmod : T % n < n := Nat.mod_lt T hn0
    rw [← hm] at hdecomp
    rw [← hdecomp, Nat.mul_add, Nat.mul_one]
    omega
  have hltR : (T:ℝ) < (n:ℝ) * ((m:ℝ) + 1) := by
    have h : (T:ℝ) < ((n * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at h
    linarith
  have hrlt : (T:ℝ) / (n:ℝ) < (m:ℝ) + 1 := by
    rw [div_lt_iff₀ hn0R]
    nlinarith [hltR]
  have hTm : (T:ℝ) ≤ 2 * (n:ℝ) * (m:ℝ) := by
    have hr2 : (T:ℝ) / (n:ℝ) < 2 * (m:ℝ) := by nlinarith [hrlt, hm1R]
    have h1 : (T:ℝ) < 2 * (m:ℝ) * (n:ℝ) := by
      have := (div_lt_iff₀ hn0R).mp hr2
      linarith
    nlinarith [h1]
  exact ⟨hle, hrlt, by nlinarith [hTm]⟩

/-- **取整的对数误差**：`(1/N𝔡)·|log⌊T/N𝔡⌋ − (log T − log N𝔡)| ≤ 2/T`。 -/
theorem abs_log_delta_mul_le {T n : ℕ} (hn0 : 0 < n) (hnT : n ≤ T) :
    (1 / (n:ℝ)) * |Real.log ((T / n : ℕ) : ℝ)
        - (Real.log (T:ℝ) - Real.log (n:ℝ))| ≤ 2 / (T:ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le hn0 hnT
  have hT0R : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT0
  have hn0R : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  set m : ℕ := T / n with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact (Nat.one_le_div_iff hn0).mpr hnT
  have hm0R : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm1
  obtain ⟨hmle, hmlt, hnm⟩ := div_floor_basic hn0 hnT hm
  -- 把 `⌊T/n⌋` 换成 `m`
  have hcast : ((T / n : ℕ) : ℝ) = (m:ℝ) := by rw [← hm]
  rw [hcast]
  -- 对数差的界
  have hδ : |Real.log (m:ℝ) - (Real.log (T:ℝ) - Real.log (n:ℝ))| ≤ 1 / (m:ℝ) := by
    have hsplit : Real.log (T:ℝ) - Real.log (n:ℝ) = Real.log ((T:ℝ) / (n:ℝ)) :=
      (Real.log_div (ne_of_gt hT0R) (ne_of_gt hn0R)).symm
    rw [hsplit]
    have hrpos : 0 < (T:ℝ) / (n:ℝ) := div_pos hT0R hn0R
    have hratio_pos : 0 < (m:ℝ) / ((T:ℝ) / (n:ℝ)) := div_pos hm0R hrpos
    have hratio_le : (m:ℝ) / ((T:ℝ) / (n:ℝ)) ≤ 1 :=
      (div_le_one hrpos).mpr hmle
    have hlog_nonpos : Real.log ((m:ℝ) / ((T:ℝ) / (n:ℝ))) ≤ 0 :=
      Real.log_nonpos (le_of_lt hratio_pos) hratio_le
    have hlog_split : Real.log (m:ℝ) - Real.log ((T:ℝ) / (n:ℝ))
        = Real.log ((m:ℝ) / ((T:ℝ) / (n:ℝ))) :=
      (Real.log_div (ne_of_gt hm0R) (ne_of_gt hrpos)).symm
    rw [hlog_split]
    have habs : |Real.log ((m:ℝ) / ((T:ℝ) / (n:ℝ)))|
        = Real.log (((T:ℝ) / (n:ℝ)) / (m:ℝ)) := by
      rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv]
      congr 1
      field_simp
    rw [habs]
    have h1 : Real.log (((T:ℝ) / (n:ℝ)) / (m:ℝ)) ≤ ((T:ℝ) / (n:ℝ)) / (m:ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hrpos hm0R)
    have h2 : ((T:ℝ) / (n:ℝ)) / (m:ℝ) - 1 < 1 / (m:ℝ) := by
      have heq : ((T:ℝ) / (n:ℝ)) / (m:ℝ) - 1 = (((T:ℝ) / (n:ℝ)) - (m:ℝ)) / (m:ℝ) := by
        field_simp
      rw [heq, div_lt_iff₀ hm0R]
      have hmul : (1 / (m:ℝ)) * (m:ℝ) = 1 := by field_simp
      rw [hmul]
      linarith [hmlt]
    linarith
  -- 乘以 1/n，并用 `T ≤ 2nm`
  have hnm' : (T:ℝ) ≤ 2 * (n:ℝ) * (m:ℝ) := hnm
  have hfinal : 1 / ((n:ℝ) * (m:ℝ)) ≤ 2 / (T:ℝ) := by
    rw [le_div_iff₀ hT0R]
    have heq : 1 / ((n:ℝ) * (m:ℝ)) * (T:ℝ) = (T:ℝ) / ((n:ℝ) * (m:ℝ)) := by ring
    rw [heq, div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ) * (m:ℝ))]
    nlinarith [hnm']
  calc (1 / (n:ℝ)) * |Real.log (m:ℝ) - (Real.log (T:ℝ) - Real.log (n:ℝ))|
      ≤ (1 / (n:ℝ)) * (1 / (m:ℝ)) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = 1 / ((n:ℝ) * (m:ℝ)) := by field_simp
    _ ≤ 2 / (T:ℝ) := hfinal

/-- **`1/√m` 的逐项估计**：`(1/N𝔡)·(1/√⌊T/N𝔡⌋) ≤ √2/(√N𝔡·√T)`。 -/
theorem one_div_mul_inv_sqrt_le {T n : ℕ} (hn0 : 0 < n) (hnT : n ≤ T) :
    (1 / (n:ℝ)) * (1 / Real.sqrt ((T / n : ℕ) : ℝ))
      ≤ Real.sqrt 2 / (Real.sqrt (n:ℝ) * Real.sqrt (T:ℝ)) := by
  have hT0 : 0 < T := lt_of_lt_of_le hn0 hnT
  have hT0R : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT0
  have hn0R : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  set m : ℕ := T / n with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact (Nat.one_le_div_iff hn0).mpr hnT
  have hm0R : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm1
  obtain ⟨hmle, hmlt, hnm⟩ := div_floor_basic hn0 hnT hm
  have hcast : ((T / n : ℕ) : ℝ) = (m:ℝ) := by rw [← hm]
  rw [hcast]
  rw [show (1 / (n:ℝ)) * (1 / Real.sqrt (m:ℝ)) = 1 / ((n:ℝ) * Real.sqrt (m:ℝ)) by
    field_simp]
  have hsqm : (Real.sqrt (m:ℝ)) ^ 2 = (m:ℝ) := Real.sq_sqrt (le_of_lt hm0R)
  have hsqn : (Real.sqrt (n:ℝ)) ^ 2 = (n:ℝ) := Real.sq_sqrt (le_of_lt hn0R)
  have hsqT : (Real.sqrt (T:ℝ)) ^ 2 = (T:ℝ) := Real.sq_sqrt (le_of_lt hT0R)
  have hsq2 : (Real.sqrt 2) ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hA : (0:ℝ) ≤ 1 / ((n:ℝ) * Real.sqrt (m:ℝ)) := by positivity
  have hB : (0:ℝ) ≤ Real.sqrt 2 / (Real.sqrt (n:ℝ) * Real.sqrt (T:ℝ)) := by positivity
  have hsquares : (1 / ((n:ℝ) * Real.sqrt (m:ℝ))) ^ 2
      ≤ (Real.sqrt 2 / (Real.sqrt (n:ℝ) * Real.sqrt (T:ℝ))) ^ 2 := by
    simp only [div_pow, mul_pow, hsqm, hsqn, hsqT, hsq2, one_pow]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ) * (T:ℝ))]
    have heq : 1 / ((n:ℝ) ^ 2 * (m:ℝ)) * ((n:ℝ) * (T:ℝ))
        = (T:ℝ) / ((n:ℝ) * (m:ℝ)) := by field_simp
    rw [heq, div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ) * (m:ℝ))]
    nlinarith [hnm]
  have h := (sq_le_sq).mp hsquares
  rwa [abs_of_nonneg hA, abs_of_nonneg hB] at h

/-! ## 八、三项误差的总和界 -/

/-- **引理 2.3 的误差总和**（论文第 325–333 行）：
`Σ_{t∈A} (1/N𝔡_t)·C/√⌊T/N𝔡_t⌋ ≤ C·√2·C_K·(8B)^{1/4}`。 -/
theorem sqrtErrSum_le (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) {T : ℕ} {B C : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hT1 : 1 ≤ T)
    (hQT : (Ideal.absNorm q : ℝ) ≤ 8 * B * (T : ℝ)) :
    (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) * (C / Real.sqrt ((T / radNorm K t : ℕ) : ℝ)))
      ≤ C * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B)) := by
  classical
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hC0 : 0 ≤ C := hC
  have hsmall : 0 ≤ smallPrimeConst K := le_of_lt (smallPrimeConst_pos K)
  -- 逐项：`(1/N𝔡)·(1/√m) ≤ √2/(√N𝔡·√T)`
  have hstep1 : (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) * (C / Real.sqrt ((T / radNorm K t : ℕ) : ℝ)))
      ≤ C * (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
          Real.sqrt 2 / (Real.sqrt (radNorm K t : ℝ) * Real.sqrt (T : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hNdT : radNorm K t ≤ T := (Finset.mem_filter.mp ht).2
    have htpow : t ∈ (primeDivs K q).powerset := (Finset.mem_filter.mp ht).1
    have hNd0 : 0 < radNorm K t :=
      radNorm_pos K fun p hp => primeDivs_ne_zero K (Finset.mem_powerset.mp htpow hp)
    have h1 := one_div_mul_inv_sqrt_le (T := T) (n := radNorm K t) hNd0 hNdT
    calc (1 / (radNorm K t : ℝ)) * (C / Real.sqrt ((T / radNorm K t : ℕ) : ℝ))
        = C * ((1 / (radNorm K t : ℝ)) * (1 / Real.sqrt ((T / radNorm K t : ℕ) : ℝ))) := by
          ring
      _ ≤ C * (Real.sqrt 2 / (Real.sqrt (radNorm K t : ℝ) * Real.sqrt (T : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hC0
  -- 提取 `√2/√T`，并放大到整个幂集
  have hstep2 : C * (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
        Real.sqrt 2 / (Real.sqrt (radNorm K t : ℝ) * Real.sqrt (T : ℝ)))
      ≤ C * ((Real.sqrt 2 / Real.sqrt (T : ℝ))
          * (∑ t ∈ (primeDivs K q).powerset, 1 / Real.sqrt (radNorm K t : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    have hfac : (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
          Real.sqrt 2 / (Real.sqrt (radNorm K t : ℝ) * Real.sqrt (T : ℝ)))
        = (Real.sqrt 2 / Real.sqrt (T : ℝ))
          * (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
              1 / Real.sqrt (radNorm K t : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp
    rw [hfac]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t _ _ => by positivity)
  -- 全幂集的和 `≤ C_K·√√Q`
  have hstep3 : (∑ t ∈ (primeDivs K q).powerset, 1 / Real.sqrt (radNorm K t : ℝ))
      ≤ smallPrimeConst K * Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)) := by
    rw [sum_one_div_sqrt_radNorm K q]
    exact prod_one_add_inv_sqrt_le K q hq
  have hfinal : Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)) / Real.sqrt (T : ℝ)
      ≤ Real.sqrt (Real.sqrt (8 * B)) :=
    sqrt_sqrt_div_sqrt_le (by exact_mod_cast hT1) (by linarith) hQT
  calc (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) * (C / Real.sqrt ((T / radNorm K t : ℕ) : ℝ)))
      ≤ C * (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
          Real.sqrt 2 / (Real.sqrt (radNorm K t : ℝ) * Real.sqrt (T : ℝ))) := hstep1
    _ ≤ C * ((Real.sqrt 2 / Real.sqrt (T : ℝ))
          * (∑ t ∈ (primeDivs K q).powerset, 1 / Real.sqrt (radNorm K t : ℝ))) := hstep2
    _ ≤ C * ((Real.sqrt 2 / Real.sqrt (T : ℝ))
          * (smallPrimeConst K * Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = C * Real.sqrt 2 * smallPrimeConst K
          * (Real.sqrt (Real.sqrt (Ideal.absNorm q : ℝ)) / Real.sqrt (T : ℝ)) := by
        ring
    _ ≤ C * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B)) := by
        have hnn : 0 ≤ C * Real.sqrt 2 * smallPrimeConst K :=
          mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg 2)) hsmall
        exact mul_le_mul_of_nonneg_left hfinal hnn

/-- **取整误差的总和**（论文第 334–343 行的第一类补项）：
`Σ_{t∈A} (1/N𝔡_t)·λ·|取整误差| ≤ 16λB`。 -/
theorem deltaErrSum_le (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) {T : ℕ} {B lam : ℝ}
    (hlam : 0 ≤ lam) (hT1 : 1 ≤ T)
    (hQT : (Ideal.absNorm q : ℝ) ≤ 8 * B * (T : ℝ)) :
    (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log ((T / radNorm K t : ℕ) : ℝ)
            - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|))
      ≤ 16 * lam * B := by
  classical
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  -- 逐项：`(1/N𝔡)·λ·|δ| ≤ λ·(2/T)`
  have hterm : ∀ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
      (1 / (radNorm K t : ℝ)) *
        (lam * |Real.log ((T / radNorm K t : ℕ) : ℝ)
          - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|) ≤ lam * (2 / (T : ℝ)) := by
    intro t ht
    have hNdT : radNorm K t ≤ T := (Finset.mem_filter.mp ht).2
    have htpow : t ∈ (primeDivs K q).powerset := (Finset.mem_filter.mp ht).1
    have hNd0 : 0 < radNorm K t :=
      radNorm_pos K fun p hp => primeDivs_ne_zero K (Finset.mem_powerset.mp htpow hp)
    have h1 := abs_log_delta_mul_le (T := T) (n := radNorm K t) hNd0 hNdT
    calc (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log ((T / radNorm K t : ℕ) : ℝ)
            - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|)
        = lam * ((1 / (radNorm K t : ℝ)) *
            |Real.log ((T / radNorm K t : ℕ) : ℝ)
              - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|) := by ring
      _ ≤ lam * (2 / (T : ℝ)) := mul_le_mul_of_nonneg_left h1 hlam
  have hsum : (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log ((T / radNorm K t : ℕ) : ℝ)
            - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|))
      ≤ ∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
          lam * (2 / (T : ℝ)) := Finset.sum_le_sum hterm
  -- 项数 `≤ 2^{ω} ≤ N𝔮`
  have hcard : (((primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T)).card : ℝ)
      ≤ (2 : ℝ) ^ (primeDivs K q).card := by
    have h1 : ((primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T)).card
        ≤ (primeDivs K q).powerset.card := Finset.card_filter_le _ _
    rw [Finset.card_powerset] at h1
    exact_mod_cast h1
  have hcardQ : (((primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T)).card : ℝ)
      ≤ (Ideal.absNorm q : ℝ) := le_trans hcard (two_pow_card_le_absNorm K q hq)
  have hQTdiv : (Ideal.absNorm q : ℝ) / (T : ℝ) ≤ 8 * B := by
    rw [div_le_iff₀ hT0]
    nlinarith [hQT]
  calc (∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log ((T / radNorm K t : ℕ) : ℝ)
            - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|))
      ≤ ∑ t ∈ (primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T),
          lam * (2 / (T : ℝ)) := hsum
    _ = (((primeDivs K q).powerset.filter (fun t => radNorm K t ≤ T)).card : ℝ)
          * (lam * (2 / (T : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ideal.absNorm q : ℝ) * (lam * (2 / (T : ℝ))) :=
        mul_le_mul_of_nonneg_right hcardQ (by positivity)
    _ = lam * 2 * ((Ideal.absNorm q : ℝ) / (T : ℝ)) := by ring
    _ ≤ lam * 2 * (8 * B) :=
        mul_le_mul_of_nonneg_left hQTdiv (by positivity)
    _ = 16 * lam * B := by ring

/-- **补回项的误差**（论文第 334–348 行的第二类）：
`Σ_{t∉A} (1/N𝔡_t)·(λ|log T − log N𝔡_t| + κ) ≤ 8B·(λ log(8B) + κ)`。 -/
theorem compErrSum_le (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) {T : ℕ} {B lam kap : ℝ}
    (hB : 1 ≤ B) (hlam : 0 ≤ lam) (hkap : 0 ≤ kap) (hT1 : 1 ≤ T)
    (hQT : (Ideal.absNorm q : ℝ) ≤ 8 * B * (T : ℝ)) :
    (∑ t ∈ (primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + kap))
      ≤ 8 * B * (lam * Real.log (8 * B) + kap) := by
  classical
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hlog8B : 0 ≤ Real.log (8 * B) := Real.log_nonneg (by nlinarith)
  -- 逐项：`(1/N𝔡)·(λ|logT−logN𝔡|+κ) ≤ (1/T)·(λlog(8B)+κ)`
  have hterm : ∀ t ∈ (primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T),
      (1 / (radNorm K t : ℝ)) *
        (lam * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + kap)
        ≤ (1 / (T : ℝ)) * (lam * Real.log (8 * B) + kap) := by
    intro t ht
    have htpow : t ∈ (primeDivs K q).powerset := (Finset.mem_filter.mp ht).1
    have hnot : ¬ radNorm K t ≤ T := (Finset.mem_filter.mp ht).2
    have hNdT : T < radNorm K t := lt_of_not_ge hnot
    have htsub : t ⊆ primeDivs K q := Finset.mem_powerset.mp htpow
    have hNdpos : 0 < (radNorm K t : ℝ) := by
      have := radNorm_pos K fun p hp => primeDivs_ne_zero K (htsub hp)
      exact_mod_cast this
    have hle1 : (1 : ℝ) / (radNorm K t : ℝ) ≤ 1 / (T : ℝ) :=
      one_div_le_one_div_of_le hT0 (by exact_mod_cast le_of_lt hNdT)
    have hNle : (radNorm K t : ℝ) ≤ (Ideal.absNorm q : ℝ) := radNorm_le_absNorm K hq htsub
    have hQTdiv : (Ideal.absNorm q : ℝ) / (T : ℝ) ≤ 8 * B := by
      rw [div_le_iff₀ hT0]
      nlinarith [hQT]
    have hNdiv : (radNorm K t : ℝ) / (T : ℝ) ≤ 8 * B :=
      le_trans (div_le_div_of_nonneg_right hNle (le_of_lt hT0)) hQTdiv
    -- `|logT − logN𝔡| = log(N𝔡/T) ≤ log(8B)`
    have hlog_abs : |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| ≤ Real.log (8 * B) := by
      have hmono : Real.log (T : ℝ) ≤ Real.log (radNorm K t : ℝ) :=
        Real.log_le_log hT0 (by exact_mod_cast le_of_lt hNdT)
      rw [abs_of_nonpos (by linarith)]
      have heq : -(Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))
          = Real.log (radNorm K t : ℝ) - Real.log (T : ℝ) := by ring
      rw [heq, ← Real.log_div (ne_of_gt hNdpos) (ne_of_gt hT0)]
      exact Real.log_le_log (by positivity) hNdiv
    have h2 : lam * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + kap
        ≤ lam * Real.log (8 * B) + kap := by nlinarith [hlog_abs]
    calc (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + kap)
        ≤ (1 / (radNorm K t : ℝ)) * (lam * Real.log (8 * B) + kap) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (1 / (T : ℝ)) * (lam * Real.log (8 * B) + kap) :=
          mul_le_mul_of_nonneg_right hle1 (by nlinarith)
  have hsum : (∑ t ∈ (primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + kap))
      ≤ ∑ t ∈ (primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T),
          (1 / (T : ℝ)) * (lam * Real.log (8 * B) + kap) := Finset.sum_le_sum hterm
  have hcard : (((primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T)).card : ℝ)
      ≤ (2 : ℝ) ^ (primeDivs K q).card := by
    have h1 : ((primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T)).card
        ≤ (primeDivs K q).powerset.card := Finset.card_filter_le _ _
    rw [Finset.card_powerset] at h1
    exact_mod_cast h1
  have hcardQ : (((primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T)).card : ℝ)
      ≤ (Ideal.absNorm q : ℝ) := le_trans hcard (two_pow_card_le_absNorm K q hq)
  have hQTdiv : (Ideal.absNorm q : ℝ) / (T : ℝ) ≤ 8 * B := by
    rw [div_le_iff₀ hT0]
    nlinarith [hQT]
  calc (∑ t ∈ (primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T),
        (1 / (radNorm K t : ℝ)) *
          (lam * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + kap))
      ≤ ∑ t ∈ (primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T),
          (1 / (T : ℝ)) * (lam * Real.log (8 * B) + kap) := hsum
    _ = (((primeDivs K q).powerset.filter (fun t => ¬ radNorm K t ≤ T)).card : ℝ)
          * ((1 / (T : ℝ)) * (lam * Real.log (8 * B) + kap)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ideal.absNorm q : ℝ) * ((1 / (T : ℝ)) * (lam * Real.log (8 * B) + kap)) :=
        mul_le_mul_of_nonneg_right hcardQ (by positivity)
    _ = (lam * Real.log (8 * B) + kap) * ((Ideal.absNorm q : ℝ) / (T : ℝ)) := by ring
    _ ≤ (lam * Real.log (8 * B) + kap) * (8 * B) :=
        mul_le_mul_of_nonneg_left hQTdiv (by positivity)
    _ = 8 * B * (lam * Real.log (8 * B) + kap) := by ring


/-! ## 九、引理 2.4 -/

/-- **引理 2.4（带 Minkowski 常数 `B` 的版本）**，论文第 302–309 行。

对任意 `B ≥ 1` 与 `T ∈ [N𝔮/(8B), N𝔮]`，

```
|H_𝔮(T) − η_𝔮| ≤ C(K, B)，
```

其中 `η_𝔮 = (λ_K φ_K(𝔮)/N𝔮)(log N𝔮 + Σ_𝔮)`。 -/
theorem lemma_2_4_of_B [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ideal (𝓞 K), q ≠ ⊥ → ∀ T : ℕ,
      (Ideal.absNorm q : ℝ) / (8 * B) ≤ (T : ℝ) → (T : ℝ) ≤ (Ideal.absNorm q : ℝ) →
      |HqCoprime K q T - eta K q| ≤ C := by
  obtain ⟨C23, κ, hC23, h23⟩ := lemma_2_3 (K := K) hfin
  refine ⟨C23 * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B))
      + (16 * lambdaK K * B + 8 * B * (lambdaK K * Real.log (8 * B) + |κ|))
      + (lambdaK K * Real.log (8 * B) + |κ|), ?_, ?_⟩
  · -- 常数确实为正
    have hlam0 : 0 < lambdaK K := lambdaK_pos K
    have hB0 : 0 < B := by linarith
    have h8B : (0:ℝ) < 8 * B := by linarith
    have hsmall : 0 < smallPrimeConst K := smallPrimeConst_pos K
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
    have hsq8B : 0 < Real.sqrt (8 * B) := Real.sqrt_pos_of_pos h8B
    have hsqsq : 0 < Real.sqrt (Real.sqrt (8 * B)) := Real.sqrt_pos_of_pos hsq8B
    have hfirst : 0 < C23 * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B)) :=
      mul_pos (mul_pos (mul_pos hC23 hsq2) hsmall) hsqsq
    have hlog : 0 ≤ Real.log (8 * B) := Real.log_nonneg (by linarith)
    have hrest1 : 0 ≤ 16 * lambdaK K * B + 8 * B * (lambdaK K * Real.log (8 * B) + |κ|) := by
      have h1 : 0 ≤ 16 * lambdaK K * B :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hlam0)) (le_of_lt hB0)
      have h2 : 0 ≤ 8 * B * (lambdaK K * Real.log (8 * B) + |κ|) :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hB0))
          (add_nonneg (mul_nonneg (le_of_lt hlam0) hlog) (abs_nonneg κ))
      linarith
    have hrest2 : 0 ≤ lambdaK K * Real.log (8 * B) + |κ| :=
      add_nonneg (mul_nonneg (le_of_lt hlam0) hlog) (abs_nonneg κ)
    linarith
  · intro q hq T hX1 hX2
    classical
    -- 记号
    set Q : ℝ := (Ideal.absNorm q : ℝ) with hQdef
    set Fq : ℝ := eulerProductF K q with hFqdef
    set s : Finset (Ideal (𝓞 K)) := primeDivs K q with hs
    set A : Finset (Finset (Ideal (𝓞 K))) := s.powerset.filter (fun t => radNorm K t ≤ T) with hA
    set Ac : Finset (Finset (Ideal (𝓞 K))) := s.powerset.filter (fun t => ¬ radNorm K t ≤ T) with hAc
    set Hqf : Finset (Ideal (𝓞 K)) → ℝ :=
      fun t => mobiusSign t * ((1 / (radNorm K t : ℝ)) * Hq K (T / radNorm K t)) with hHqf
    set gf : Finset (Ideal (𝓞 K)) → ℝ :=
      fun t => mobiusSign t * ((1 / (radNorm K t : ℝ)) *
        (lambdaK K * Real.log ((T / radNorm K t : ℕ) : ℝ) + κ)) with hgf
    set hf : Finset (Ideal (𝓞 K)) → ℝ :=
      fun t => mobiusSign t * ((1 / (radNorm K t : ℝ)) *
        (lambdaK K * (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)) + κ)) with hhf
    set M : ℝ := ∑ t ∈ A, gf t with hM
    set G : ℝ := ∑ t ∈ s.powerset, hf t with hG
    -- 基本事实
    have hlam0 : 0 < lambdaK K := lambdaK_pos K
    have hB0 : 0 < B := by linarith
    have hQ0 : 0 ≤ Q := by rw [hQdef]; exact_mod_cast Nat.zero_le _
    have hQpos : 0 < Q := by
      rw [hQdef]; exact_mod_cast Nat.pos_of_ne_zero (absNorm_ne_zero K hq)
    have hT0 : 0 < (T : ℝ) := by
      have hpos : 0 < Q / (8 * B) := div_pos hQpos (by linarith)
      linarith
    have hT1 : 1 ≤ T := by
      have : (0:ℝ) < (T : ℝ) := hT0
      exact_mod_cast this
    have hQT : Q ≤ 8 * B * (T : ℝ) := by
      have h8 : 0 < 8 * B := by linarith
      have h := (div_le_iff₀ h8).mp hX1
      nlinarith [h]
    have hlog8B : 0 ≤ Real.log (8 * B) := Real.log_nonneg (by linarith)
    have hFq0 : 0 ≤ Fq := by rw [hFqdef]; exact eulerProductF_nonneg K q hq
    have hFq1 : Fq ≤ 1 := by rw [hFqdef]; exact eulerProductF_le_one K q hq
    -- `HqCoprime` 的精确 Möbius 展开
    have hHq : HqCoprime K q T = ∑ t ∈ A, Hqf t := by
      rw [hA, hs, hHqf, HqCoprime_eq_mobius_truncated K q T]
    -- 第一部分：引理 2.3 的误差项
    have hPart1 : |HqCoprime K q T - M|
        ≤ C23 * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B)) := by
      have hdiff : HqCoprime K q T - M = ∑ t ∈ A, (Hqf t - gf t) := by
        rw [hHq, hM, ← Finset.sum_sub_distrib]
      rw [hdiff]
      have hterm : ∀ t ∈ A,
          |Hqf t - gf t| ≤ (1 / (radNorm K t : ℝ)) *
              (C23 / Real.sqrt ((T / radNorm K t : ℕ) : ℝ)) := by
        intro t ht
        have htpow : t ∈ s.powerset := (Finset.mem_filter.mp ht).1
        have hNdT : radNorm K t ≤ T := (Finset.mem_filter.mp ht).2
        have hNd0 : 0 < radNorm K t :=
          radNorm_pos K fun p hp => primeDivs_ne_zero K (Finset.mem_powerset.mp htpow hp)
        have hm1 : 1 ≤ T / radNorm K t := (Nat.one_le_div_iff hNd0).mpr hNdT
        have hfit := h23 _ hm1
        have hfac : Hqf t - gf t = mobiusSign t * ((1 / (radNorm K t : ℝ)) *
            (Hq K (T / radNorm K t)
              - (lambdaK K * Real.log ((T / radNorm K t : ℕ) : ℝ) + κ))) := by
          simp only [hHqf, hgf]; ring
        rw [hfac, abs_mul, abs_mobiusSign, one_mul, abs_mul,
          abs_of_pos (show (0:ℝ) < 1 / (radNorm K t : ℝ) by positivity)]
        exact mul_le_mul_of_nonneg_left hfit (by positivity)
      calc |∑ t ∈ A, (Hqf t - gf t)| ≤ ∑ t ∈ A, |Hqf t - gf t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ A, (1 / (radNorm K t : ℝ)) *
              (C23 / Real.sqrt ((T / radNorm K t : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ ≤ C23 * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B)) := by
            rw [hA, hs]
            exact sqrtErrSum_le K q hq (B := B) (C := C23) hB (le_of_lt hC23) hT1 hQT
    -- 第二部分：`M` 与补全主项 `G` 之差
    have hPart2 : |M - G|
        ≤ 16 * lambdaK K * B + 8 * B * (lambdaK K * Real.log (8 * B) + |κ|) := by
      have hGdecomp : G = (∑ t ∈ A, hf t) + (∑ t ∈ Ac, hf t) := by
        rw [hG, ← Finset.sum_filter_add_sum_filter_not
          (s := s.powerset) (p := fun t => radNorm K t ≤ T), hA, hAc]
      have hsplit : M - G = (∑ t ∈ A, (gf t - hf t)) - (∑ t ∈ Ac, hf t) := by
        rw [hM, hGdecomp, Finset.sum_sub_distrib]
        ring
      rw [hsplit]
      have h1 : |∑ t ∈ A, (gf t - hf t)| ≤ 16 * lambdaK K * B := by
        have hterm : ∀ t ∈ A, |gf t - hf t| ≤
            (1 / (radNorm K t : ℝ)) * (lambdaK K *
              |Real.log ((T / radNorm K t : ℕ) : ℝ)
                - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|) := by
          intro t ht
          have htpow : t ∈ s.powerset := (Finset.mem_filter.mp ht).1
          have hNdT : radNorm K t ≤ T := (Finset.mem_filter.mp ht).2
          have hNd0 : 0 < radNorm K t :=
            radNorm_pos K fun p hp => primeDivs_ne_zero K (Finset.mem_powerset.mp htpow hp)
          have hfac : gf t - hf t = mobiusSign t * ((1 / (radNorm K t : ℝ)) *
              (lambdaK K * (Real.log ((T / radNorm K t : ℕ) : ℝ)
                - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))))) := by
            simp only [hgf, hhf]; ring
          calc |gf t - hf t|
              = (1 / (radNorm K t : ℝ)) *
                  |lambdaK K * (Real.log ((T / radNorm K t : ℕ) : ℝ)
                    - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)))| := by
                rw [hfac, abs_mul, abs_mobiusSign, one_mul, abs_mul,
                  abs_of_pos (show (0:ℝ) < 1 / (radNorm K t : ℝ) by positivity)]
            _ ≤ (1 / (radNorm K t : ℝ)) * (lambdaK K *
                  |Real.log ((T / radNorm K t : ℕ) : ℝ)
                    - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|) := by
                rw [abs_mul, abs_of_pos hlam0]
        calc |∑ t ∈ A, (gf t - hf t)| ≤ ∑ t ∈ A, |gf t - hf t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ A, (1 / (radNorm K t : ℝ)) * (lambdaK K *
                |Real.log ((T / radNorm K t : ℕ) : ℝ)
                  - (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))|) :=
              Finset.sum_le_sum hterm
          _ ≤ 16 * lambdaK K * B := by
              rw [hA, hs]
              exact deltaErrSum_le K q hq (B := B) (lam := lambdaK K)
                (le_of_lt hlam0) hT1 hQT
      have h2 : |∑ t ∈ Ac, hf t| ≤ 8 * B * (lambdaK K * Real.log (8 * B) + |κ|) := by
        have hterm : ∀ t ∈ Ac, |hf t| ≤
            (1 / (radNorm K t : ℝ)) *
              (lambdaK K * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + |κ|) := by
          intro t ht
          have hfac : hf t = mobiusSign t * ((1 / (radNorm K t : ℝ)) *
              (lambdaK K * (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)) + κ)) := by
            simp only [hhf]
          have hNdpos : (0:ℝ) < (radNorm K t : ℝ) := by
            have htpow : t ∈ s.powerset := (Finset.mem_filter.mp ht).1
            have hNd0 : 0 < radNorm K t :=
              radNorm_pos K fun p hp => primeDivs_ne_zero K (Finset.mem_powerset.mp htpow hp)
            exact_mod_cast hNd0
          rw [hfac, abs_mul, abs_mobiusSign, one_mul, abs_mul,
            abs_of_pos (show (0:ℝ) < 1 / (radNorm K t : ℝ) by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |lambdaK K * (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)) + κ|
              ≤ |lambdaK K * (Real.log (T : ℝ) - Real.log (radNorm K t : ℝ))| + |κ| :=
                abs_add_le _ _
            _ = lambdaK K * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + |κ| := by
                rw [abs_mul, abs_of_pos hlam0]
        calc |∑ t ∈ Ac, hf t| ≤ ∑ t ∈ Ac, |hf t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Ac, (1 / (radNorm K t : ℝ)) *
                (lambdaK K * |Real.log (T : ℝ) - Real.log (radNorm K t : ℝ)| + |κ|) :=
              Finset.sum_le_sum hterm
          _ ≤ 8 * B * (lambdaK K * Real.log (8 * B) + |κ|) := by
              rw [hAc, hs]
              exact compErrSum_le K q hq (B := B) (lam := lambdaK K) (kap := |κ|) hB
                (le_of_lt hlam0) (abs_nonneg κ) hT1 hQT
      calc |(∑ t ∈ A, (gf t - hf t)) - (∑ t ∈ Ac, hf t)|
          ≤ |∑ t ∈ A, (gf t - hf t)| + |∑ t ∈ Ac, hf t| := abs_sub _ _
        _ ≤ 16 * lambdaK K * B + 8 * B * (lambdaK K * Real.log (8 * B) + |κ|) := by
            linarith
    -- 第三部分：`G` 与 `eta` 的差
    have hPart3 : |G - eta K q| ≤ lambdaK K * Real.log (8 * B) + |κ| := by
      have hG_eq : G = Fq * (lambdaK K * Real.log (T : ℝ) + lambdaK K * sigmaQ K q + κ) := by
        have hS1 : (∑ t ∈ s.powerset, mobiusSign t * (1 / (radNorm K t : ℝ))) = Fq := by
          rw [hFqdef, hs]
          exact sum_mobius_div_radNorm K q
        have hS2 : (∑ t ∈ s.powerset,
            mobiusSign t * (Real.log (radNorm K t : ℝ) * (1 / (radNorm K t : ℝ))))
            = -(Fq * sigmaQ K q) := by
          rw [hFqdef, hs]
          exact mobius_log_radNorm_eq K q
        have hexp : G = (∑ t ∈ s.powerset,
              lambdaK K * Real.log (T : ℝ) * (mobiusSign t * (1 / (radNorm K t : ℝ))))
            - (∑ t ∈ s.powerset,
              lambdaK K * (mobiusSign t * (Real.log (radNorm K t : ℝ) * (1 / (radNorm K t : ℝ)))))
            + (∑ t ∈ s.powerset, κ * (mobiusSign t * (1 / (radNorm K t : ℝ)))) := by
          rw [hG, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [hhf]; ring
        rw [hexp, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS2]
        ring
      have heta : eta K q = lambdaK K * Fq * (Real.log Q + sigmaQ K q) := by
        rw [eta_eq_eulerProductF K q hq, hFqdef, hQdef]
      have hGeta : G - eta K q
          = Fq * (lambdaK K * (Real.log (T : ℝ) - Real.log Q) + κ) := by
        rw [hG_eq, heta]; ring
      rw [hGeta, abs_mul, abs_of_nonneg hFq0]
      have hlog : |Real.log (T : ℝ) - Real.log Q| ≤ Real.log (8 * B) := by
        have hle : Real.log (T : ℝ) ≤ Real.log Q := Real.log_le_log hT0 hX2
        rw [abs_of_nonpos (by linarith)]
        have heq : -(Real.log (T : ℝ) - Real.log Q) = Real.log Q - Real.log (T : ℝ) := by ring
        rw [heq, ← Real.log_div (ne_of_gt hQpos) (ne_of_gt hT0)]
        have hQTdiv : Q / (T : ℝ) ≤ 8 * B := by
          rw [div_le_iff₀ hT0]
          nlinarith [hQT]
        exact Real.log_le_log (by positivity) hQTdiv
      have hinner : |lambdaK K * (Real.log (T : ℝ) - Real.log Q) + κ|
          ≤ lambdaK K * Real.log (8 * B) + |κ| := by
        calc |lambdaK K * (Real.log (T : ℝ) - Real.log Q) + κ|
            ≤ |lambdaK K * (Real.log (T : ℝ) - Real.log Q)| + |κ| := abs_add_le _ _
          _ = lambdaK K * |Real.log (T : ℝ) - Real.log Q| + |κ| := by
              rw [abs_mul, abs_of_pos hlam0]
          _ ≤ lambdaK K * Real.log (8 * B) + |κ| := by
              have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hlam0)
              linarith
      calc Fq * |lambdaK K * (Real.log (T : ℝ) - Real.log Q) + κ|
          ≤ Fq * (lambdaK K * Real.log (8 * B) + |κ|) :=
            mul_le_mul_of_nonneg_left hinner hFq0
        _ ≤ 1 * (lambdaK K * Real.log (8 * B) + |κ|) := by
            apply mul_le_mul_of_nonneg_right hFq1
            exact add_nonneg (mul_nonneg (le_of_lt hlam0) hlog8B) (abs_nonneg κ)
        _ = lambdaK K * Real.log (8 * B) + |κ| := by ring
    -- 合并三项
    have htot : |HqCoprime K q T - eta K q|
        ≤ C23 * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B))
          + (16 * lambdaK K * B + 8 * B * (lambdaK K * Real.log (8 * B) + |κ|))
          + (lambdaK K * Real.log (8 * B) + |κ|) := by
      have hdecomp : HqCoprime K q T - eta K q
          = (HqCoprime K q T - M) + (M - G) + (G - eta K q) := by ring
      rw [hdecomp]
      calc |(HqCoprime K q T - M) + (M - G) + (G - eta K q)|
          ≤ |(HqCoprime K q T - M) + (M - G)| + |G - eta K q| := abs_add_le _ _
        _ ≤ (|HqCoprime K q T - M| + |M - G|) + |G - eta K q| := by
            have h := abs_add_le (HqCoprime K q T - M) (M - G)
            linarith
        _ ≤ C23 * Real.sqrt 2 * smallPrimeConst K * Real.sqrt (Real.sqrt (8 * B))
          + (16 * lambdaK K * B + 8 * B * (lambdaK K * Real.log (8 * B) + |κ|))
          + (lambdaK K * Real.log (8 * B) + |κ|) := by
            linarith [hPart1, hPart2, hPart3]
    exact htot

/-- **引理 2.4**：论文第 302–309 行的 `O_K(1)` 误差界。

取 `B = 1`（论文中 `B_K ≥ 1` 的特例），存在只依赖 `K` 的常数 `C`，
使得对每个非零整理想 `𝔮` 与每个 `T ∈ [N𝔮/8, N𝔮]`，

```
|H_𝔮(T) − (λ_K φ_K(𝔮)/N𝔮)(log N𝔮 + Σ_𝔮)| ≤ C。
``` -/
theorem lemma_2_4 [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ q : Ideal (𝓞 K), q ≠ ⊥ → ∀ T : ℕ,
      (Ideal.absNorm q : ℝ) / (8 * B) ≤ (T : ℝ) → (T : ℝ) ≤ (Ideal.absNorm q : ℝ) →
      |HqCoprime K q T - eta K q| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := lemma_2_4_of_B (K := K) hfin 1 (le_refl 1)
  exact ⟨C, 1, hC, le_refl 1, hbd⟩

end RayClassHeckeMoment

/-! ## 十、审计：确认没有 `sorry` / `admit` / 自定义公理 -/

#print axioms RayClassHeckeMoment.lemma_2_4
#print axioms RayClassHeckeMoment.lemma_2_4_of_B
#print axioms RayClassHeckeMoment.HqCoprime_eq_mobius_truncated
#print axioms RayClassHeckeMoment.radProd_dvd_iff
#print axioms RayClassHeckeMoment.sum_dvd_eq_mul_Hq
#print axioms RayClassHeckeMoment.sum_mobius_div_radNorm
#print axioms RayClassHeckeMoment.mobius_log_radNorm_eq
#print axioms RayClassHeckeMoment.prod_one_add_inv_sqrt_le
#print axioms RayClassHeckeMoment.sqrtErrSum_le
#print axioms RayClassHeckeMoment.deltaErrSum_le
#print axioms RayClassHeckeMoment.compErrSum_le

/-! ## 十一、对外陈述摘要 -/

#check @RayClassHeckeMoment.lemma_2_4
#check @RayClassHeckeMoment.lemma_2_4_of_B
#check @RayClassHeckeMoment.HqCoprime_eq_mobius_truncated


namespace RayClassHeckeMoment

/-! ## 一、`s = 2` 的理想项与绝对收敛 -/

section Basic

variable (K : Type*) [Field K] [NumberField K]

/-- 单个理想项的 Euler 因子：`1/(N𝔞)²`。零理想处取 `0`（因为 `N⊥ = 0`），
单位理想处取 `1`。 -/
noncomputable def idealTerm (I : Ideal (𝓞 K)) : ℂ := ((Ideal.absNorm I : ℂ) ^ 2)⁻¹

@[simp] lemma idealTerm_bot : idealTerm (K := K) (⊥ : Ideal (𝓞 K)) = 0 := by
  simp [idealTerm]

@[simp] lemma idealTerm_top : idealTerm (K := K) (⊤ : Ideal (𝓞 K)) = 1 := by
  simp [idealTerm]

/-- `idealTerm` 在理想乘法下完全乘性（绝对范数是幺半群同态）。 -/
lemma idealTerm_mul (A B : Ideal (𝓞 K)) :
    idealTerm (K := K) (A * B) = idealTerm (K := K) A * idealTerm (K := K) B := by
  show ((Ideal.absNorm (A * B) : ℂ) ^ 2)⁻¹
      = ((Ideal.absNorm A : ℂ) ^ 2)⁻¹ * ((Ideal.absNorm B : ℂ) ^ 2)⁻¹
  rw [map_mul]
  push_cast
  rw [mul_pow, mul_inv]

/-- `idealTerm` 的范数就是实数 `1/(N𝔞)²`。 -/
lemma norm_idealTerm (I : Ideal (𝓞 K)) :
    ‖idealTerm (K := K) I‖ = 1 / (Ideal.absNorm I : ℝ) ^ 2 := by
  rw [idealTerm, norm_inv, norm_pow, Complex.norm_natCast, inv_eq_one_div]

/-- **`s = 2` 处理想项的绝对收敛**：`Σ_{𝔞} ‖1/(N𝔞)²‖ < ∞`。
由已有的实数列绝对收敛 `summable_ideal_inv_absNorm_sq` 补上零理想一项得到。 -/
theorem summable_idealTerm_norm :
    Summable (fun I : Ideal (𝓞 K) => ‖idealTerm (K := K) I‖) := by
  have h := summable_ideal_inv_absNorm_sq K
  have h' : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => ‖idealTerm (K := K) I.1‖) := by
    simpa only [norm_idealTerm] using h
  have hcompl : Summable (fun I : {I : Ideal (𝓞 K) // I ∈ ({I | I ≠ (⊥ : Ideal (𝓞 K))} :
      Set (Ideal (𝓞 K)))ᶜ} => ‖idealTerm (K := K) I.1‖) := by
    have hfin : (({I | I ≠ (⊥ : Ideal (𝓞 K))} : Set (Ideal (𝓞 K)))ᶜ).Finite := by
      have hset : (({I | I ≠ (⊥ : Ideal (𝓞 K))} : Set (Ideal (𝓞 K)))ᶜ) = {⊥} := by
        ext I
        simp
      rw [hset]
      exact Set.finite_singleton ⊥
    exact hfin.summable (fun I : Ideal (𝓞 K) => ‖idealTerm (K := K) I‖)
  exact (summable_subtype_and_compl (f := fun I : Ideal (𝓞 K) => ‖idealTerm (K := K) I‖)
    (s := {I | I ≠ (⊥ : Ideal (𝓞 K))})).mp ⟨h', hcompl⟩

/-- **`s = 2` 处理想项的绝对收敛**（复数版本）。 -/
theorem summable_idealTerm : Summable (fun I : Ideal (𝓞 K) => idealTerm (K := K) I) :=
  Summable.of_norm (by simpa only [norm_idealTerm] using summable_idealTerm_norm K)

end Basic

/-! ## 二、`dedekindZeta K 2` 等于理想求和 -/

section Dedekind

variable (K : Type*) [Field K] [NumberField K]

/-- 范数纤维 `{𝔞 // N𝔞 = n}` 上的求和等于 `LSeries` 的第 `n` 项。 -/
lemma LSeries_term_eq_tsum_fiber (n : ℕ) :
    LSeries.term (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) 2 n
      = ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, idealTerm (K := K) I.1 := by
  classical
  haveI hfin : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) n).fintype
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`：纤维只有零理想，两边都是 `0`
    have hunique : Subsingleton {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} := by
      refine ⟨fun I J => ?_⟩
      have hI : (I.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
      have hJ : (J.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp J.2
      exact Subtype.ext (hI.trans hJ.symm)
    rw [LSeries.term_zero]
    calc (0 : ℂ) = ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = 0}, (0 : ℂ) := by simp
      _ = ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = 0}, idealTerm (K := K) I.1 := by
        refine tsum_congr fun I => ?_
        have hI : (I.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
        rw [hI, idealTerm_bot]
  · -- `n > 0`：每个被加项都是 `(n^2)⁻¹`
    rw [LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)]
    have hpow : (n : ℂ) ^ (2 : ℂ) = (n : ℂ) ^ 2 := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [hpow, div_eq_mul_inv]
    have hconst : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        idealTerm (K := K) I.1 = ((n : ℂ) ^ 2)⁻¹ := by
      intro I
      rw [idealTerm, I.2]
    rw [tsum_congr hconst, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset {I : Ideal (𝓞 K) // Ideal.absNorm I = n}).card : ℂ)
        = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) := by
      rw [Finset.card_univ, Nat.card_eq_fintype_card]
    rw [hcard]

/-- **`dedekindZeta K 2` 等于全部非零理想的 `1/(N𝔞)²` 之和**。

`dedekindZeta` 按范数分层（`LSeries` 的系数是范数为 `n` 的理想个数），
按范数纤维重排即得。 -/
theorem dedekindZeta_two_eq_tsum_idealTerm :
    NumberField.dedekindZeta K 2 = ∑' I : Ideal (𝓞 K), idealTerm (K := K) I := by
  classical
  have hfiber : ∀ n : ℕ,
      Summable (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => idealTerm (K := K) I.1) :=
    fun n => (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) n).summable
      (fun I : Ideal (𝓞 K) => idealTerm (K := K) I)
  let e : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 K) :=
    Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => Ideal.absNorm I)
  have hsig : Summable (fun p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) =>
      idealTerm (K := K) p.2.1) := by
    have h1 : Summable (fun p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) =>
        idealTerm (K := K) (e p)) :=
      (Equiv.summable_iff e).mpr (summable_idealTerm K)
    exact h1.congr fun p => by simp [e]
  have hstep1 : NumberField.dedekindZeta K 2
      = ∑' n : ℕ, ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          idealTerm (K := K) I.1 := by
    change (∑' n : ℕ, LSeries.term (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) //
      Ideal.absNorm I = n} : ℂ)) 2 n) = _
    exact tsum_congr fun n => LSeries_term_eq_tsum_fiber K n
  rw [hstep1]
  have hstep2 : (∑' n : ℕ, ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        idealTerm (K := K) I.1)
      = ∑' p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
          idealTerm (K := K) p.2.1 := by
    have h := Summable.tsum_sigma'
      (f := fun p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) =>
        idealTerm (K := K) p.2.1) hfiber hsig
    exact h.symm
  rw [hstep2]
  exact Equiv.tsum_eq e (fun I => idealTerm (K := K) I)

end Dedekind

/-! ## 三、有限 Euler 乘积

对有限个素理想组成的集合 `s`，把「素因子都落在 `s` 里的非零理想」上的和
按素因子指数展开，等于局部因子之积。 -/

/-- 数域整数环的高度一素谱（非零素理想）。 -/
abbrev HeightSpectrum (K : Type*) [Field K] [NumberField K] : Type _ :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

section FiniteEuler

variable (K : Type*) [Field K] [NumberField K]
variable [DecidableEq (HeightSpectrum K)]

/-- 素理想 `v` 在理想 `I` 中的重数。 -/
noncomputable def hcount (v : HeightSpectrum K) (I : Ideal (𝓞 K)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I).factors

set_option linter.unusedSectionVars false in
/-- `maxPowDividing` 就是素理想的 `hcount` 次幂（定义展开）。 -/
lemma maxPowDividing_eq_pow_hcount (v : HeightSpectrum K) (I : Ideal (𝓞 K)) :
    v.maxPowDividing I = v.asIdeal ^ hcount (K := K) v I := rfl

set_option linter.unusedSectionVars false in
/-- 重数在理想乘法下可加。 -/
lemma hcount_mul (v : HeightSpectrum K) {A B : Ideal (𝓞 K)} (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    hcount (K := K) v (A * B) = hcount (K := K) v A + hcount (K := K) v B := by
  have hA' : Associates.mk A ≠ 0 := Associates.mk_ne_zero.mpr hA
  have hB' : Associates.mk B ≠ 0 := Associates.mk_ne_zero.mpr hB
  have h := Associates.count_mul (a := Associates.mk A) (b := Associates.mk B) hA' hB'
    v.associates_irreducible
  simp only [hcount, show Associates.mk (A * B) = Associates.mk A * Associates.mk B
    from (Associates.mk_mul_mk (x := A) (y := B)).symm]
  exact h

set_option linter.unusedSectionVars false in
/-- 素理想在自己幂中的重数就是幂次。 -/
lemma hcount_pow_self (v : HeightSpectrum K) (k : ℕ) :
    hcount (K := K) v (v.asIdeal ^ k) = k := by
  have h := Associates.count_pow (a := Associates.mk v.asIdeal)
    (Associates.mk_ne_zero.mpr v.ne_bot) v.associates_irreducible k
  simp only [hcount, show Associates.mk (v.asIdeal ^ k) = (Associates.mk v.asIdeal) ^ k
    from Associates.mk_pow v.asIdeal k, h, Associates.count_self v.associates_irreducible, mul_one]

set_option linter.unusedSectionVars false in
/-- 其它素理想的幂在本素理想处的重数为零。 -/
lemma hcount_pow_of_ne {v w : HeightSpectrum K} (hvw : v ≠ w) (k : ℕ) :
    hcount (K := K) v (w.asIdeal ^ k) = 0 := by
  have h := Associates.count_pow (a := Associates.mk w.asIdeal)
    (Associates.mk_ne_zero.mpr w.ne_bot) v.associates_irreducible k
  have hne : Associates.mk v.asIdeal ≠ Associates.mk w.asIdeal := by
    intro heq
    rw [Associates.mk_eq_mk_iff_associated, associated_iff_eq] at heq
    exact hvw (HeightOneSpectrum.ext heq)
  simp only [hcount, show Associates.mk (w.asIdeal ^ k) = (Associates.mk w.asIdeal) ^ k
    from Associates.mk_pow w.asIdeal k, h, Associates.count_eq_zero_of_ne v.associates_irreducible
    w.associates_irreducible hne, mul_zero]

set_option linter.unusedSectionVars false in
/-- 若素理想不整除理想，则它在该理想上的 `maxPowDividing` 是单位理想。 -/
lemma maxPowDividing_eq_one_of_not_dvd (v : HeightSpectrum K) {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) (h : ¬ v.asIdeal ∣ I) : v.maxPowDividing I = 1 := by
  have hc : hcount (K := K) v I = 0 := by
    by_contra hne
    exact h ((Associates.count_ne_zero_iff_dvd (a := I) hI v.irreducible).mp hne)
  rw [maxPowDividing_eq_pow_hcount, hc, pow_zero]

/-- **理想的有限乘积分解**：若 `I` 的非零素因子都在 `s` 里，
则 `I = ∏_{v ∈ s} v^(v 在 I 中的重数)`。 -/
lemma prod_maxPowDividing_eq_self {s : Finset (HeightSpectrum K)} {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) (hs : ∀ q : HeightSpectrum K, q.asIdeal ∣ I → q ∈ s) :
    I = ∏ q ∈ s, q.maxPowDividing I := by
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hI]
  refine (finprod_eq_finsetProd_of_mulSupport_subset (fun q : HeightSpectrum K =>
    q.maxPowDividing I) ?_)
  intro q hq
  simp only [Function.mem_mulSupport] at hq
  by_contra hqs
  exact hq (maxPowDividing_eq_one_of_not_dvd K q hI (fun hd => hqs (hs q hd)))

set_option linter.unusedSectionVars false in
/-- 若素理想整除 `∏_{u ∈ s} u^k_u`，则它必定属于 `s`。 -/
lemma mem_of_dvd_finset_prod_maxPowDividing {s : Finset (HeightSpectrum K)}
    {I : Ideal (𝓞 K)} {q : HeightSpectrum K}
    (hq : q.asIdeal ∣ ∏ u ∈ s, u.maxPowDividing I) : q ∈ s := by
  have hqprime : Prime q.asIdeal := Ideal.prime_of_isPrime q.ne_bot q.isPrime
  obtain ⟨u, hu, hdiv⟩ :=
    (Prime.dvd_finsetProd_iff (pp := hqprime) (g := fun u : HeightSpectrum K =>
      u.maxPowDividing I)).mp hq
  rw [maxPowDividing_eq_pow_hcount] at hdiv
  have hqu : q.asIdeal ∣ u.asIdeal := Prime.dvd_of_dvd_pow hqprime hdiv
  have huprime : Prime u.asIdeal := Ideal.prime_of_isPrime u.ne_bot u.isPrime
  rw [Prime.dvd_prime_iff_associated hqprime huprime, associated_iff_eq] at hqu
  have hqu' : q = u := HeightOneSpectrum.ext hqu
  rwa [hqu']

set_option linter.unusedSectionVars false in
/-- 若素理想整除 `J * 𝔭^k`，则它属于 `insert 𝔭 s`。 -/
lemma mem_of_dvd_mul_primePow {s : Finset (HeightSpectrum K)} {p : HeightSpectrum K}
    {J : Ideal (𝓞 K)}
    (hJ : ∀ q : HeightSpectrum K, q.asIdeal ∣ J → q ∈ s) (k : ℕ) {q : HeightSpectrum K}
    (hq : q.asIdeal ∣ J * p.asIdeal ^ k) : q = p ∨ q ∈ s := by
  have hqprime : Prime q.asIdeal := Ideal.prime_of_isPrime q.ne_bot q.isPrime
  rcases (Prime.dvd_mul hqprime).mp hq with h | h
  · exact Or.inr (hJ q h)
  · have hpow : q.asIdeal ∣ p.asIdeal := Prime.dvd_of_dvd_pow hqprime h
    have hpprime : Prime p.asIdeal := Ideal.prime_of_isPrime p.ne_bot p.isPrime
    rw [Prime.dvd_prime_iff_associated hqprime hpprime, associated_iff_eq] at hpow
    exact Or.inl (HeightOneSpectrum.ext hpow)

set_option linter.unusedSectionVars false in
/-- `v ≠ p` 时，`v` 在 `J * 𝔭^k` 中的 `maxPowDividing` 与在 `J` 中相同。 -/
lemma maxPowDividing_mul_eq_of_ne {v p : HeightSpectrum K} (hvp : v ≠ p) {J : Ideal (𝓞 K)}
    (hJ : J ≠ ⊥) (k : ℕ) :
    v.maxPowDividing (J * p.asIdeal ^ k) = v.maxPowDividing J := by
  rw [maxPowDividing_eq_pow_hcount, maxPowDividing_eq_pow_hcount,
    hcount_mul (K := K) v hJ (pow_ne_zero _ p.ne_bot), hcount_pow_of_ne (K := K) hvp k, add_zero]

set_option linter.unusedSectionVars false in
/-- `p` 在 `J * 𝔭^k` 中的重数等于 `p` 在 `J` 中的重数加 `k`。 -/
lemma hcount_mul_primePow (p : HeightSpectrum K) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (k : ℕ) :
    hcount (K := K) p (J * p.asIdeal ^ k) = hcount (K := K) p J + k := by
  rw [hcount_mul (K := K) p hJ (pow_ne_zero _ p.ne_bot), hcount_pow_self]

/-- 局部 Euler 因子 `(1 − 1/(N𝔭)²)⁻¹`。 -/
noncomputable def localEulerFactor (p : HeightSpectrum K) : ℂ :=
  (1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹)⁻¹



/-! ### 三.1 支撑集谓词与两个映射 -/

/-- 「非零理想的素因子都落在 `s` 里」。 -/
def HasSupportInFinset (s : Finset (HeightSpectrum K)) (I : Ideal (𝓞 K)) : Prop :=
  ∀ q : HeightSpectrum K, q.asIdeal ∣ I → q ∈ s

/-- 「非零理想的素因子都落在 `s ∪ {p}` 里」。 -/
abbrev HasSupportInInsert (p : HeightSpectrum K) (s : Finset (HeightSpectrum K))
    (I : Ideal (𝓞 K)) : Prop :=
  HasSupportInFinset K (insert p s) I

/-- 抽出 `p` 的指数 `k`，其余部分留在 `s` 内。 -/
noncomputable def eulerFwd (p : HeightSpectrum K) (s : Finset (HeightSpectrum K))
    (I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInInsert K p s I}) :
    {J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} × ℕ :=
  (⟨∏ q ∈ s, q.maxPowDividing I.1,
    Finset.prod_ne_zero_iff.mpr (fun q _ => by
      rw [maxPowDividing_eq_pow_hcount]
      exact pow_ne_zero _ q.ne_bot),
    fun q hq => mem_of_dvd_finset_prod_maxPowDividing K hq⟩,
   hcount (K := K) p I.1)

/-- 用 `J * p^k` 还原理想。 -/
noncomputable def eulerBwd (p : HeightSpectrum K) (s : Finset (HeightSpectrum K))
    (x : {J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} × ℕ) :
    {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInInsert K p s I} :=
  ⟨x.1.1 * p.asIdeal ^ x.2,
    mul_ne_zero x.1.2.1 (pow_ne_zero _ p.ne_bot),
    fun _q hq => Finset.mem_insert.mpr (mem_of_dvd_mul_primePow (K := K) (s := s) x.1.2.2 x.2 hq)⟩

/-- `eulerBwd` 是 `eulerFwd` 的左逆。 -/
lemma eulerBwd_eulerFwd {p : HeightSpectrum K} {s : Finset (HeightSpectrum K)} (hp : p ∉ s)
    (I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInInsert K p s I}) :
    eulerBwd K p s (eulerFwd K p s I) = I := by
  classical
  obtain ⟨I, hIne, hIsupp⟩ := I
  apply Subtype.ext
  show (∏ q ∈ s, q.maxPowDividing I) * p.asIdeal ^ hcount (K := K) p I = I
  have hmapsupp : Function.mulSupport (fun q : HeightSpectrum K => q.maxPowDividing I) ⊆
      ↑(insert p s) := by
    intro q hq
    simp only [Function.mem_mulSupport] at hq
    by_contra hqs
    refine hq (maxPowDividing_eq_one_of_not_dvd K q hIne ?_)
    intro hd
    exact hqs (hIsupp q hd)
  have hfac : ∏ᶠ q : HeightSpectrum K, q.maxPowDividing I
      = ∏ q ∈ insert p s, q.maxPowDividing I :=
    finprod_eq_finsetProd_of_mulSupport_subset (fun q : HeightSpectrum K =>
      q.maxPowDividing I) hmapsupp
  have hsplit : (∏ q ∈ insert p s, q.maxPowDividing I)
      = p.maxPowDividing I * (∏ q ∈ s, q.maxPowDividing I) := by
    rw [Finset.prod_insert hp]
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hIne]
  rw [hfac, hsplit, mul_comm]
  rfl

/-- `eulerFwd` 是 `eulerBwd` 的左逆。 -/
lemma eulerFwd_eulerBwd {p : HeightSpectrum K} {s : Finset (HeightSpectrum K)} (hp : p ∉ s)
    (x : {J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} × ℕ) :
    eulerFwd K p s (eulerBwd K p s x) = x := by
  classical
  obtain ⟨⟨J, hJne, hJsupp⟩, k⟩ := x
  apply Prod.ext
  · apply Subtype.ext
    show (∏ q ∈ s, q.maxPowDividing (J * p.asIdeal ^ k)) = J
    calc (∏ q ∈ s, q.maxPowDividing (J * p.asIdeal ^ k))
        = ∏ q ∈ s, q.maxPowDividing J := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := by
            intro hqp
            rw [hqp] at hq
            exact hp hq
          exact maxPowDividing_mul_eq_of_ne (K := K) hqp hJne k
      _ = J := (prod_maxPowDividing_eq_self K hJne hJsupp).symm
  · show hcount (K := K) p (J * p.asIdeal ^ k) = k
    have hpJ : hcount (K := K) p J = 0 := by
      by_contra hne
      exact hp (hJsupp p ((Associates.count_ne_zero_iff_dvd (a := J) hJne p.irreducible).mp hne))
    rw [hcount_mul_primePow (K := K) p hJne k, hpJ, zero_add]

/-- `A_{𝔭,s} ≃ B_s × ℕ`：理想的「`p` 进部分 × 其余部分」分解。 -/
noncomputable def eulerEquiv {p : HeightSpectrum K} {s : Finset (HeightSpectrum K)}
    (hp : p ∉ s) :
    {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInInsert K p s I} ≃
      ({J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} × ℕ) where
  toFun := eulerFwd K p s
  invFun := eulerBwd K p s
  left_inv := eulerBwd_eulerFwd K hp
  right_inv := eulerFwd_eulerBwd K hp

/-! ### 三.2 局部因子的等比级数 -/

/-- `((x^k)^2)^{-1} = ((x^2)^{-1})^k`。 -/
lemma inv_pow_sq (x : ℂ) (k : ℕ) : ((x ^ k) ^ 2)⁻¹ = ((x ^ 2)⁻¹) ^ k := by
  rw [← (pow_mul x k 2), inv_pow (x ^ 2) k, ← (pow_mul x 2 k), Nat.mul_comm k 2]

set_option linter.unusedSectionVars false in
/-- `1/(N𝔭)²` 作为等比级数的公比，其范数小于 `1`。 -/
lemma norm_ratio_prime_pow_lt_one (p : HeightSpectrum K) :
    ‖((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹‖ < 1 := by
  rw [norm_inv, norm_pow, Complex.norm_natCast]
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have h4 : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by nlinarith
  exact inv_lt_one_iff₀.mpr (Or.inr h4)

set_option linter.unusedSectionVars false in
/-- 单个素理想的局部因子级数项就是公比的幂。 -/
lemma idealTerm_prime_pow_eq (p : HeightSpectrum K) (k : ℕ) :
    idealTerm (K := K) (p.asIdeal ^ k)
      = (((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹) ^ k := by
  rw [idealTerm, map_pow, Nat.cast_pow, inv_pow_sq]

set_option linter.unusedSectionVars false in
/-- 局部因子的等比级数可和。 -/
lemma summable_idealTerm_prime_pow (p : HeightSpectrum K) :
    Summable (fun k : ℕ => idealTerm (K := K) (p.asIdeal ^ k)) :=
  (summable_geometric_of_norm_lt_one (norm_ratio_prime_pow_lt_one K p)).congr
    (fun k => (idealTerm_prime_pow_eq K p k).symm)

set_option linter.unusedSectionVars false in
/-- **单个素理想的局部 Euler 因子**是 `1/(N𝔭)²` 的等比级数之和。 -/
lemma tsum_idealTerm_prime_pow (p : HeightSpectrum K) :
    (∑' k : ℕ, idealTerm (K := K) (p.asIdeal ^ k)) = localEulerFactor (K := K) p := by
  rw [tsum_congr (fun k => idealTerm_prime_pow_eq K p k),
    tsum_geometric_of_norm_lt_one (norm_ratio_prime_pow_lt_one K p)]
  rfl

/-! ### 三.3 有限 Euler 乘积 -/

/-- **有限 Euler 乘积**：对任意有限个素理想 `s`，

```
Σ_{𝔞 ≠ 0, 素因子 ⊆ s} 1/(N𝔞)² = ∏_{𝔭 ∈ s} (1 − 1/(N𝔭)²)⁻¹。
```

用对 `s` 的归纳证明，归纳步用分解 `𝔞 = 𝔟 · 𝔭^k`（`eulerEquiv`）把和拆成
「其余部分之和 × `p` 的等比级数」，再用归纳假设与局部因子公式。 -/
theorem finite_eulerProduct (s : Finset (HeightSpectrum K)) :
    (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInFinset K s I},
        idealTerm (K := K) I.1)
      = ∏ p ∈ s, localEulerFactor (K := K) p := by
  classical
  induction s using Finset.induction with
  | empty =>
    -- 空集：只有单位理想 `⊤`
    let x₀ : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInFinset K
        (∅ : Finset (HeightSpectrum K)) I} :=
      ⟨⊤, by
        refine ⟨by simp, ?_⟩
        intro q hq
        exfalso
        have hqtop : q.asIdeal = ⊤ := le_antisymm le_top (Ideal.dvd_iff_le.mp hq)
        exact q.isPrime.ne_top hqtop⟩
    have hunique : ∀ I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInFinset K
        (∅ : Finset (HeightSpectrum K)) I}, I = x₀ := by
      intro I
      apply Subtype.ext
      obtain ⟨hIne, hIsupp⟩ := I.2
      show I.1 = ⊤
      have hprod := prod_maxPowDividing_eq_self (K := K) (s := (∅ : Finset (HeightSpectrum K)))
        hIne (fun q hd => absurd (hIsupp q hd) (Finset.notMem_empty q))
      rw [hprod]
      simp
    rw [Finset.prod_empty, tsum_eq_single x₀ (fun b hb => absurd (hunique b) hb)]
    rw [show (x₀ : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInFinset K
      (∅ : Finset (HeightSpectrum K)) I}).1 = ⊤ from rfl, idealTerm_top]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    -- 和 → `B_s × ℕ` 上的和
    have hsum_eq : (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInInsert K p s I},
        idealTerm (K := K) I.1)
        = ∑' x : {J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} × ℕ,
            idealTerm (K := K) x.1.1 * idealTerm (K := K) (p.asIdeal ^ x.2) := by
      rw [← Equiv.tsum_eq (eulerEquiv K hp).symm (fun I => idealTerm (K := K) I.1)]
      refine tsum_congr fun x => ?_
      show idealTerm (K := K) (eulerBwd K p s x).1 = _
      rw [show (eulerBwd K p s x).1 = x.1.1 * p.asIdeal ^ x.2 from rfl, idealTerm_mul]
    rw [hsum_eq]
    -- 分解成两个级数之积
    have hA : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ HasSupportInInsert K p s I} =>
        idealTerm (K := K) I.1) :=
      (summable_idealTerm K).comp_injective Subtype.val_injective
    have hB : Summable (fun J : {J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} =>
        idealTerm (K := K) J.1) :=
      (summable_idealTerm K).comp_injective Subtype.val_injective
    have hbwd : Summable (fun x : {J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} × ℕ =>
        idealTerm (K := K) (eulerBwd K p s x).1) :=
      (Equiv.summable_iff (eulerEquiv K hp).symm).mpr hA
    have hBK : Summable (fun x : {J : Ideal (𝓞 K) // J ≠ ⊥ ∧ HasSupportInFinset K s J} × ℕ =>
        idealTerm (K := K) x.1.1 * idealTerm (K := K) (p.asIdeal ^ x.2)) :=
      hbwd.congr fun x => by
        show idealTerm (K := K) (eulerBwd K p s x).1 = _
        rw [show (eulerBwd K p s x).1 = x.1.1 * p.asIdeal ^ x.2 from rfl, idealTerm_mul]
    rw [← Summable.tsum_mul_tsum hB (summable_idealTerm_prime_pow K p) hBK]
    rw [ih, tsum_idealTerm_prime_pow, mul_comm]
end FiniteEuler


/-! ## 四、整体 Euler 乘积

利用有限 Euler 乘积 `finite_eulerProduct` 与 Tannery 定理（有界收敛下 `tsum` 与项极限交换）
把有限截断 `∏_{𝔭∈S} L_𝔭` 的极限与理想求和 `∑'_{𝔞} 1/(N𝔞)²` 对上。 -/

section Global

variable (K : Type*) [Field K] [NumberField K]

/-- 素因子都在 `S` 里的非零理想构成的集合。 -/
def supportSet (S : Finset (HeightSpectrum K)) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ ⊥ ∧ HasSupportInFinset K S I}

/-- 局部因子的公比 `q_𝔭 = ((N𝔭)²)⁻¹` 的范数不超过 `1/4`。 -/
lemma norm_q_le_quarter (p : HeightSpectrum K) :
    ‖((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹‖ ≤ 1 / 4 := by
  rw [norm_inv, norm_pow, Complex.norm_natCast]
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have h4 : (4 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by nlinarith
  rw [show ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹
      = 1 / ((Ideal.absNorm p.asIdeal : ℝ) ^ 2) from (one_div _).symm]
  exact one_div_le_one_div_of_le (by norm_num) h4

/-- `1 − q_𝔭 ≠ 0`，其中 `q_𝔭 = ((N𝔭)²)⁻¹`。 -/
lemma one_sub_q_ne_zero (p : HeightSpectrum K) :
    (1 : ℂ) - ((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹ ≠ 0 := by
  intro h0
  have h1 : ((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹ = 1 := by linear_combination -h0
  have hlt := norm_q_le_quarter K p
  rw [h1, norm_one] at hlt
  norm_num at hlt

/-- `‖(1 − q)⁻¹‖ ≤ 4/3`。 -/
lemma norm_one_sub_q_inv_le (p : HeightSpectrum K) :
    ‖(1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹)⁻¹‖ ≤ 4 / 3 := by
  set q : ℂ := ((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹ with hqdef
  have hq : ‖q‖ ≤ 1 / 4 := norm_q_le_quarter K p
  have hlow : (3 : ℝ) / 4 ≤ ‖(1 : ℂ) - q‖ := by
    have h := (abs_le.mp (abs_norm_sub_norm_le (1 : ℂ) q)).2
    rw [norm_one] at h
    linarith
  rw [norm_inv, inv_eq_one_div]
  calc 1 / ‖(1 : ℂ) - q‖ ≤ 1 / (3 / 4) := one_div_le_one_div_of_le (by norm_num) hlow
    _ = 4 / 3 := by norm_num

/-- 局部因子对 `1` 的偏差的范数界：`‖L_𝔭 − 1‖ ≤ (4/3)·‖q_𝔭‖`。 -/
lemma norm_localEulerFactor_sub_one_le (p : HeightSpectrum K) :
    ‖localEulerFactor (K := K) p - 1‖
      ≤ (4 / 3) * ‖((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹‖ := by
  set q : ℂ := ((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹ with hqdef
  have hne : (1 : ℂ) - q ≠ 0 := one_sub_q_ne_zero K p
  have hqinv : ‖(1 - q)⁻¹‖ ≤ 4 / 3 := norm_one_sub_q_inv_le K p
  have heq : (1 - q)⁻¹ - 1 = q * (1 - q)⁻¹ := by
    have h : (1 - q)⁻¹ * (1 - q) = 1 := inv_mul_cancel₀ hne
    calc (1 - q)⁻¹ - 1 = (1 - q)⁻¹ - (1 - q)⁻¹ * (1 - q) := by rw [h]
      _ = (1 - q)⁻¹ * (1 - (1 - q)) := by ring
      _ = (1 - q)⁻¹ * q := by ring
      _ = q * (1 - q)⁻¹ := by ring
  have hL : localEulerFactor (K := K) p = (1 - q)⁻¹ := rfl
  rw [hL, heq, norm_mul]
  calc ‖q‖ * ‖(1 - q)⁻¹‖ ≤ ‖q‖ * (4 / 3) :=
        mul_le_mul_of_nonneg_left hqinv (norm_nonneg _)
    _ = (4 / 3) * ‖q‖ := by ring

/-- 局部因子族可乘：`∏'_𝔭 L_𝔭` 收敛。 -/
theorem multipliable_localEulerFactor :
    Multipliable (fun p : HeightSpectrum K => localEulerFactor (K := K) p) := by
  classical
  have hinj : Function.Injective (fun p : HeightSpectrum K => p.asIdeal) := by
    intro p q h
    exact HeightOneSpectrum.ext h
  have hsum_q : Summable (fun p : HeightSpectrum K =>
      ‖((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹‖) := by
    have h1 : Summable (fun p : HeightSpectrum K => idealTerm (K := K) p.asIdeal) :=
      (summable_idealTerm K).comp_injective hinj
    simpa only [idealTerm] using h1.norm
  have ha : Summable (fun p : HeightSpectrum K => localEulerFactor (K := K) p - 1) :=
    Summable.of_norm_bounded (hsum_q.mul_left (4 / 3))
      (fun p => norm_localEulerFactor_sub_one_le K p)
  exact (Complex.multipliable_one_add_of_summable ha).congr (fun p => by ring)

/-- **有限 Euler 乘积的极限形式**：`∏_{𝔭∈S} L_𝔭` 随 `S` 增大趋向理想求和。 -/
theorem tendsto_finsetProd_localEulerFactor :
    Tendsto (fun S : Finset (HeightSpectrum K) => ∏ p ∈ S, localEulerFactor (K := K) p)
      atTop (𝓝 (∑' I : Ideal (𝓞 K), idealTerm (K := K) I)) := by
  classical
  -- 有限乘积 = 支撑集在 `S` 内的理想之和
  have hTS : ∀ S : Finset (HeightSpectrum K),
      (∑' I : Ideal (𝓞 K), (supportSet (K := K) S).indicator
        (fun I => idealTerm (K := K) I) I)
        = ∏ p ∈ S, localEulerFactor (K := K) p := by
    intro S
    rw [← tsum_subtype (supportSet (K := K) S) (fun I => idealTerm (K := K) I)]
    exact finite_eulerProduct K S
  -- 逐点收敛
  have hab : ∀ I : Ideal (𝓞 K), Tendsto (fun S : Finset (HeightSpectrum K) =>
      (supportSet (K := K) S).indicator (fun J => idealTerm (K := K) J) I)
      atTop (𝓝 (idealTerm (K := K) I)) := by
    intro I
    by_cases hI : I = ⊥
    · subst hI
      have hzero : (fun S : Finset (HeightSpectrum K) =>
          (supportSet (K := K) S).indicator (fun J => idealTerm (K := K) J)
            (⊥ : Ideal (𝓞 K))) = fun _ => (0 : ℂ) := by
        funext S
        rw [Set.indicator_of_notMem]
        simp [supportSet]
      rw [hzero, idealTerm_bot]
      exact tendsto_const_nhds
    · have hfin : {p : HeightSpectrum K | p.asIdeal ∣ I}.Finite := Ideal.finite_factors hI
      have hev : (fun _ : Finset (HeightSpectrum K) => idealTerm (K := K) I) =ᶠ[atTop]
          (fun S : Finset (HeightSpectrum K) =>
            (supportSet (K := K) S).indicator (fun J => idealTerm (K := K) J) I) := by
        refine eventually_atTop.mpr ⟨hfin.toFinset, fun S hS => ?_⟩
        have hmem : I ∈ supportSet (K := K) S := by
          refine ⟨hI, fun p hp => ?_⟩
          exact hS (hfin.mem_toFinset.mpr hp)
        exact Eq.symm (Set.indicator_of_mem (f := fun J => idealTerm (K := K) J) hmem)
      exact Tendsto.congr' hev tendsto_const_nhds
  -- 有界性
  have hbound : ∀ᶠ S in (atTop : Filter (Finset (HeightSpectrum K))), ∀ I : Ideal (𝓞 K),
      ‖(supportSet (K := K) S).indicator (fun J => idealTerm (K := K) J) I‖
        ≤ ‖idealTerm (K := K) I‖ :=
    Eventually.of_forall fun S I => by
      by_cases h : I ∈ supportSet (K := K) S
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact norm_nonneg _
  have hT := tendsto_tsum_of_dominated_convergence
    (𝓕 := (atTop : Filter (Finset (HeightSpectrum K))))
    (f := fun S I => (supportSet (K := K) S).indicator
      (fun J => idealTerm (K := K) J) I)
    (g := fun I => idealTerm (K := K) I)
    (bound := fun I => ‖idealTerm (K := K) I‖)
    (summable_idealTerm_norm K) hab hbound
  rw [show (fun S : Finset (HeightSpectrum K) => ∏ p ∈ S, localEulerFactor (K := K) p)
      = fun S => ∑' I : Ideal (𝓞 K), (supportSet (K := K) S).indicator
          (fun I => idealTerm (K := K) I) I from funext fun S => (hTS S).symm]
  exact hT

/-- **整体的 Dedekind ζ 的 Euler 乘积**（不需要全虚假设）：

```
ζ_K(2) = ∏'_𝔭 (1 − 1/(N𝔭)²)⁻¹。
```
证明：有限乘积恒等式给出 `∏_{𝔭∈S} L_𝔭 = Σ_{支撑⊆S} 1/(N𝔞)²`；由 Tannery 定理，
当 `S` 增大时此式收敛到全部理想之和（即 `ζ_K(2)`）；另一方面局部因子族可乘，
`∏_{𝔭∈S} L_𝔭` 同时也收敛到 `∏'_𝔭 L_𝔭`；由极限唯一性得证。 -/
theorem dedekindZeta_two_eulerProduct_global :
    NumberField.dedekindZeta K 2
      = ∏' p : HeightSpectrum K, localEulerFactor (K := K) p := by
  classical
  have h1 : Tendsto (fun S : Finset (HeightSpectrum K) =>
      ∏ p ∈ S, localEulerFactor (K := K) p)
      atTop (𝓝 (∑' I : Ideal (𝓞 K), idealTerm (K := K) I)) :=
    tendsto_finsetProd_localEulerFactor K
  have h2 : Tendsto (fun S : Finset (HeightSpectrum K) =>
      ∏ p ∈ S, localEulerFactor (K := K) p)
      atTop (𝓝 (∏' p : HeightSpectrum K, localEulerFactor (K := K) p)) := by
    have h := (multipliable_localEulerFactor K).hasProd
    rwa [HasProd, SummationFilter.unconditional] at h
  have heq : (∑' I : Ideal (𝓞 K), idealTerm (K := K) I)
      = ∏' p : HeightSpectrum K, localEulerFactor (K := K) p :=
    tendsto_nhds_unique h1 h2
  rw [dedekindZeta_two_eq_tsum_idealTerm K, heq]

/-- **论文要求的逐字形式**（带 `IsTotallyComplex` 假设；该假设在 `s = 2 > 1` 处其实用不到，
所以下面的 `dedekindZeta_two_eulerProduct_global` 是更强的无条件版本）。

注意形式上的修正：题面里的 `(1 - (N𝔭)^2⁻¹)⁻¹` 会被 Lean 解析成 `(1 - (N𝔭)^(2⁻¹))⁻¹`
（`2⁻¹` 需要 `Inv ℕ` 实例，无法通过类型检查）；数学上正确、也是本处所证的写法是
`(1 - ((N𝔭)^2)⁻¹)⁻¹`。 -/
theorem dedekindZeta_two_eulerProduct [IsTotallyComplex K] :
    NumberField.dedekindZeta K 2
      = ∏' p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          (1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ 2)⁻¹)⁻¹ := by
  simpa only [localEulerFactor] using dedekindZeta_two_eulerProduct_global K

end Global

end RayClassHeckeMoment

/-! ## 五、公理检查

按 Mathlib 惯例允许 `propext`、`Classical.choice`、`Quot.sound`；
不应出现 `sorryAx` 或任何自定义公理。 -/

#print axioms RayClassHeckeMoment.summable_idealTerm
#print axioms RayClassHeckeMoment.dedekindZeta_two_eq_tsum_idealTerm
#print axioms RayClassHeckeMoment.tsum_idealTerm_prime_pow
#print axioms RayClassHeckeMoment.finite_eulerProduct
#print axioms RayClassHeckeMoment.multipliable_localEulerFactor
#print axioms RayClassHeckeMoment.tendsto_finsetProd_localEulerFactor
#print axioms RayClassHeckeMoment.dedekindZeta_two_eulerProduct_global
#print axioms RayClassHeckeMoment.dedekindZeta_two_eulerProduct

/-
# 引理 2.4：去掉与模数不互素的理想（论文第 276–377 行）

本文件证明论文的引理 2.4：

```
H_𝔮(X) = (λ_K φ_K(𝔮)/Q) (log Q + Σ_𝔮) + O_K(1)，   X = Q/(8B_K)。
```

Lean 版本（因为 `HqCoprime` 的截断点是自然数，所以用 `T : ℕ`）：

```
∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ q ≠ ⊥, ∀ T : ℕ,
  N𝔮/(8B) ≤ T → T ≤ N𝔮 → |HqCoprime K q T − eta K q| ≤ C
```

## 证明结构（对应论文第 311–377 行）

1. **Möbius 反演**（论文 (mobius-harmonic)，第 314–321 行）：
   把 `H_𝔮(T)` 写成 `Σ_{𝔡∣rad(𝔮), N𝔡≤T} (μ(𝔡)/N𝔡)·H_K(⌊T/N𝔡⌋)`。
   这一步分两块：
   * `radProd_dvd_iff`：对两两不同的素理想，`∀𝔭∈t, 𝔭∣I ↔ ∏_{𝔭∈t}𝔭 ∣ I`；
   * `sum_dvd_mul_Hq`：被 `𝔡` 整除的理想的调和和等于 `(1/N𝔡)·H_K(⌊T/N𝔡⌋)`，
     靠 `J ↦ 𝔡·J` 在「范数不超过 `T/N𝔡` 的理想」与「范数不超过 `T` 且被 `𝔡` 整除的
     理想」之间的双射（`Finset.sum_image`）。
2. **代入引理 2.3**（第 325–333 行）：`H_K(m) = λ_K log m + κ_K + O(m^{-1/2})`，
   误差总和 `≪ T^{-1/2} ∏(1+1/√N𝔭)`。
3. **补回 `N𝔡 > T` 的项**（第 334–348 行）：这些项里 `|log(T/N𝔡)| ≤ log(8B)`，
   总误差 `≪ 2^{ω(𝔮)}·log(8B)/T ≪_K 1`（因为 `2^{ω(𝔮)} ≤ N𝔮`、`T ≥ N𝔮/(8B)`）。
4. **主项**（第 350–376 行）：有限 Euler 乘积及其对数导数
   `Σ μ/N𝔡 = F_𝔮 = φ_K(𝔮)/N𝔮`、`−Σ μ log(N𝔡)/N𝔡 = F_𝔮 Σ_𝔮`，
   把主项化成 `F_𝔮(λ_K log T + κ_K + λ_K Σ_𝔮)`，
   再与 `eta K q = λ_K F_𝔮 (log Q + Σ_𝔮)` 相差
   `F_𝔮(λ_K log(T/Q) + κ_K) = O_K(1)`（因为 `T/Q ∈ [1/(8B), 1]`）。

所有结论都没有 `sorry`，也没有自定义公理。
-/


attribute [local instance] Classical.propDecidable


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、把 `primeDivs` 搬到 `HeightSpectrum` -/

/-- 把 `primeDivs K q` 里的素理想（`Ideal (𝓞 K)`）搬到 `HeightSpectrum K`。 -/
noncomputable def primeDivsSpectrum (K : Type*) [Field K] [NumberField K]
    (q : Ideal (𝓞 K)) : Finset (HeightSpectrum K) := by
  classical
  exact (primeDivs K q).attach.image (fun x =>
    IsDedekindDomain.HeightOneSpectrum.ofPrime
      (UniqueFactorizationMonoid.prime_of_factor x.1
        (Multiset.mem_toFinset.mp (by simpa [primeDivs] using x.2))))

/-- `primeDivsSpectrum` 的成员判定：`p ∈ s ↔ p.asIdeal ∈ primeDivs K q`。 -/
theorem mem_primeDivsSpectrum {q : Ideal (𝓞 K)} {p : HeightSpectrum K} :
    p ∈ primeDivsSpectrum K q ↔ p.asIdeal ∈ primeDivs K q := by
  classical
  constructor
  · intro hp
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hp
    rw [← hx]
    exact x.2
  · intro hp
    refine Finset.mem_image.mpr ⟨⟨p.asIdeal, hp⟩, Finset.mem_attach _ _, ?_⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext rfl

/-! ## 二、去掉有限个素因子的 Euler 乘积 -/

/-- 去掉 `q` 的素因子之后的局部因子：`𝔭 | q` 处取 `1`，否则取 `L_𝔭`。 -/
noncomputable abbrev restrictedLocalFactor (q : Ideal (𝓞 K)) (p : HeightSpectrum K) : ℂ :=
  if p.asIdeal ∈ primeDivs K q then 1 else localEulerFactor (K := K) p

/-- 「去掉 `q` 的素因子」的 Euler 乘积 `∏'_𝔭 (if 𝔭 | q then 1 else L_𝔭)`。 -/
noncomputable abbrev restrictedEulerProduct (q : Ideal (𝓞 K)) : ℂ :=
  ∏' p : HeightSpectrum K, restrictedLocalFactor K q p

/-- **从全局 Euler 乘积除掉有限个因子。**

对非零整理想 `𝔮`，

```
ζ_K(2) · ∏_{𝔭|𝔮} (1 − 1/(N𝔭)²) = ∏'_𝔭 (if 𝔭 | 𝔮 then 1 else (1 − 1/(N𝔭)²)⁻¹)。
```

证明用 Mathlib 的 `Multipliable.tsum_congr_cofinite₀`：局部因子族 `L_𝔭` 可乘，
且只在有限个 `𝔭 | 𝔮` 处把 `L_𝔭` 换成 `1`；换掉之后的 `tprod` 等于
`(∏'_𝔭 L_𝔭) · ((∏_{𝔭|𝔮} 1) / (∏_{𝔭|𝔮} L_𝔭)) = ζ_K(2) · ∏_{𝔭|𝔮}(1 − 1/(N𝔭)²)`。 -/
theorem dedekindZeta_two_mul_prod_primeDivs (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) :
    NumberField.dedekindZeta K 2 * ∏ p ∈ primeDivs K q, (1 - ((Ideal.absNorm p : ℂ) ^ 2)⁻¹)
      = restrictedEulerProduct K q := by
  classical
  have hprod : ∏ p ∈ primeDivsSpectrum K q, localEulerFactor (K := K) p
      = (∏ p ∈ primeDivs K q, (1 - ((Ideal.absNorm p : ℂ) ^ 2)⁻¹))⁻¹ := by
    rw [primeDivsSpectrum]
    rw [Finset.prod_image]
    · rw [show ∏ x ∈ (primeDivs K q).attach,
          localEulerFactor (K := K) (IsDedekindDomain.HeightOneSpectrum.ofPrime
            (UniqueFactorizationMonoid.prime_of_factor x.1
              (Multiset.mem_toFinset.mp (by simpa [primeDivs] using x.2))))
          = ∏ x ∈ (primeDivs K q).attach, (1 - ((Ideal.absNorm x.1 : ℂ) ^ 2)⁻¹)⁻¹ from
        Finset.prod_congr rfl (fun x _ => rfl)]
      rw [show ∏ x ∈ (primeDivs K q).attach, (1 - ((Ideal.absNorm x.1 : ℂ) ^ 2)⁻¹)⁻¹
            = ∏ x ∈ primeDivs K q, (1 - ((Ideal.absNorm x : ℂ) ^ 2)⁻¹)⁻¹ from
          Finset.prod_attach (primeDivs K q)
            (fun p : Ideal (𝓞 K) => (1 - ((Ideal.absNorm p : ℂ) ^ 2)⁻¹)⁻¹)]
      exact Finset.prod_inv_distrib (fun p : Ideal (𝓞 K) => (1 - ((Ideal.absNorm p : ℂ) ^ 2)⁻¹))
    · intro x _ y _ hxy
      have hx : (IsDedekindDomain.HeightOneSpectrum.ofPrime
          (UniqueFactorizationMonoid.prime_of_factor x.1
            (Multiset.mem_toFinset.mp (by simpa [primeDivs] using x.2)))).asIdeal = x.1 := rfl
      have hy : (IsDedekindDomain.HeightOneSpectrum.ofPrime
          (UniqueFactorizationMonoid.prime_of_factor y.1
            (Multiset.mem_toFinset.mp (by simpa [primeDivs] using y.2)))).asIdeal = y.1 := rfl
      have h := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hxy
      rw [hx, hy] at h
      exact Subtype.ext h
  have hmain : Multipliable (fun p : HeightSpectrum K => localEulerFactor (K := K) p) :=
    multipliable_localEulerFactor K
  have hss : ∀ a ∈ primeDivsSpectrum K q, localEulerFactor (K := K) a ≠ 0 :=
    fun a _ => inv_ne_zero (one_sub_q_ne_zero K a)
  have hiff : ∀ p : HeightSpectrum K,
      (p.asIdeal ∈ primeDivs K q) ↔ (p ∈ primeDivsSpectrum K q) :=
    fun p => (mem_primeDivsSpectrum (K := K)).symm
  change NumberField.dedekindZeta K 2 * ∏ p ∈ primeDivs K q,
      (1 - ((Ideal.absNorm p : ℂ) ^ 2)⁻¹)
    = ∏' p : HeightSpectrum K,
        if p.asIdeal ∈ primeDivs K q then 1 else localEulerFactor (K := K) p
  simp only [hiff]
  rw [hmain.tsum_congr_cofinite₀ (s := primeDivsSpectrum K q) hss (fun a ha => by simp [ha])]
  rw [← dedekindZeta_two_eulerProduct_global K]
  have hgprod : ∏ i ∈ primeDivsSpectrum K q,
      (if i ∈ primeDivsSpectrum K q then 1 else localEulerFactor (K := K) i) = 1 :=
    Finset.prod_eq_one fun i hi => by simp [hi]
  rw [hgprod, hprod, one_div, inv_inv]

/-- 上一条的显式形式：右端直接写成「去掉 `q` 的素因子」的 `finprod`。 -/
theorem dedekindZeta_two_mul_prod_primeDivs_explicit (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    NumberField.dedekindZeta K 2
        * ∏ p ∈ primeDivs K q, (1 - ((Ideal.absNorm p : ℂ) ^ 2)⁻¹)
      = ∏' p : HeightSpectrum K,
          if p.asIdeal ∈ primeDivs K q then 1 else localEulerFactor (K := K) p :=
  dedekindZeta_two_mul_prod_primeDivs K q hq

/-! ## 三、复数 / 实数的转换引理 -/

/-- `idealTerm` 的实部就是 `1/(N𝔞)²`。 -/
theorem idealTerm_eq_ofReal (I : Ideal (𝓞 K)) :
    idealTerm (K := K) I = ((1 / (Ideal.absNorm I : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [idealTerm]
  push_cast
  ring

/-- `idealTerm` 的实部。 -/
theorem idealTerm_re (I : Ideal (𝓞 K)) :
    (idealTerm (K := K) I).re = 1 / (Ideal.absNorm I : ℝ) ^ 2 := by
  rw [idealTerm_eq_ofReal, Complex.ofReal_re]

/-- `eulerFactor K q` 作为实数的复强制转换等于素因子上的乘积。 -/
theorem eulerFactor_eq_ofReal (q : Ideal (𝓞 K)) :
    ((eulerFactor K q : ℝ) : ℂ)
      = ∏ p ∈ primeDivs K q, (1 - ((Ideal.absNorm p : ℂ) ^ 2)⁻¹) := by
  rw [eulerFactor]
  rw [show ((∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2) : ℝ) : ℂ)
        = algebraMap ℝ ℂ (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2))
      from rfl]
  rw [map_prod]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  push_cast
  ring

/-- `restrictedEulerProduct` 的实部就是 `ζ_K(2)·∏_{𝔭|𝔮}(1 − 1/(N𝔭)²)`。 -/
theorem restrictedEulerProduct_re (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    (restrictedEulerProduct K q).re = zetaTwo K * eulerFactor K q := by
  rw [← dedekindZeta_two_mul_prod_primeDivs K q hq]
  rw [← eulerFactor_eq_ofReal, Complex.mul_re]
  simp [zetaTwo]

/-! ## 四、互素理想上的和 -/

/-- 「与 `q` 互素」的整理想集合（零理想不算）。 -/
def coprimeIdealSet (q : Ideal (𝓞 K)) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ ⊥ ∧ ∀ p ∈ primeDivs K q, ¬ (p ∣ I)}

/-- 只在「与 `q` 互素」的理想上取 `idealTerm`，其余取 `0`。 -/
noncomputable def coprimeIdealTerm (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) : ℂ :=
  (coprimeIdealSet K q).indicator (fun I => idealTerm (K := K) I) I

/-- **互素理想上的 `tsum`**：`∑'_{(𝔞,𝔮)=1} 1/(N𝔞)²` 等于「去掉 `q` 的素因子」的 Euler 乘积。

证明对 `Finset (HeightSpectrum K)` 做 Tannery 极限：支撑在 `S \ Sq` 里的理想之和
由有限 Euler 乘积 `∏_{𝔭∈S\Sq} L_𝔭` 给出；`S → ∞` 时左边趋于互素理想之和，
右边趋于受限 `finprod`。极限唯一即得。 -/
theorem tsum_coprimeIdealTerm (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) :
    (∑' I : coprimeIdealSet K q, idealTerm (K := K) I.1) = restrictedEulerProduct K q := by
  classical
  -- 一、Tannery：支撑在 `S \ Sq` 里的理想之和趋向互素理想之和
  have hconv : ∀ I : Ideal (𝓞 K),
      Tendsto (fun S : Finset (HeightSpectrum K) =>
        (supportSet K (S \ primeDivsSpectrum K q)).indicator
          (fun J => idealTerm (K := K) J) I) atTop (𝓝 (coprimeIdealTerm K q I)) := by
    intro I
    by_cases hI : I ∈ coprimeIdealSet K q
    · have hIne : I ≠ ⊥ := hI.1
      have hcop : ∀ p ∈ primeDivs K q, ¬ (p ∣ I) := hI.2
      have hfin : {v : HeightSpectrum K | v.asIdeal ∣ I}.Finite :=
        Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using hIne)
      have hev : (fun _ : Finset (HeightSpectrum K) => idealTerm (K := K) I) =ᶠ[atTop]
          (fun S : Finset (HeightSpectrum K) =>
            (supportSet K (S \ primeDivsSpectrum K q)).indicator
              (fun J => idealTerm (K := K) J) I) := by
        refine Filter.eventually_atTop.mpr ⟨hfin.toFinset, fun S hS => ?_⟩
        have hmem : I ∈ supportSet K (S \ primeDivsSpectrum K q) := by
          refine ⟨hIne, fun v hv => ?_⟩
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · exact hS (hfin.mem_toFinset.mpr hv)
          · intro hvSq
            exact hcop v.asIdeal ((mem_primeDivsSpectrum (K := K)).mp hvSq) hv
        exact (Set.indicator_of_mem hmem _).symm
      rw [show coprimeIdealTerm K q I = idealTerm (K := K) I from
        Set.indicator_of_mem hI _]
      exact Tendsto.congr' hev tendsto_const_nhds
    · have hev : (fun _ : Finset (HeightSpectrum K) => (0 : ℂ)) =ᶠ[atTop]
          (fun S : Finset (HeightSpectrum K) =>
            (supportSet K (S \ primeDivsSpectrum K q)).indicator
              (fun J => idealTerm (K := K) J) I) := by
        refine Eventually.of_forall fun S => ?_
        have hnot : I ∉ supportSet K (S \ primeDivsSpectrum K q) := by
          intro hm
          by_cases hbot : I = ⊥
          · exact hm.1 hbot
          · have hnotcop : ¬ (∀ p ∈ primeDivs K q, ¬ (p ∣ I)) := by
              intro h; exact hI ⟨hbot, h⟩
            push Not at hnotcop
            obtain ⟨p, hp, hpdvd⟩ := hnotcop
            have hqSq : IsDedekindDomain.HeightOneSpectrum.ofPrime
                (UniqueFactorizationMonoid.prime_of_factor p
                  (Multiset.mem_toFinset.mp (by simpa [primeDivs] using hp)))
                ∈ primeDivsSpectrum K q := by
              rw [primeDivsSpectrum]
              exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
            have hdvd : (IsDedekindDomain.HeightOneSpectrum.ofPrime
                (UniqueFactorizationMonoid.prime_of_factor p
                  (Multiset.mem_toFinset.mp (by simpa [primeDivs] using hp)))).asIdeal ∣ I := by
              simpa using hpdvd
            exact (Finset.mem_sdiff.mp (hm.2 _ hdvd)).2 hqSq
        exact (Set.indicator_of_notMem hnot _).symm
      rw [show coprimeIdealTerm K q I = 0 from Set.indicator_of_notMem hI _]
      exact Tendsto.congr' hev tendsto_const_nhds
  have hbound : ∀ᶠ S in (atTop : Filter (Finset (HeightSpectrum K))),
      ∀ I : Ideal (𝓞 K),
        ‖(supportSet K (S \ primeDivsSpectrum K q)).indicator
          (fun J => idealTerm (K := K) J) I‖ ≤ ‖idealTerm (K := K) I‖ :=
    Eventually.of_forall fun S I => by
      by_cases h : I ∈ supportSet K (S \ primeDivsSpectrum K q)
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact norm_nonneg _
  have hT := tendsto_tsum_of_dominated_convergence
    (𝓕 := (atTop : Filter (Finset (HeightSpectrum K))))
    (f := fun S I => (supportSet K (S \ primeDivsSpectrum K q)).indicator
      (fun J => idealTerm (K := K) J) I)
    (g := fun I => coprimeIdealTerm K q I)
    (bound := fun I => ‖idealTerm (K := K) I‖)
    (summable_idealTerm_norm K) hconv hbound
  -- 二、极限值 `∑' I, coprimeIdealTerm K q I` 化成乘积
  have hsum_eq : ∀ S : Finset (HeightSpectrum K),
      ∑' I : Ideal (𝓞 K),
        (supportSet K (S \ primeDivsSpectrum K q)).indicator
          (fun J => idealTerm (K := K) J) I
        = ∏ p ∈ S \ primeDivsSpectrum K q, localEulerFactor (K := K) p := by
    intro S
    rw [← tsum_subtype (supportSet K (S \ primeDivsSpectrum K q))
      (fun I : Ideal (𝓞 K) => idealTerm (K := K) I)]
    exact finite_eulerProduct K (S \ primeDivsSpectrum K q)
  have hT' : Tendsto (fun S : Finset (HeightSpectrum K) =>
      ∏ p ∈ S \ primeDivsSpectrum K q, localEulerFactor (K := K) p)
      atTop (𝓝 (∑' I : Ideal (𝓞 K), coprimeIdealTerm K q I)) :=
    Tendsto.congr' (Eventually.of_forall hsum_eq) hT
  -- 三、同一个序列也趋向受限 finprod
  have hmain : Multipliable (fun p : HeightSpectrum K => localEulerFactor (K := K) p) :=
    multipliable_localEulerFactor K
  have hHasG : HasProd (fun p : HeightSpectrum K => restrictedLocalFactor K q p)
      (restrictedEulerProduct K q) := by
    have hc := HasProd.congr_cofinite₀
      (f := fun p : HeightSpectrum K => localEulerFactor (K := K) p)
      (g := fun p : HeightSpectrum K => restrictedLocalFactor K q p)
      hmain.hasProd
      (s := primeDivsSpectrum K q)
      (fun a _ => inv_ne_zero (one_sub_q_ne_zero K a))
      (fun a ha => by
        have hq' : a.asIdeal ∉ primeDivs K q :=
          fun h => ha ((mem_primeDivsSpectrum (K := K)).mpr h)
        simp [restrictedLocalFactor, hq'])
    have hmult : Multipliable (fun p : HeightSpectrum K => restrictedLocalFactor K q p) :=
      ⟨_, hc⟩
    exact hmult.hasProd
  have hTend : Tendsto (fun S : Finset (HeightSpectrum K) =>
      ∏ p ∈ (S \ primeDivsSpectrum K q) ∪ primeDivsSpectrum K q,
        restrictedLocalFactor K q p)
      atTop (𝓝 (restrictedEulerProduct K q)) := by
    have h := hHasG
    rw [HasProd, SummationFilter.unconditional] at h
    refine h.comp ?_
    refine Filter.tendsto_atTop_finset_of_monotone ?_ ?_
    · intro S S' hSS' x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      rintro (⟨hx, hxq⟩ | hxq)
      · exact Or.inl ⟨hSS' hx, hxq⟩
      · exact Or.inr hxq
    · intro x
      exact ⟨{x}, by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        tauto⟩
  have hprod_eq : ∀ S : Finset (HeightSpectrum K),
      ∏ p ∈ (S \ primeDivsSpectrum K q) ∪ primeDivsSpectrum K q,
        restrictedLocalFactor K q p
        = ∏ p ∈ S \ primeDivsSpectrum K q, localEulerFactor (K := K) p := by
    intro S
    rw [Finset.prod_union_eq_left]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp' : p ∉ primeDivsSpectrum K q := (Finset.mem_sdiff.mp hp).2
      have hp_asIdeal : p.asIdeal ∉ primeDivs K q :=
        fun h => hp' ((mem_primeDivsSpectrum (K := K)).mpr h)
      simp [restrictedLocalFactor, hp_asIdeal]
    · intro a ha _
      simp [restrictedLocalFactor, (mem_primeDivsSpectrum (K := K)).mp ha]
  have hTend' : Tendsto (fun S : Finset (HeightSpectrum K) =>
      ∏ p ∈ S \ primeDivsSpectrum K q, localEulerFactor (K := K) p)
      atTop (𝓝 (restrictedEulerProduct K q)) :=
    Tendsto.congr' (Eventually.of_forall hprod_eq) hTend
  -- 四、极限唯一
  rw [tsum_subtype (coprimeIdealSet K q) (fun I : Ideal (𝓞 K) => idealTerm (K := K) I)]
  exact tendsto_nhds_unique hT' hTend'

/-- 定理 `tsum_coprimeIdealTerm` 的显式形式（右端展开成 `finprod`）。 -/
theorem tsum_coprimeIdealTerm_explicit (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    (∑' I : coprimeIdealSet K q, idealTerm (K := K) I.1)
      = ∏' p : HeightSpectrum K,
          if p.asIdeal ∈ primeDivs K q then 1 else localEulerFactor (K := K) p :=
  tsum_coprimeIdealTerm K q hq

/-! ## 五、模块 G 的 Euler 乘积：把 `HqCoprimeSq` 的截断和接到极限上 -/

/-- 「与 `q` 互素」且范数不超过 `T` 的整理想集合。 -/
noncomputable def coprimeIdealsUpTo (q : Ideal (𝓞 K)) (T : ℕ) : Finset (Ideal (𝓞 K)) :=
  (idealsUpTo K T).filter (fun I => ∀ p ∈ primeDivs K q, ¬ (p ∣ I))

theorem mem_coprimeIdealsUpTo {q : Ideal (𝓞 K)} {T : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ coprimeIdealsUpTo K q T ↔
      I ∈ idealsUpTo K T ∧ ∀ p ∈ primeDivs K q, ¬ (p ∣ I) := by
  classical
  unfold coprimeIdealsUpTo
  exact Finset.mem_filter

/-- 截断和 `HqCoprimeSq` 就是这个集合上的求和（定义展开）。 -/
theorem HqCoprimeSq_eq_sum_coprimeIdealsUpTo (q : Ideal (𝓞 K)) (T : ℕ) :
    HqCoprimeSq K q T
      = ∑ I ∈ coprimeIdealsUpTo K q T, 1 / (Ideal.absNorm I : ℝ) ^ 2 := rfl

/-- 截断版本的复数和：只在 `coprimeIdealsUpTo K q T` 上取 `idealTerm`。 -/
noncomputable def coprimeIdealTermStep (q : Ideal (𝓞 K)) (T : ℕ) (I : Ideal (𝓞 K)) : ℂ :=
  if I ∈ coprimeIdealsUpTo K q T then idealTerm (K := K) I else 0

/-- **`ModuleGOn.eulerProduct` 的证明**（论文第 676–683 行）：

```
lim_{T→∞} Σ_{N𝔞≤T,(𝔞,𝔮)=1} 1/(N𝔞)² = ζ_K(2)·∏_{𝔭|𝔮}(1 − 1/(N𝔭)²)。
```

用 Tannery 定理：对固定理想 `𝔞`，`coprimeIdealTermStep q T 𝔞` 最终等于
`coprimeIdealTerm q 𝔞`；被 `‖idealTerm 𝔞‖` 控制，后者可和。故截断复数和收敛到
`∑' 𝔞, coprimeIdealTerm q 𝔞 = ∑'_{(𝔞,𝔮)=1} idealTerm 𝔞 = restrictedEulerProduct q`。
取实部，左边正是 `HqCoprimeSq K q T`，右边正是 `ζ_K(2)·∏(1 − 1/(N𝔭)²)`。 -/
theorem eulerProduct_coprime (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Tendsto (fun T : ℕ => HqCoprimeSq K q T) atTop (𝓝 (zetaTwo K * eulerFactor K q)) := by
  classical
  have hconv : ∀ I : Ideal (𝓞 K),
      Tendsto (fun T : ℕ => coprimeIdealTermStep K q T I) atTop (𝓝 (coprimeIdealTerm K q I)) := by
    intro I
    by_cases hI : I ∈ coprimeIdealSet K q
    · have hev : (fun _ : ℕ => idealTerm (K := K) I) =ᶠ[atTop]
          (fun T : ℕ => coprimeIdealTermStep K q T I) := by
        refine Filter.eventually_atTop.mpr ⟨Ideal.absNorm I, fun T hT => ?_⟩
        have hmem : I ∈ coprimeIdealsUpTo K q T :=
          (mem_coprimeIdealsUpTo (K := K)).mpr
            ⟨(mem_idealsUpTo K).mpr ⟨hI.1, hT⟩, hI.2⟩
        simp [coprimeIdealTermStep, hmem]
      rw [show coprimeIdealTerm K q I = idealTerm (K := K) I from
        Set.indicator_of_mem hI _]
      exact Tendsto.congr' hev tendsto_const_nhds
    · have hzero : ∀ T : ℕ, coprimeIdealTermStep K q T I = 0 := by
        intro T
        have hnotmem : I ∉ coprimeIdealsUpTo K q T := by
          intro hm
          obtain ⟨hIU, hcop⟩ := (mem_coprimeIdealsUpTo (K := K)).mp hm
          by_cases hbot : I = ⊥
          · have hbot0 : I = 0 := by rw [hbot]; exact Ideal.zero_eq_bot.symm
            exact ((mem_idealsUpTo K).mp hIU).1 hbot0
          · exact hI ⟨hbot, hcop⟩
        simp [coprimeIdealTermStep, hnotmem]
      rw [show coprimeIdealTerm K q I = 0 from Set.indicator_of_notMem hI _]
      simp only [hzero]
      exact tendsto_const_nhds
  have hbound : ∀ᶠ T : ℕ in atTop,
      ∀ I : Ideal (𝓞 K), ‖coprimeIdealTermStep K q T I‖ ≤ ‖idealTerm (K := K) I‖ :=
    Eventually.of_forall fun T I => by
      by_cases h : I ∈ coprimeIdealsUpTo K q T
      · rw [coprimeIdealTermStep, if_pos h]
      · rw [coprimeIdealTermStep, if_neg h, norm_zero]
        exact norm_nonneg _
  have hT := tendsto_tsum_of_dominated_convergence
    (𝓕 := (atTop : Filter ℕ))
    (f := fun T I => coprimeIdealTermStep K q T I)
    (g := fun I => coprimeIdealTerm K q I)
    (bound := fun I => ‖idealTerm (K := K) I‖)
    (summable_idealTerm_norm K) hconv hbound
  have hre : Tendsto (fun T : ℕ => (∑' I : Ideal (𝓞 K), coprimeIdealTermStep K q T I).re)
      atTop (𝓝 ((∑' I : Ideal (𝓞 K), coprimeIdealTerm K q I).re)) :=
    (Complex.continuous_re.tendsto _).comp hT
  have hsum_re : ∀ T : ℕ,
      (∑' I : Ideal (𝓞 K), coprimeIdealTermStep K q T I).re = HqCoprimeSq K q T := by
    intro T
    rw [tsum_eq_sum (s := coprimeIdealsUpTo K q T)
      (f := fun I : Ideal (𝓞 K) => coprimeIdealTermStep K q T I)
      (fun I hI => by simp [coprimeIdealTermStep, hI])]
    rw [Complex.re_sum]
    rw [show (∑ I ∈ coprimeIdealsUpTo K q T, (coprimeIdealTermStep K q T I).re)
          = ∑ I ∈ coprimeIdealsUpTo K q T, 1 / (Ideal.absNorm I : ℝ) ^ 2 from by
        refine Finset.sum_congr rfl fun I hI => ?_
        simp [coprimeIdealTermStep, hI, idealTerm_re]]
    rw [← HqCoprimeSq_eq_sum_coprimeIdealsUpTo K q T]
  have hval : (∑' I : Ideal (𝓞 K), coprimeIdealTerm K q I) = restrictedEulerProduct K q := by
    rw [show (∑' I : Ideal (𝓞 K), coprimeIdealTerm K q I)
          = ∑' I : coprimeIdealSet K q, idealTerm (K := K) I.1 from
        (tsum_subtype (coprimeIdealSet K q) (fun I : Ideal (𝓞 K) => idealTerm (K := K) I)).symm]
    exact tsum_coprimeIdealTerm K q hq
  rw [hval, restrictedEulerProduct_re K q hq] at hre
  exact Tendsto.congr' (Eventually.of_forall hsum_re) hre

/-! ## 六、`ModuleGOn` 的缺口补齐 -/

/-- **模块 G 的结构不再有缺口**：`ModuleGOn` 的唯一字段由 `eulerProduct_coprime` 填上。 -/
def moduleGOn (K : Type*) [Field K] [NumberField K] : ModuleGOn K where
  eulerProduct := fun q hq => eulerProduct_coprime K q hq

/-- **模块 G 的尾和界（无条件版）**：对非零整理想 `𝔮` 和 `X ≥ 1`，

```
|Σ_{N𝔞≤X,(𝔞,𝔮)=1} 1/(N𝔞)² − ζ_K(2)·∏_{𝔭|𝔮}(1−1/(N𝔭)²)| ≤ C/X。
```

直接调用 `ModuleGD.lean` 的 `ModuleGOn.tail_bound`，不再有 `ModuleGOn.eulerProduct` 缺口。 -/
theorem tail_bound_uncond :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
      |HqCoprimeSqR K q X - zetaTwo K * eulerFactor K q| ≤ C / X :=
  ModuleGOn.tail_bound K (moduleGOn K)

/-! ## 七、公理审计：没有 `sorryAx`，没有自定义公理 -/

#print axioms primeDivsSpectrum
#print axioms mem_primeDivsSpectrum
#print axioms restrictedLocalFactor
#print axioms restrictedEulerProduct
#print axioms dedekindZeta_two_mul_prod_primeDivs
#print axioms dedekindZeta_two_mul_prod_primeDivs_explicit
#print axioms idealTerm_re
#print axioms eulerFactor_eq_ofReal
#print axioms restrictedEulerProduct_re
#print axioms tsum_coprimeIdealTerm
#print axioms tsum_coprimeIdealTerm_explicit
#print axioms coprimeIdealsUpTo
#print axioms HqCoprimeSq_eq_sum_coprimeIdealsUpTo
#print axioms eulerProduct_coprime
#print axioms moduleGOn
#print axioms tail_bound_uncond

/-! ## 八、接口速查（`#check` 打印真实陈述） -/

#check @dedekindZeta_two_mul_prod_primeDivs
#check @dedekindZeta_two_mul_prod_primeDivs_explicit
#check @tsum_coprimeIdealTerm
#check @tsum_coprimeIdealTerm_explicit
#check @eulerProduct_coprime
#check @moduleGOn
#check @tail_bound_uncond

end RayClassHeckeMoment

set_option maxHeartbeats 1000000



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、射线类索引与逐类主部 `u_C(T)` -/

/-- **理想所在的射线类（可失败版）**。

与 `pinnedWStd` 内部完全相同的判据：非零且与 `𝔮` 互素时给出 `some` 类，
否则给出 `none`。用 `Option` 包一层，是为了让「按类分组」在 `Finset` 上
写成对 `Option` 的等值判断。 -/
noncomputable def rayClassOfIdealStdOpt (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) :
    Option (rayClassGroupStd K q) := by
  classical
  exact if h : ∃ (hI : I ≠ 0), IsCoprimeTo K q
      (((toFractionalIdealUnit K I hI) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    then some (rayClassOfIdealStd K q I h.choose h.choose_spec) else none

/-- **`pinnedWStd` 就是「射线类上的特征求值」**：
互素时取 `χ(I 的类)`，否则取 `0`。 -/
theorem pinnedWStd_eq_rayClassOfIdealStdOpt (q : Ideal (𝓞 K)) (χ : RayCharStd K q)
    (I : Ideal (𝓞 K)) :
    pinnedWStd K q χ I =
      (match rayClassOfIdealStdOpt K q I with
        | some C => (χ C : ℂ)
        | none => 0) := by
  classical
  unfold pinnedWStd rayClassOfIdealStdOpt
  split <;> rfl

/-- **逐类截断调和和** `u_C(T) = Σ_{N𝔞≤T, 𝔞 的类 = C} 1/N𝔞`。

和取遍 `idealsUpTo K T`（范数不超过 `T` 的非零整理想）；类等于 `C` 的理想
才计入。零理想已经被 `idealsUpTo` 排除，非互素理想没有射线类、不计入。 -/
noncomputable def uStd (q : Ideal (𝓞 K)) (T : ℕ) (C : rayClassGroupStd K q) : ℝ := by
  classical
  exact ∑ I ∈ idealsUpTo K T,
    if rayClassOfIdealStdOpt K q I = some C then 1 / (Ideal.absNorm I : ℝ) else 0

/-- **射线类全体组成的有限集**（`𝔮 ≠ 0` 时 `Cl_𝔮` 有限，见
`finite_rayClassGroupStd_of_ne_bot`）。

用 `Finset` 而不是 `Fintype` 参数，是为了让定理陈述不暴露类型类实例。 -/
noncomputable def classesStdOf (q : Ideal (𝓞 K))
    (h : Finite (rayClassGroupStd K q)) : Finset (rayClassGroupStd K q) := by
  classical
  haveI : Finite (rayClassGroupStd K q) := h
  exact @Finset.univ (rayClassGroupStd K q) (Fintype.ofFinite (rayClassGroupStd K q))

/-- **射线类全体**（`𝔮 ≠ 0` 版）。 -/
noncomputable def classesStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finset (rayClassGroupStd K q) :=
  classesStdOf K q (finite_rayClassGroupStd_of_ne_bot K q hq)

/-- **`RayCharStd` 的 `Fintype` 实例**：群有限时特征群有限
（由 `RebuildStd.instFiniteRayCharStd` 提升到 `Fintype`）。

写成全局实例而不是每个证明里的 `haveI`：本文件多次把
`diagonalization_generic`、`sum_erase_one`、`card_monoidHom_units_eq`
这些泛型零件用在 `RayCharStd` 上，它们要求 `Fintype (G →* ℂˣ)`；
`RayCharStd` 是 abbrev，局部实例在函数空间的类型类搜索里不稳定。 -/
noncomputable instance instFintypeRayCharStd (q : Ideal (𝓞 K))
    [Finite (rayClassGroupStd K q)] : Fintype (RayCharStd K q) :=
  Fintype.ofFinite (RayCharStd K q)

/-- **每个元素都属于 `classesStd`**（`classesStd` 就是全体射线类）。 -/
theorem mem_classesStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (C : rayClassGroupStd K q) :
    C ∈ classesStd K q hq := by
  classical
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  unfold classesStd classesStdOf
  exact @Finset.mem_univ (rayClassGroupStd K q)
    (Fintype.ofFinite (rayClassGroupStd K q)) C

/-- **按类的指示函数**：`I` 的射线类等于 `C` 时取 `1`，否则取 `0`。

写成具名定义（而不是在定理陈述里直接写 `if`），是为了让陈述里不出现
`DecidableEq (Cl_𝔮)` 类型类参数。 -/
noncomputable def classIndicator (q : Ideal (𝓞 K)) (C : rayClassGroupStd K q) :
    Ideal (𝓞 K) → ℂ := by
  classical
  exact fun I => if rayClassOfIdealStdOpt K q I = some C then 1 else 0

/-- 辅助：`Option` 上「落在 `some C` 的指示函数」对 `C` 求和，等于对 `Option` 分情况。 -/
theorem sum_ite_option_some {G : Type*} [Fintype G] [DecidableEq G]
    {M : Type*} [AddCommMonoid M] (x : Option G) (f : G → M) :
    ∑ C : G, (if x = some C then f C else 0)
      = (match x with | some C => f C | none => 0) := by
  classical
  cases x with
  | none =>
      simp
  | some C₀ =>
      rw [Finset.sum_eq_single C₀]
      · simp
      · intro C _ hC
        have hne : (some C₀ : Option G) ≠ some C := by
          intro h
          exact hC (Option.some.inj h).symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ C₀) h

/-- 单位圆上的特征在类上的求值可以拆成「按类分组」的和：

```
pinnedWStd q χ I = Σ_C χ(C) · [I 的类 = C]
```
这正是「把 `P_χ(T)` 按射线类归并」所需要的那一步。 -/
theorem pinnedWStd_eq_sum_ite (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (χ : RayCharStd K q)
    (I : Ideal (𝓞 K)) :
    pinnedWStd K q χ I = ∑ C ∈ classesStd K q hq,
      (χ C : ℂ) * classIndicator K q C I := by
  classical
  rw [pinnedWStd_eq_rayClassOfIdealStdOpt]
  cases hx : rayClassOfIdealStdOpt K q I with
  | none =>
      have hzero : ∑ C ∈ classesStd K q hq, (χ C : ℂ) * classIndicator K q C I = 0 := by
        refine Finset.sum_eq_zero (fun C _ => ?_)
        simp [classIndicator, hx]
      rw [hzero]
  | some C₀ =>
      have hsingle : ∑ C ∈ classesStd K q hq, (χ C : ℂ) * classIndicator K q C I
          = (χ C₀ : ℂ) := by
        rw [Finset.sum_eq_single C₀]
        · simp [classIndicator, hx]
        · intro C _ hC
          have hne : rayClassOfIdealStdOpt K q I ≠ some C := by
            rw [hx]
            intro h
            exact hC (Option.some.inj h).symm
          simp [classIndicator, hne]
        · intro h
          exact absurd (mem_classesStd K q hq C₀) h
      rw [hsingle]

/-- **逐类指示函数的复数化和就是逐类调和和**。 -/
theorem sum_classIndicator_eq_uStd (q : Ideal (𝓞 K)) (T : ℕ)
    (C : rayClassGroupStd K q) :
    ∑ I ∈ idealsUpTo K T, classIndicator K q C I / (Ideal.absNorm I : ℂ)
      = (uStd K q T C : ℂ) := by
  classical
  rw [uStd, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  simp only [classIndicator]
  split_ifs with h
  · push_cast
    ring
  · simp

/-- **`P_χ(T) = Σ_C χ(C)·u_C(T)`**（在标准射线类群上）。

把截断特征和按射线类归并。左边是论文的 `P_χ(T) = Σ_{N𝔞≤T} χ(𝔞)/N𝔞`，
右边是逐类调和和 `u_C(T)` 的特征变换。 -/
theorem Pchi_eq_sum_uStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (χ : RayCharStd K q) (T : ℕ) :
    Pchi K (pinnedWStd K q χ) T
      = ∑ C ∈ classesStd K q hq, (χ C : ℂ) * (uStd K q T C : ℂ) := by
  classical
  have hstep : ∀ I ∈ idealsUpTo K T,
      pinnedWStd K q χ I / (Ideal.absNorm I : ℂ)
        = ∑ C ∈ classesStd K q hq,
            (χ C : ℂ) * (classIndicator K q C I / (Ideal.absNorm I : ℂ)) := by
    intro I _
    rw [pinnedWStd_eq_sum_ite K q hq χ I, Finset.sum_div]
    exact Finset.sum_congr rfl (fun C _ => by ring)
  rw [Pchi, Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  calc ∑ I ∈ idealsUpTo K T, (χ C : ℂ) * (classIndicator K q C I / (Ideal.absNorm I : ℂ))
      = (χ C : ℂ) * ∑ I ∈ idealsUpTo K T,
          classIndicator K q C I / (Ideal.absNorm I : ℂ) := by
        rw [Finset.mul_sum]
    _ = (χ C : ℂ) * (uStd K q T C : ℂ) := by
        rw [sum_classIndicator_eq_uStd K q T C]

/-! ## 二、`I_1` 的对角化与 `S_K` 的对角化

这一节只用泛型零件：`diagonalization_generic`（任意有限交换群）、
`sum_char_mul_conj_eq`、`sum_erase_one`、`card_monoidHom_units_eq`、
`I1_delta_cancels`、`J2_main_term_cancels`。已经 `#check` 确认它们都不依赖
`rayClassGroupCorrect`。 -/

/-- **`I_1` 对角化的抽象版**（`G` 是任意有限交换群，所有实例作为参数传入）。

这是论文式 (5.1) 的纯群论内容：由泛型件 `diagonalization_generic` 得全特征和

```
Σ_χ P_χ(Y)·conj P_χ(X) = |Ĝ|·Σ_C u_C(Y)·u_C(X)，
```

再减去主特征 `χ = 1` 的贡献 `(Σ_C u_C(Y))(Σ_C u_C(X))`。 -/
theorem I1_diagonalized_abstract {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (s : Finset (G →* ℂˣ)) (hs : s = Finset.univ.erase 1)
    (cs : Finset G) (hcs : cs = Finset.univ)
    (PX PY : (G →* ℂˣ) → ℂ) (uX uY : G → ℝ)
    (hPX : ∀ χ, PX χ = ∑ C ∈ cs, ((uX C : ℝ) : ℂ) * (χ C : ℂ))
    (hPY : ∀ χ, PY χ = ∑ C ∈ cs, ((uY C : ℝ) : ℂ) * (χ C : ℂ)) :
    (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re
      = (Nat.card G : ℝ) * (∑ C ∈ cs, uY C * uX C)
        - (∑ C ∈ cs, uY C) * (∑ C ∈ cs, uX C) := by
  classical
  rw [hcs] at hPX hPY ⊢
  -- 全特征和
  have hcast1 : (∑ a : G, ((uY a : ℝ) : ℂ) * (starRingEnd ℂ) ((uX a : ℝ) : ℂ))
      = (((∑ a, uY a * uX a : ℝ)) : ℂ) := by
    have hterm : ∀ a : G,
        ((uY a : ℝ) : ℂ) * (starRingEnd ℂ) ((uX a : ℝ) : ℂ)
          = (((uY a * uX a : ℝ)) : ℂ) := by
      intro a
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Complex.ofReal_sum]
  have hfull_re : (∑ χ : G →* ℂˣ, PY χ * (starRingEnd ℂ) (PX χ)).re
      = (Nat.card G : ℝ) * (∑ C, uY C * uX C) := by
    have hdiag := diagonalization_generic
      (fun C : G => ((uX C : ℝ) : ℂ)) (fun C : G => ((uY C : ℝ) : ℂ))
    have heq : (∑ χ : G →* ℂˣ, PY χ * (starRingEnd ℂ) (PX χ))
        = ∑ χ : G →* ℂˣ,
            (∑ a, ((uY a : ℝ) : ℂ) * (χ a : ℂ))
              * (starRingEnd ℂ) (∑ b, ((uX b : ℝ) : ℂ) * (χ b : ℂ)) := by
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [hPY χ, hPX χ]
    rw [heq, hdiag, card_monoidHom_units_eq, hcast1,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← Nat.card_eq_fintype_card]
  -- 主特征 `χ = 1` 的贡献
  have h1_re : (PY (1 : G →* ℂˣ) * (starRingEnd ℂ) (PX (1 : G →* ℂˣ))).re
      = (∑ C, uY C) * (∑ C, uX C) := by
    rw [hPY 1, hPX 1]
    simp only [MonoidHom.one_apply, Units.val_one, mul_one]
    have hY : (∑ a : G, ((uY a : ℝ) : ℂ)) = (((∑ a, uY a : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum]
    have hX : (∑ a : G, ((uX a : ℝ) : ℂ)) = (((∑ a, uX a : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum]
    rw [hY, hX, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- 非主特征和 = 全特征和 − 主特征项
  have hnon : ∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)
      = (∑ χ : G →* ℂˣ, PY χ * (starRingEnd ℂ) (PX χ))
        - PY (1 : G →* ℂˣ) * (starRingEnd ℂ) (PX (1 : G →* ℂˣ)) := by
    rw [hs]
    exact sum_erase_one _
  rw [hnon, Complex.sub_re, hfull_re, h1_re]

/-- **`I_1` 的对角化**（论文式 (5.1)，标准射线类群版）。

把 `P_χ(T) = Σ_C χ(C)u_C(T)` 代进 `I1_diagonalized_abstract`：
泛型件的 `G` 取 `Cl_𝔮`，类集取 `classesStd`，逐类调和和取 `uStd`。 -/
theorem I1_diagonalized_std (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (X Y : ℕ) :
    (∑ χ ∈ nonPrincipalCharsStd K q hq,
        Pchi K (pinnedWStd K q χ) Y
          * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) X)).re
      = (rayClassNumberStd K q : ℝ)
          * (∑ C ∈ classesStd K q hq, uStd K q Y C * uStd K q X C)
        - (∑ C ∈ classesStd K q hq, uStd K q Y C)
          * (∑ C ∈ classesStd K q hq, uStd K q X C) := by
  classical
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite (rayClassGroupStd K q)
  haveI : DecidableEq (rayClassGroupStd K q) := Classical.decEq _
  haveI : Fintype (rayClassGroupStd K q →* ℂˣ) := instFintypeRayCharStd K q
  haveI : DecidableEq (rayClassGroupStd K q →* ℂˣ) := Classical.decEq _
  have hs : nonPrincipalCharsStd K q hq
      = @Finset.erase (rayClassGroupStd K q →* ℂˣ)
          (Classical.decEq (rayClassGroupStd K q →* ℂˣ))
          (@Finset.univ (rayClassGroupStd K q →* ℂˣ) (instFintypeRayCharStd K q)) 1 := by
    ext χ
    simp [mem_nonPrincipalCharsStd]
  have hcs : classesStd K q hq
      = (@Finset.univ (rayClassGroupStd K q)
          (Fintype.ofFinite (rayClassGroupStd K q))) := by
    ext C
    simp [mem_classesStd]
  have hPX : ∀ χ : RayCharStd K q, Pchi K (pinnedWStd K q χ) X
      = ∑ C ∈ classesStd K q hq, ((uStd K q X C : ℝ) : ℂ) * (χ C : ℂ) := by
    intro χ
    rw [Pchi_eq_sum_uStd K q hq χ X]
    exact Finset.sum_congr rfl (fun C _ => mul_comm _ _)
  have hPY : ∀ χ : RayCharStd K q, Pchi K (pinnedWStd K q χ) Y
      = ∑ C ∈ classesStd K q hq, ((uStd K q Y C : ℝ) : ℂ) * (χ C : ℂ) := by
    intro χ
    rw [Pchi_eq_sum_uStd K q hq χ Y]
    exact Finset.sum_congr rfl (fun C _ => mul_comm _ _)
  have hmain := @I1_diagonalized_abstract (rayClassGroupStd K q)
    (instCommGroupRayClassGroupStd K q)
    (Fintype.ofFinite (rayClassGroupStd K q))
    (Classical.decEq (rayClassGroupStd K q))
    (instFintypeRayCharStd K q)
    (Classical.decEq (rayClassGroupStd K q →* ℂˣ))
    (nonPrincipalCharsStd K q hq) hs (classesStd K q hq) hcs
    (fun χ => Pchi K (pinnedWStd K q χ) X)
    (fun χ => Pchi K (pinnedWStd K q χ) Y)
    (fun C => uStd K q X C) (fun C => uStd K q Y C) hPX hPY
  exact hmain

/-- **`S_K` 对角化的抽象版**（`G` 是任意有限交换群，所有实例作为参数传入）。

若每个特征值可写成 `L(χ) = Σ_C ℓ_C·χ(C)`（即逐类极限存在时的特征变换），
则由特征正交性，

```
Σ_{χ≠1} |L(χ)|² = |G|·Σ_C |ℓ_C|² − |Σ_C ℓ_C|²。
```

这是论文 §5 把 `S_K` 对角化的纯群论内容：全特征和的 `|Ĝ|` 项减去主特征项。 -/
theorem SK_diagonalization_abstract {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (s : Finset (G →* ℂˣ)) (hs : s = Finset.univ.erase 1)
    (cs : Finset G) (hcs : cs = Finset.univ)
    (L : (G →* ℂˣ) → ℂ) (ℓ : G → ℂ)
    (hL : ∀ χ, L χ = ∑ C ∈ cs, ℓ C * (χ C : ℂ)) :
    ∑ χ ∈ s, ‖L χ‖ ^ 2
      = (Nat.card G : ℝ) * (∑ C ∈ cs, ‖ℓ C‖ ^ 2) - ‖∑ C ∈ cs, ℓ C‖ ^ 2 := by
  classical
  rw [hcs] at hL ⊢
  -- 全特征和
  have hfull : (∑ χ : G →* ℂˣ, ‖L χ‖ ^ 2)
      = (Nat.card G : ℝ) * (∑ C, ‖ℓ C‖ ^ 2) := by
    have hnorm : ∀ C : G, ℓ C * (starRingEnd ℂ) (ℓ C)
        = (((‖ℓ C‖ ^ 2 : ℝ)) : ℂ) := by
      intro C
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum : (∑ C : G, ℓ C * (starRingEnd ℂ) (ℓ C))
        = (((∑ C, ‖ℓ C‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun C _ => hnorm C)
    have hcomplex : (∑ χ : G →* ℂˣ, L χ * (starRingEnd ℂ) (L χ))
        = (((Nat.card G : ℝ)) : ℂ) * (((∑ C, ‖ℓ C‖ ^ 2 : ℝ)) : ℂ) := by
      have heq : (∑ χ : G →* ℂˣ, L χ * (starRingEnd ℂ) (L χ))
          = ∑ χ : G →* ℂˣ,
              (∑ C, (ℓ C : ℂ) * (χ C : ℂ))
                * (starRingEnd ℂ) (∑ C, (ℓ C : ℂ) * (χ C : ℂ)) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [hL χ]
      rw [heq, diagonalization_generic
        (fun C : G => (ℓ C : ℂ)) (fun C : G => (ℓ C : ℂ)),
        card_monoidHom_units_eq, hsum, ← Nat.card_eq_fintype_card,
        ← Complex.ofReal_natCast]
    calc (∑ χ : G →* ℂˣ, ‖L χ‖ ^ 2)
        = (∑ χ : G →* ℂˣ, L χ * (starRingEnd ℂ) (L χ)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [← Complex.normSq_eq_norm_sq, normSq_eq_re_mul_conj]
      _ = (Nat.card G : ℝ) * (∑ C, ‖ℓ C‖ ^ 2) := by
          rw [hcomplex, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- 主特征项的贡献
  have h1 : ‖L (1 : G →* ℂˣ)‖ ^ 2 = ‖∑ C, ℓ C‖ ^ 2 := by
    rw [hL 1]
    simp only [MonoidHom.one_apply, Units.val_one, mul_one]
  -- 非主特征和 = 全特征和 − 主特征项
  have hnon : ∑ χ ∈ s, ‖L χ‖ ^ 2
      = (∑ χ : G →* ℂˣ, ‖L χ‖ ^ 2) - ‖L (1 : G →* ℂˣ)‖ ^ 2 := by
    rw [hs]
    have h := Finset.sum_erase_add (Finset.univ : Finset (G →* ℂˣ))
      (fun χ => ‖L χ‖ ^ 2) (Finset.mem_univ (1 : G →* ℂˣ))
    rw [← h]
    ring
  rw [hnon, hfull, h1]

/-- **`S_K` 的对角化**（标准射线类群版）。

以「逐类极限 `ℓ_C` 存在」为显式前提（`hL`：`L_K(1,χ) = Σ_C ℓ_C·χ(C)`，
它由 `P_χ(T) → Σ_C χ(C)u_C(T)` 与 `u_C(T) → ℓ_C` 的有限和极限得到），
得到论文的二次矩公式

```
Σ_{χ≠1} |L_K(1,χ)|² = h_𝔮·Σ_C |ℓ_C|² − |Σ_C ℓ_C|²。
```

`h_𝔮` 是 `rayClassNumberStd K q = |Cl_𝔮|`；由 `CardDual.card_monoidHom_units_eq`
（特征群与群同阶）它等于 `|Ĝ_𝔮|`。 -/
theorem SKStd_diagonalization (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (ℓ : rayClassGroupStd K q → ℂ)
    (hL : ∀ χ : RayCharStd K q, LK K (pinnedWStd K q χ)
      = ∑ C ∈ classesStd K q hq, ℓ C * (χ C : ℂ)) :
    ∑ χ ∈ nonPrincipalCharsStd K q hq, ‖LK K (pinnedWStd K q χ)‖ ^ 2
      = (rayClassNumberStd K q : ℝ) * (∑ C ∈ classesStd K q hq, ‖ℓ C‖ ^ 2)
        - ‖∑ C ∈ classesStd K q hq, ℓ C‖ ^ 2 := by
  classical
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite (rayClassGroupStd K q)
  haveI : DecidableEq (rayClassGroupStd K q) := Classical.decEq _
  haveI : Fintype (rayClassGroupStd K q →* ℂˣ) := instFintypeRayCharStd K q
  haveI : DecidableEq (rayClassGroupStd K q →* ℂˣ) := Classical.decEq _
  have hs : nonPrincipalCharsStd K q hq
      = @Finset.erase (rayClassGroupStd K q →* ℂˣ)
          (Classical.decEq (rayClassGroupStd K q →* ℂˣ))
          (@Finset.univ (rayClassGroupStd K q →* ℂˣ) (instFintypeRayCharStd K q)) 1 := by
    ext χ
    simp [mem_nonPrincipalCharsStd]
  have hcs : classesStd K q hq
      = (@Finset.univ (rayClassGroupStd K q)
          (Fintype.ofFinite (rayClassGroupStd K q))) := by
    ext C
    simp [mem_classesStd]
  have hmain := @SK_diagonalization_abstract (rayClassGroupStd K q)
    (instCommGroupRayClassGroupStd K q)
    (Fintype.ofFinite (rayClassGroupStd K q))
    (Classical.decEq (rayClassGroupStd K q))
    (instFintypeRayCharStd K q)
    (Classical.decEq (rayClassGroupStd K q →* ℂˣ))
    (nonPrincipalCharsStd K q hq) hs (classesStd K q hq) hcs
    (fun χ => LK K (pinnedWStd K q χ)) ℓ hL
  exact hmain
/-- **`I_1` 的 `δ` 抵消**（论文式 (5.3)–(5.5)，标准射线类群版）。

代入 `u_C(Y) = u_C(X) + δ + e_C`（`δ = c_𝔮·log(Y/X)` 与类无关），
由泛型件 `I1_delta_cancels`，`δ` 项严格抵消：

```
I1 = h_𝔮·Σ_C u_C(X)² − (Σ_C u_C(X))²
       + (h_𝔮·Σ_C u_C(X)e_C − (Σ_C u_C(X))(Σ_C e_C))。
``` -/
theorem I1_reduced_to_diagonal_std (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (X Y : ℕ)
    (δ : ℝ) (e : rayClassGroupStd K q → ℝ)
    (huY : ∀ C, uStd K q Y C = uStd K q X C + δ + e C) :
    (∑ χ ∈ nonPrincipalCharsStd K q hq,
        Pchi K (pinnedWStd K q χ) Y
          * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) X)).re
      = (rayClassNumberStd K q : ℝ)
          * (∑ C ∈ classesStd K q hq, uStd K q X C ^ 2)
        - (∑ C ∈ classesStd K q hq, uStd K q X C) ^ 2
        + ((rayClassNumberStd K q : ℝ)
            * (∑ C ∈ classesStd K q hq, uStd K q X C * e C)
          - (∑ C ∈ classesStd K q hq, uStd K q X C)
            * (∑ C ∈ classesStd K q hq, e C)) := by
  classical
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite (rayClassGroupStd K q)
  haveI : DecidableEq (rayClassGroupStd K q) := Classical.decEq _
  have huniv : classesStd K q hq = Finset.univ :=
    Finset.eq_univ_of_forall (fun C => mem_classesStd K q hq C)
  have hcard : ((classesStd K q hq).card : ℝ) = (rayClassNumberStd K q : ℝ) := by
    rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  rw [I1_diagonalized_std K q hq X Y]
  have hdelta := I1_delta_cancels (classesStd K q hq)
    (uStd K q X) (uStd K q Y) e δ (fun C _ => huY C)
  rw [hcard] at hdelta
  rw [show (∑ C ∈ classesStd K q hq, uStd K q Y C * uStd K q X C)
      = ∑ C ∈ classesStd K q hq, uStd K q X C * uStd K q Y C from
    Finset.sum_congr rfl (fun C _ => mul_comm _ _)]
  rw [show (∑ C ∈ classesStd K q hq, uStd K q Y C) * (∑ C ∈ classesStd K q hq, uStd K q X C)
      = (∑ C ∈ classesStd K q hq, uStd K q X C) * (∑ C ∈ classesStd K q hq, uStd K q Y C) by
    ring]
  exact hdelta

/-- **`J_2` 的主项严格抵消**（论文第 581–586 行，标准射线类群版）。

由泛型件 `J2_main_term_cancels` 直接代入 `s = classesStd`。 -/
theorem J2_main_term_cancels_std (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (w M D : rayClassGroupStd K q → ℝ) (c : ℝ) (hM : ∀ C, M C = c + D C) :
    (rayClassNumberStd K q : ℝ) * (∑ C ∈ classesStd K q hq, w C * M C)
        - (∑ C ∈ classesStd K q hq, w C) * (∑ C ∈ classesStd K q hq, M C)
      = (rayClassNumberStd K q : ℝ) * (∑ C ∈ classesStd K q hq, w C * D C)
        - (∑ C ∈ classesStd K q hq, w C) * (∑ C ∈ classesStd K q hq, D C) := by
  classical
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite (rayClassGroupStd K q)
  haveI : DecidableEq (rayClassGroupStd K q) := Classical.decEq _
  have huniv : classesStd K q hq = Finset.univ :=
    Finset.eq_univ_of_forall (fun C => mem_classesStd K q hq C)
  have hcard : ((classesStd K q hq).card : ℝ) = (rayClassNumberStd K q : ℝ) := by
    rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have h := J2_main_term_cancels (classesStd K q hq) w M D c (fun C _ => hM C)
  rw [hcard] at h
  exact h

/-! ## 三、`SKStd` 的双截断四项分解

这一节只调用泛型零件 `double_truncation`、`I2_bound`、`I3_bound`、`I4_bound`，
它们对指标类型 `ι` 完全抽象，与射线类群的具体定义无关。 -/

/-- **`SKStd` 的双截断四项分解**。

取两个截断点 `X`、`Y`（论文里 `X = Q/(8B_K)`、`Y = Q(log Q)^4`），对每个非主特征
把 `L_K(1,χ)` 和它的共轭分别按截断点 `Y`、`X` 拆成

```
L χ = P_χ(Y) + R_χ(Y)，    conj L χ = conj P_χ(X) + conj R_χ(X)，
```

其中 `R_χ(T) = L_K(1,χ) − P_χ(T)` 是 `LKDefinition` 里的定义。则由泛型件
`double_truncation`（纯代数恒等式）得

```
S_K = I_1 + I_2 + I_3 + I_4，
I_1 = Σ_{χ≠1} P_χ(Y)conj P_χ(X)，I_2 = Σ_{χ≠1} P_χ(Y)conj R_χ(X)，
I_3 = Σ_{χ≠1} R_χ(Y)conj P_χ(X)，I_4 = Σ_{χ≠1} R_χ(Y)conj R_χ(X)。
``` -/
theorem SKStd_four_terms (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (X Y : ℕ) :
    ∃ I1 I2 I3 I4 : ℝ,
      SKStd K q = I1 + I2 + I3 + I4 ∧
      I1 = (∑ χ ∈ nonPrincipalCharsStd K q hq,
              Pchi K (pinnedWStd K q χ) Y
                * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) X)).re ∧
      I2 = (∑ χ ∈ nonPrincipalCharsStd K q hq,
              Pchi K (pinnedWStd K q χ) Y
                * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) X)).re ∧
      I3 = (∑ χ ∈ nonPrincipalCharsStd K q hq,
              Rchi K (pinnedWStd K q χ) Y
                * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) X)).re ∧
      I4 = (∑ χ ∈ nonPrincipalCharsStd K q hq,
              Rchi K (pinnedWStd K q χ) Y
                * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) X)).re := by
  classical
  set s : Finset (RayCharStd K q) := nonPrincipalCharsStd K q hq with hs
  -- 两条双截断分解假设
  have hY : ∀ χ ∈ s, LK K (pinnedWStd K q χ)
      = Pchi K (pinnedWStd K q χ) Y + Rchi K (pinnedWStd K q χ) Y :=
    fun χ _ => LK_eq_Pchi_add_Rchi K (pinnedWStd K q χ) Y
  have hXc : ∀ χ ∈ s, (starRingEnd ℂ) (LK K (pinnedWStd K q χ))
      = (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) X)
        + (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) X) := by
    intro χ _
    rw [LK_eq_Pchi_add_Rchi, map_add]
  -- `‖z‖² = normSq z`
  have hsq : SKStd K q = ∑ χ ∈ s, Complex.normSq (LK K (pinnedWStd K q χ)) := by
    rw [hs, SKStd_eq_sum K q hq]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    exact (Complex.normSq_eq_norm_sq (LK K (pinnedWStd K q χ))).symm
  refine ⟨_, _, _, _, ?_, rfl, rfl, rfl, rfl⟩
  rw [hsq]
  exact double_truncation s (fun χ => LK K (pinnedWStd K q χ))
    (fun χ => Pchi K (pinnedWStd K q χ) X)
    (fun χ => Pchi K (pinnedWStd K q χ) Y)
    (fun χ => Rchi K (pinnedWStd K q χ) X)
    (fun χ => Rchi K (pinnedWStd K q χ) Y) hY hXc

/-- **三项尾项界**（接到泛型件 `I2_bound`/`I3_bound`/`I4_bound`）。

在 `SKStd_four_terms` 的分解上，若 `P`、`R` 有逐点界 `‖P‖ ≤ HP`、`‖R‖ ≤ HX`、
`‖R'‖ ≤ HR`，则三条尾项满足

```
|I_2| ≤ HP·HX·h_𝔮，|I_3| ≤ HP·HR·h_𝔮，|I_4| ≤ HR·HX·h_𝔮。
```

这里 `h_𝔮` 用非主特征集的基数（`= NAT.card Cl_𝔮 − 1`，见 `CardDual`）。 -/
theorem SKStd_four_terms_bounds (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (X Y : ℕ)
    (HP HR : ℝ) (hHP : 0 ≤ HP) (hHR : 0 ≤ HR)
    (hPX : ∀ χ ∈ nonPrincipalCharsStd K q hq,
      ‖Pchi K (pinnedWStd K q χ) X‖ ≤ HP)
    (hPY : ∀ χ ∈ nonPrincipalCharsStd K q hq,
      ‖Pchi K (pinnedWStd K q χ) Y‖ ≤ HP)
    (hRX : ∀ χ ∈ nonPrincipalCharsStd K q hq,
      ‖Rchi K (pinnedWStd K q χ) X‖ ≤ HR)
    (hRY : ∀ χ ∈ nonPrincipalCharsStd K q hq,
      ‖Rchi K (pinnedWStd K q χ) Y‖ ≤ HR) :
    ∃ I1 I2 I3 I4 : ℝ,
      SKStd K q = I1 + I2 + I3 + I4 ∧
      |I2| ≤ HP * HR * ((nonPrincipalCharsStd K q hq).card : ℝ) ∧
      |I3| ≤ HP * HR * ((nonPrincipalCharsStd K q hq).card : ℝ) ∧
      |I4| ≤ HR * HR * ((nonPrincipalCharsStd K q hq).card : ℝ) := by
  classical
  obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := SKStd_four_terms K q hq X Y
  refine ⟨I1, I2, I3, I4, hS, ?_, ?_, ?_⟩
  · -- `I_2`：实部的绝对值不超过模长，再用泛型件 `I2_bound`
    rw [h2]
    calc |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            Pchi K (pinnedWStd K q χ) Y
              * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) X)).re|
        ≤ ‖∑ χ ∈ nonPrincipalCharsStd K q hq,
            Pchi K (pinnedWStd K q χ) Y
              * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) X)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ HP * HR * ((nonPrincipalCharsStd K q hq).card : ℝ) :=
          I2_bound _ _ _ HP HR hHP hHR hPY hRX
  · -- `I_3`：对调 `P` 和 `R`，用泛型件 `I3_bound`
    rw [h3]
    calc |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            Rchi K (pinnedWStd K q χ) Y
              * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) X)).re|
        ≤ ‖∑ χ ∈ nonPrincipalCharsStd K q hq,
            Rchi K (pinnedWStd K q χ) Y
              * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) X)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ HP * HR * ((nonPrincipalCharsStd K q hq).card : ℝ) :=
          I3_bound _ _ _ HP HR hHP hHR hPX hRY
  · -- `I_4`：两个因子都是尾项，用泛型件 `I4_bound`
    rw [h4]
    calc |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            Rchi K (pinnedWStd K q χ) Y
              * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) X)).re|
        ≤ ‖∑ χ ∈ nonPrincipalCharsStd K q hq,
            Rchi K (pinnedWStd K q χ) Y
              * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) X)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ HR * HR * ((nonPrincipalCharsStd K q hq).card : ℝ) :=
          I4_bound _ _ _ HR HR hHR hHR hRY hRX
/-! ## 四、把 `S_K` 的对角化接到逐类极限上

`SKStd_diagonalization` 的前提 `hL` 是「`L_K(1,χ) = Σ_C ℓ_C·χ(C)`」。
这一节把它从「逐类截断调和和 `u_C(T)` 收敛到 `ℓ_C`」推出来：

```
P_χ(T) = Σ_C χ(C)·u_C(T)  →  Σ_C χ(C)·ℓ_C，
```

再由 `LK` 的极限唯一性得到 `L_K(1,χ) = Σ_C χ(C)·ℓ_C`。 -/

/-- **由逐类极限得到 `L_K(1,χ)` 的逐类展开**。

若每个射线类的截断调和和收敛，`u_C(T) → ℓ_C`（`hconv`），则由 `P_χ` 的按类分组
`P_χ(T) = Σ_C χ(C)u_C(T)` 和有限和的极限，`P_χ(T)` 收敛到 `Σ_C χ(C)ℓ_C`；
而 `LK` 就是 `P_χ` 的极限，所以 `L_K(1,χ) = Σ_C χ(C)ℓ_C`。 -/
theorem LK_eq_sum_classLimit_of_tendsto (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (ℓ : rayClassGroupStd K q → ℂ)
    (hconv : ∀ C : rayClassGroupStd K q,
      Tendsto (fun T : ℕ => (uStd K q T C : ℂ)) atTop (nhds (ℓ C))) :
    ∀ χ : RayCharStd K q, LK K (pinnedWStd K q χ)
      = ∑ C ∈ classesStd K q hq, ℓ C * (χ C : ℂ) := by
  classical
  intro χ
  -- 每个类上的项 `χ(C)·u_C(T)` 收敛到 `χ(C)·ℓ_C`
  have hterm : ∀ C : rayClassGroupStd K q,
      Tendsto (fun T : ℕ => (χ C : ℂ) * (uStd K q T C : ℂ)) atTop
        (nhds ((χ C : ℂ) * ℓ C)) :=
    fun C => tendsto_const_nhds.mul (hconv C)
  -- 有限和收敛到有限和的极限
  have hsumt : Tendsto (fun T : ℕ =>
      ∑ C ∈ classesStd K q hq, (χ C : ℂ) * (uStd K q T C : ℂ)) atTop
      (nhds (∑ C ∈ classesStd K q hq, (χ C : ℂ) * ℓ C)) :=
    tendsto_finsetSum (classesStd K q hq) (fun C _ => hterm C)
  -- 用 `P_χ` 的按类分组把 `P_χ(T)` 换成按类的和
  have htend : Tendsto (fun T : ℕ => Pchi K (pinnedWStd K q χ) T) atTop
      (nhds (∑ C ∈ classesStd K q hq, (χ C : ℂ) * ℓ C)) := by
    simpa only [Pchi_eq_sum_uStd K q hq χ] using hsumt
  -- 极限唯一性：`LK` 就是这个极限
  have hEx : ∃ L : ℂ,
      Tendsto (fun T : ℕ => Pchi K (pinnedWStd K q χ) T) atTop (nhds L) :=
    ⟨_, htend⟩
  have hLK := LK_spec K (pinnedWStd K q χ) hEx
  have huniq : LK K (pinnedWStd K q χ)
      = ∑ C ∈ classesStd K q hq, (χ C : ℂ) * ℓ C :=
    tendsto_nhds_unique hLK htend
  rw [huniq]
  exact Finset.sum_congr rfl (fun C _ => mul_comm _ _)

/-- **`S_K` 的对角化（完整版）**，以逐类极限为唯一前提。

由 `LK_eq_sum_classLimit_of_tendsto` 得到 `hL`，再接 `SKStd_diagonalization`：

```
Σ_{χ≠1} |L_K(1,χ)|² = h_𝔮·Σ_C |ℓ_C|² − |Σ_C ℓ_C|²。
```

这正是论文把 `S_K` 化成「逐类极限的对角项 + 主特征项」的那一步。
唯一的分析前提 `hconv`（每个射线类的狄利克雷级数在 `s = 1` 收敛）不在本文件的
证明范围内，这里把它写成显式假设。 -/
theorem SKStd_diagonalization_of_tendsto (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (ℓ : rayClassGroupStd K q → ℂ)
    (hconv : ∀ C : rayClassGroupStd K q,
      Tendsto (fun T : ℕ => (uStd K q T C : ℂ)) atTop (nhds (ℓ C))) :
    ∑ χ ∈ nonPrincipalCharsStd K q hq, ‖LK K (pinnedWStd K q χ)‖ ^ 2
      = (rayClassNumberStd K q : ℝ) * (∑ C ∈ classesStd K q hq, ‖ℓ C‖ ^ 2)
        - ‖∑ C ∈ classesStd K q hq, ℓ C‖ ^ 2 :=
  SKStd_diagonalization K q hq ℓ
    (LK_eq_sum_classLimit_of_tendsto K q hq ℓ hconv)

/-! ## 五、公理审计

预期只出现 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`。
**不应出现 `sorryAx`**——本文件没有用任何 `sorry` / `admit` / 自定义公理。 -/

#print axioms mem_classesStd
#print axioms pinnedWStd_eq_rayClassOfIdealStdOpt
#print axioms pinnedWStd_eq_sum_ite
#print axioms Pchi_eq_sum_uStd
#print axioms I1_diagonalized_abstract
#print axioms I1_diagonalized_std
#print axioms I1_reduced_to_diagonal_std
#print axioms J2_main_term_cancels_std
#print axioms SK_diagonalization_abstract
#print axioms SKStd_diagonalization
#print axioms LK_eq_sum_classLimit_of_tendsto
#print axioms SKStd_diagonalization_of_tendsto
#print axioms SKStd_four_terms
#print axioms SKStd_four_terms_bounds
end RayClassHeckeMoment

/-
# 模块 G 的互素 Euler 乘积（论文第 676–683 行）

这一部分补齐 `ModuleGD.lean` 里 `ModuleGOn.eulerProduct` 这个唯一缺口。论文这一段是

```
Σ_{(𝔞,𝔮)=1} 1/(N𝔞)² = ζ_K(2)·∏_{𝔭|𝔮}(1 − 1/(N𝔭)²)。
```

做法：

* 先用已有的全局 Euler 乘积 `dedekindZeta_two_eulerProduct_global`
  （见本文件前面的整体 Euler 乘积一节）在有限个素因子上「除掉」局部因子；
* 再用 `finite_eulerProduct` 把「与 `𝔮` 互素」的理想上的和写成有限 Euler 乘积的极限；
* 最后用 Tannery 定理把按范数截断的求和接到同一个极限上。

全程不含 `sorry` / `admit` / 自定义公理。
-/

set_option maxHeartbeats 1000000
