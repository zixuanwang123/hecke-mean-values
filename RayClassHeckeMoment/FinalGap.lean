import Mathlib.Analysis.Complex.ExponentialBounds
import RayClassHeckeMoment.Hest
import RayClassHeckeMoment.LKConvergence
import RayClassHeckeMoment.MCDict
import RayClassHeckeMoment.Measure
import RayClassHeckeMoment.ModuleE

/-! # `FinalGap`：定理 1.1 的最后一关（第 5 节数据包 `StdSection5Data`） -/

open Ideal NumberField
open scoped BigOperators ComplexConjugate

/-!
# 定理 1.1 的最后一关：`StdFinalGap`

本文件的目标是证明 `FinalEstimates.StdFinalGap K`，即构造第 5 节的数据包
`StdSection5Data K`，从而直接得到定理 1.1。

## 与论文的对应

论文第 490–672 行取两个截断点 `X = Q/(8B_K)`、`Y = Q(log Q)^4`。
本文件取 `X` 为论文的短截断点，而**把长截断点也取成 `X`**：
`StdSection5Data` 的四个函数 `PX/PY/RX/RY` 是任意的，因此允许 `PX = PY`、
`RX = RY`。此时三条尾项还是各自 `O(log Q)`，定理 1.1 的证明不需要论文里对 `Y`
的优化。这是本文件唯一偏离论文的地方，不改变任何数学结论。

## 主要步骤

1. **射线类数的规模** `h_𝔮 ≤ C_K·N𝔮`（`rayClassNumberStd_le`）；
2. **逐类和** `Σ_C u_C(T) = H_𝔮(T)`、`Σ_C u_C(T)² = S_𝔮(T)`（后者用引理 2.2 的
   短范数唯一性 `short_ideal_unique`）；
3. **`I_1` 的估计**：对角化 + 唯一性 + 模块 G 的尾和 + 引理 2.4 的平方误差；
4. **`I_2`/`I_3`/`I_4` 的估计**：把 `R_χ(X)` 写成逐类余项的 Fourier 变换，
   用特征正交性消去与类无关的主项；
5. 组装成 `StdSection5Data` 并调用 `theorem_1_1_of_finalGap`。
-/

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、基本正性与 `h_𝔮` 的规模 -/

/-- 非零理想的范数作为实数严格正。 -/
theorem absNorm_pos_real {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) : (0 : ℝ) < (Ideal.absNorm q : ℝ) := by
  exact_mod_cast absNorm_pos_of_ne_bot hq

/-- `w_𝔮 ≤ w_K`（虚二次域；`w_K` 用 `Units.torsionOrder` 表示）。 -/
theorem wq_le_torsionOrder [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) : wq K q ≤ NumberField.Units.torsionOrder K := by
  classical
  haveI hU : Finite (𝓞 K)ˣ := finite_units_imaginaryQuadratic (K := K) hfin
  haveI hunits : Finite ↥(unitsInK K) := by
    rw [unitsInK_eq_range]
    exact Finite.of_surjective
      (fun x : (𝓞 K)ˣ => (⟨unitsInKHom (K := K) x, ⟨x, rfl⟩⟩ :
        ↥(MonoidHom.range (unitsInKHom (K := K)))))
      (by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hy
        exact ⟨x, rfl⟩)
  haveI hesub : Finite ↥(ESub K q) :=
    Finite.of_injective (fun x : ↥(ESub K q) =>
      (⟨((x : ↥(KS K q)) : Kˣ), x.2⟩ : ↥(unitsInK K)))
      (by
        intro a b h
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun t : ↥(unitsInK K) => (t : Kˣ)) h)
  have hcard : Nat.card ↥(UqSub K q ⊓ ESub K q) ≤ Nat.card ↥(ESub K q) :=
    Nat.card_le_card_of_injective (fun x : ↥(UqSub K q ⊓ ESub K q) =>
      (⟨(x : ↥(KS K q)), x.2.2⟩ : ↥(ESub K q)))
      (by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun t : ↥(ESub K q) => (t : ↥(KS K q))) h)
  rw [natCard_UqSub_inf_ESub, natCard_ESub,
    natCard_unitsInK_eq_torsionOrder K hfin] at hcard
  exact hcard

/-- **射线类数的规模**：`h_𝔮 ≤ h_K·φ_K(𝔮) ≤ h_K·N𝔮`。 -/
theorem rayClassNumberStd_le [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    (rayClassNumberStd K q : ℝ) ≤ (classNumber K : ℝ) * (Ideal.absNorm q : ℝ) := by
  have hwpos : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos K
  have hcard := card_rayClassGroupStd_final K hfin q hq
  have h1 : rayClassNumberStd K q
      = classNumber K * eulerPhi K q * wq K q / NumberField.Units.torsionOrder K := hcard
  have hstep : classNumber K * eulerPhi K q * wq K q / NumberField.Units.torsionOrder K
      ≤ classNumber K * eulerPhi K q := by
    rw [Nat.div_le_iff_le_mul hwpos]
    have hle := wq_le_torsionOrder K hfin q
    have hmono : classNumber K * eulerPhi K q * wq K q
        ≤ classNumber K * eulerPhi K q * NumberField.Units.torsionOrder K :=
      Nat.mul_le_mul_left _ hle
    have hle2 : classNumber K * eulerPhi K q * NumberField.Units.torsionOrder K
        ≤ classNumber K * eulerPhi K q * NumberField.Units.torsionOrder K
          + NumberField.Units.torsionOrder K - 1 := by omega
    exact le_trans hmono hle2
  have h2 : ((classNumber K * eulerPhi K q : ℕ) : ℝ)
      ≤ (classNumber K : ℝ) * (Ideal.absNorm q : ℝ) := by
    have hphi : ((eulerPhi K q : ℕ) : ℝ) ≤ (Ideal.absNorm q : ℝ) := by
      exact_mod_cast eulerPhi_le_absNorm K q hq
    have hK : (0 : ℝ) ≤ (classNumber K : ℝ) := Nat.cast_nonneg _
    calc ((classNumber K * eulerPhi K q : ℕ) : ℝ)
        = (classNumber K : ℝ) * (eulerPhi K q : ℝ) := by push_cast; ring
      _ ≤ (classNumber K : ℝ) * (Ideal.absNorm q : ℝ) :=
          mul_le_mul_of_nonneg_left hphi hK
  calc (rayClassNumberStd K q : ℝ)
      = ((classNumber K * eulerPhi K q * wq K q
          / NumberField.Units.torsionOrder K : ℕ) : ℝ) := by rw [h1]
    _ ≤ ((classNumber K * eulerPhi K q : ℕ) : ℝ) := by exact_mod_cast hstep
    _ ≤ (classNumber K : ℝ) * (Ideal.absNorm q : ℝ) := h2

/-! ## 二、「与 `𝔮` 互素」的两种写法等价

`uStd`/`classOfIdealStd` 用的是 `IsCoprimeTo`（逐素位赋值），而模块 G、模块 D 的
现成结论（`HqCoprime`、`HqCoprimeSq`）用的是「`primeDivs` 中的素理想都不整除」。
本节证明这两种写法等价，后面的逐类和才能接到现成结论上。 -/

section PredicateBridge

/-- `primeDivs q` 中的素理想都整除 `q`。 -/
theorem primeDivs_dvd {q : Ideal (𝓞 K)} {p : Ideal (𝓞 K)}
    (hp : p ∈ primeDivs K q) : p ∣ q := by
  have hmem : p ∈ UniqueFactorizationMonoid.factors q := by
    have h : p ∈ (UniqueFactorizationMonoid.factors q).toFinset := by
      simpa only [primeDivs] using hp
    exact Multiset.mem_toFinset.mp h
  exact UniqueFactorizationMonoid.dvd_of_mem_factors hmem

/-- 整除 `q` 的素位所对应的素理想属于 `primeDivs q`。 -/
theorem mem_primeDivs_of_dvd {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∣ q) :
    v.asIdeal ∈ primeDivs K q := by
  have hprime := IsDedekindDomain.HeightOneSpectrum.prime v
  have hprod : q = ∏ p ∈ primeDivs K q, p ^ multIn K q p :=
    prod_primeDivs_pow_multIn (K := K) q hq
  have hv' : v.asIdeal ∣ ∏ p ∈ primeDivs K q, p ^ multIn K q p := hprod ▸ hv
  obtain ⟨p, hp, hpdvd⟩ := (Prime.dvd_finsetProd_iff hprime _).mp hv'
  have hpprime : Prime p := by
    have hmem : p ∈ UniqueFactorizationMonoid.factors q := by
      have h : p ∈ (UniqueFactorizationMonoid.factors q).toFinset := by
        simpa only [primeDivs] using hp
      exact Multiset.mem_toFinset.mp h
    exact UniqueFactorizationMonoid.prime_of_factor p hmem
  have hpdvdp : v.asIdeal ∣ p := hprime.dvd_of_dvd_pow hpdvd
  have hassoc : Associated v.asIdeal p := hprime.associated_of_dvd hpprime hpdvdp
  obtain ⟨u, hu⟩ := hassoc
  have hu1 : (u : Ideal (𝓞 K)) = ⊤ := isUnit_iff.mp u.isUnit
  rw [← hu, hu1, mul_top] at hp
  exact hp

/-- 理想的相伴就是相等（理想的单位群是平凡的：只有 `⊤` 是单位）。 -/
theorem ideal_associated_eq {I J : Ideal (𝓞 K)} (h : Associated I J) : I = J := by
  obtain ⟨u, hu⟩ := h
  have hu1 : (u : Ideal (𝓞 K)) = ⊤ := isUnit_iff.mp u.isUnit
  rw [← hu, hu1, mul_top]

/-- **两种互素写法等价**：`primeDivs` 的整除判据 ⟺ 逐素位 `IsCoprimeTo`。 -/
theorem primeDivs_not_dvd_iff_isCoprimeTo (q I : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hI : I ≠ 0) :
    (∀ p ∈ primeDivs K q, ¬ p ∣ I) ↔ IsCoprimeTo K q (unitToFrac I hI) := by
  constructor
  · intro hp v hv
    by_contra hc
    have hne : FractionalIdeal.count K v (unitToFrac I hI) ≠ 0 := hc
    rw [unitToFrac_eq, FractionalIdeal.count_coe K v hI] at hne
    have hcnt : (Associates.mk v.asIdeal).count (Associates.mk I).factors ≠ 0 := by
      intro h0
      exact hne (by simp [h0])
    have hvdvd : v.asIdeal ∣ I :=
      (Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hcnt
    exact hp v.asIdeal (mem_primeDivs_of_dvd K hq hv) hvdvd
  · intro hc p hpdiv hpI
    have hpp : Prime p := by
      have hp' : p ∈ UniqueFactorizationMonoid.factors q := by simpa [primeDivs] using hpdiv
      exact UniqueFactorizationMonoid.prime_of_factor p hp'
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      IsDedekindDomain.HeightOneSpectrum.mk p (isPrime_of_prime hpp)
        (by simpa [Ideal.zero_eq_bot] using hpp.ne_zero)
    have hv : v.asIdeal ∣ q := by simpa [v] using primeDivs_dvd (K := K) hpdiv
    have hcount0 : FractionalIdeal.count K v (unitToFrac I hI) = 0 := hc v hv
    have hcnt0 : (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0 := by
      have h := hcount0
      rw [unitToFrac_eq, FractionalIdeal.count_coe K v hI] at h
      exact_mod_cast h
    have hcnt : (Associates.mk v.asIdeal).count (Associates.mk I).factors ≠ 0 :=
      (Associates.count_ne_zero_iff_dvd hI v.irreducible).mpr (by simpa [v] using hpI)
    exact hcnt hcnt0

end PredicateBridge


/-! ## 三、逐类和：`Σ_C u_C(T) = H_𝔮(T)`

这一节把 `uStd`（按 `classOfIdealStd` 分组）与模块 G/D 里的 `HqCoprime`
（按 `primeDivs` 整除判据分组）对上。 -/

section SumBridge

/-- 理想没有射线类 ⟺ 它不与 `𝔮` 互素（非零理想）。 -/
theorem classOfIdealStd_eq_none_iff {q I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    classOfIdealStd K q I = none ↔ ¬ IsCoprimeTo K q (unitToFrac I hI) := by
  unfold classOfIdealStd
  by_cases h : ∃ (hI : I ≠ 0), IsCoprimeTo K q (↑(toFractionalIdealUnit K I hI))
  · rw [dif_pos h]
    have hcu : IsCoprimeTo K q (unitToFrac I hI) := by
      show IsCoprimeTo K q (↑(toFractionalIdealUnit K I hI))
      rw [toFractionalIdealUnit_eq_of_proof I hI h.choose]
      exact h.choose_spec
    constructor
    · intro hnone
      exact absurd hnone (Option.some_ne_none _)
    · intro hnc
      exact absurd hcu hnc
  · rw [dif_neg h]
    constructor
    · intro _ hc
      exact h ⟨hI, hc⟩
    · intro _; rfl

/-- 逐类调和和之和等于 `H_𝔮(T)`。 -/
theorem sum_uStd_eq_HqCoprime (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (T : ℕ) :
    (∑ C ∈ classesStd K q hq, uStd K q T C) = HqCoprime K q T := by
  classical
  haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI hfin : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  have hcs : classesStd K q hq = (Finset.univ : Finset (rayClassGroupStd K q)) :=
    Finset.eq_univ_of_forall (fun C => mem_classesStd K q hq C)
  -- 单个理想上的内层和：`Σ_C [类的类 = C]·x` 等于「有类 ? x : 0」
  have hstep : ∀ I ∈ idealsUpTo K T,
      (∑ C : rayClassGroupStd K q,
        (if rayClassOfIdealStdOpt K q I = some C then 1 / (Ideal.absNorm I : ℝ) else 0))
      = (if (∀ p ∈ primeDivs K q, ¬ p ∣ I) then 1 / (Ideal.absNorm I : ℝ) else 0) := by
    intro I hI
    have hI0 : I ≠ 0 := (mem_idealsUpTo K).mp hI |>.1
    have hsr : rayClassOfIdealStdOpt K q I = classOfIdealStd K q I := rfl
    rw [hsr, sum_ite_option_some]
    by_cases hp : ∀ p ∈ primeDivs K q, ¬ p ∣ I
    · rw [if_pos hp]
      have hc : IsCoprimeTo K q (unitToFrac I hI0) :=
        (primeDivs_not_dvd_iff_isCoprimeTo K q I hq hI0).mp hp
      have hsome : classOfIdealStd K q I ≠ none := by
        intro hn
        exact (classOfIdealStd_eq_none_iff K hI0).mp hn hc
      cases hcl : classOfIdealStd K q I with
      | none => exact absurd hcl hsome
      | some C => rfl
    · rw [if_neg hp]
      have hnc : ¬ IsCoprimeTo K q (unitToFrac I hI0) := fun hc =>
        hp ((primeDivs_not_dvd_iff_isCoprimeTo K q I hq hI0).mpr hc)
      have hnone : classOfIdealStd K q I = none := (classOfIdealStd_eq_none_iff K hI0).mpr hnc
      rw [hnone]
  calc (∑ C ∈ classesStd K q hq, uStd K q T C)
      = ∑ C : rayClassGroupStd K q, ∑ I ∈ idealsUpTo K T,
          (if rayClassOfIdealStdOpt K q I = some C then
            1 / (Ideal.absNorm I : ℝ) else 0) := by
        rw [hcs]
        rfl
    _ = ∑ I ∈ idealsUpTo K T, ∑ C : rayClassGroupStd K q,
          (if rayClassOfIdealStdOpt K q I = some C then
            1 / (Ideal.absNorm I : ℝ) else 0) := Finset.sum_comm
    _ = ∑ I ∈ idealsUpTo K T,
          (if (∀ p ∈ primeDivs K q, ¬ p ∣ I) then
            1 / (Ideal.absNorm I : ℝ) else 0) := Finset.sum_congr rfl hstep
    _ = HqCoprime K q T := by
        rw [HqCoprime, Finset.sum_filter]

/-- 范数恰为 `n`、且射线类为 `C` 的非零理想个数。 -/
noncomputable def classFiberCount (q : Ideal (𝓞 K)) (C : rayClassGroupStd K q) (n : ℕ) : ℕ :=
  ((normFiber K n).filter (fun I => classOfIdealStd K q I = some C)).card

/-- 逐类计数按范数分层：`M_C(N) = Σ_{k<N} c_C(k+1)`。 -/
theorem classCountStd_eq_sum_classFiberCount (q : Ideal (𝓞 K))
    (C : rayClassGroupStd K q) (N : ℕ) :
    classCountStd K q C N = ∑ k ∈ Finset.range N, classFiberCount K q C (k + 1) := by
  classical
  unfold classCountStd classFiberCount
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint
      (fun k => (normFiber K (k + 1)).filter (fun I => classOfIdealStd K q I = some C)) := by
    intro a ha b hb hab
    exact Finset.disjoint_left.mpr fun I hIa hIb =>
      Finset.disjoint_left.mp (pairwiseDisjoint_normFiber K N ha hb hab)
        (Finset.mem_filter.mp hIa).1 (Finset.mem_filter.mp hIb).1
  have hfilter : (idealsUpTo K N).filter (fun I => classOfIdealStd K q I = some C)
      = (Finset.range N).biUnion
          (fun k => (normFiber K (k + 1)).filter (fun I => classOfIdealStd K q I = some C)) := by
    rw [idealsUpTo_eq_biUnion K N]
    ext I
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, hk, hI⟩, hp⟩
      exact ⟨k, hk, hI, hp⟩
    · rintro ⟨k, hk, hI, hp⟩
      exact ⟨⟨k, hk, hI⟩, hp⟩
  rw [hfilter, Finset.card_biUnion hdisj]

/-- `u_C(T)` 按范数分层：`u_C(T) = Σ_{k<T} c_C(k+1)/(k+1)`。 -/
theorem uStd_eq_sum_classFiberCount (q : Ideal (𝓞 K)) (T : ℕ)
    (C : rayClassGroupStd K q) :
    uStd K q T C = ∑ k ∈ Finset.range T,
      (classFiberCount K q C (k + 1) : ℝ) * (1 / ((k : ℝ) + 1)) := by
  classical
  unfold classFiberCount
  change (∑ I ∈ idealsUpTo K T,
    (if classOfIdealStd K q I = some C then 1 / (Ideal.absNorm I : ℝ) else 0)) = _
  rw [idealsUpTo_eq_biUnion K T, Finset.sum_biUnion (pairwiseDisjoint_normFiber K T)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter]
  have hconst : ∀ I ∈ (normFiber K (k + 1)).filter (fun I => classOfIdealStd K q I = some C),
      1 / (Ideal.absNorm I : ℝ) = 1 / ((k : ℝ) + 1) := by
    intro I hI
    have hN : Ideal.absNorm I = k + 1 := (mem_normFiber K).mp (Finset.mem_filter.mp hI).1 |>.2
    rw [hN]; push_cast; ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- `u_C(T)` 就是计数序列 `c_C(k+1)` 的调和和。 -/
theorem uStd_eq_harmSum (q : Ideal (𝓞 K)) (T : ℕ) (C : rayClassGroupStd K q) :
    uStd K q T C = harmSum (fun k => (classFiberCount K q C (k + 1) : ℝ)) T := by
  rw [uStd_eq_sum_classFiberCount]
  unfold harmSum
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- 计数序列的部分和等于 `M_C(N)`。 -/
theorem partialCount_classFiberCount (q : Ideal (𝓞 K)) (C : rayClassGroupStd K q) (N : ℕ) :
    partialCount (fun k => (classFiberCount K q C (k + 1) : ℝ)) N =
      (classCountStd K q C N : ℝ) := by
  unfold partialCount
  rw [classCountStd_eq_sum_classFiberCount]
  push_cast
  rfl

end SumBridge

/-! ## 四、逐类 Abel 分部求和：`u_C(N) − u_C(X) = c_𝔮·log(N/X) + O_K(1/N𝔮)` -/

section ClassAbel

/-- **逐类 Abel 桥**（论文式 (class-harmonic-interval)）。

逐类计数误差 `|M_C(n) − c·n| ≤ K₀(√(n/Q)+1)` 给出

```
|u_C(N) − u_C(X) − c·log(N/X)| ≤ (K₀+|c|)·256·B/Q,      Q = N𝔮,
```

只需 `Q ≤ 16·B·X`（即 `X` 与 `Q` 同阶）。 -/
theorem uStd_abel_diff (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (hcount : ∀ (C : rayClassGroupStd K q) (N : ℕ), 1 ≤ N →
      ‖(classCountStd K q C N : ℂ) - (moduleEMainCoeff (K := K) q : ℂ) * (N : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / (Ideal.absNorm q : ℝ)) + 1))
    (B : ℝ) (hB : 1 ≤ B) {X N : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N)
    (hQX : (Ideal.absNorm q : ℝ) ≤ 16 * B * (X : ℝ))
    (C : rayClassGroupStd K q) :
    |uStd K q N C - uStd K q X C -
        moduleEMainCoeff (K := K) q * Real.log ((N : ℝ) / (X : ℝ))|
      ≤ (K₀ + |moduleEMainCoeff (K := K) q|) * (16 * (16 * B) / (Ideal.absNorm q : ℝ)) := by
  classical
  have hQ : (0 : ℝ) < (Ideal.absNorm q : ℝ) := absNorm_pos_real K hq
  have hB16 : (1 : ℝ) ≤ 16 * B := by linarith
  have hQpos : (0 : ℝ) < 16 * B := by linarith
  -- 计数误差的实形式
  have hE : ∀ n : ℕ, 1 ≤ n →
      |partialCount (fun k => (classFiberCount K q C (k + 1) : ℝ)) n
          - moduleEMainCoeff (K := K) q * (n : ℝ)|
        ≤ K₀ * (Real.sqrt ((n : ℝ) / (Ideal.absNorm q : ℝ)) + 1) := by
    intro n hn
    have h := hcount C n hn
    have hcast : ((classCountStd K q C n : ℂ) - (moduleEMainCoeff (K := K) q : ℂ) * (n : ℂ))
        = (((classCountStd K q C n : ℝ) - moduleEMainCoeff (K := K) q * (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
    rw [← partialCount_classFiberCount] at h
    exact h
  -- 对分段计数序列用 Abel 桥
  have hMQ : (Ideal.absNorm q : ℝ) ≤ (16 * B) * (X : ℝ) := by
    have hb : (16 : ℝ) * B * (X : ℝ) = ((16 * B) * (X : ℝ)) := by ring
    linarith [hQX]
  have h := abel_bridge (fun k => (classFiberCount K q C (k + 1) : ℝ))
    hQ hK₀ hB16 hE hX hXN hMQ
  -- 把 `harmSum` 换成 `uStd`
  have h1 : harmSum (fun k => (classFiberCount K q C (k + 1) : ℝ)) N = uStd K q N C :=
    (uStd_eq_harmSum K q N C).symm
  have h2 : harmSum (fun k => (classFiberCount K q C (k + 1) : ℝ)) X = uStd K q X C :=
    (uStd_eq_harmSum K q X C).symm
  rw [h1, h2] at h
  exact h

end ClassAbel

/-! ## 五、引理 2.2 的短范数唯一性（已证）

论文引理 2.2 第二段：设 `𝔞 ≠ 𝔟` 是同一条射线类中两个范数 ≤ `X` 的整理想，且
`8·B_K·X < N𝔮`。取 `𝔞 = (α)𝔟`（`α ≡ 1 (mod 𝔮)`），由 Minkowski 取非零短向量
`x ∈ 𝔟`，`|x|² ≤ B_K·N𝔟`。令 `z = (α−1)x`：则 `z ∈ 𝔮`、`z ≠ 0`，于是
`N𝔮 ≤ |N(z)| = |z|² ≤ 4B_K·X < N𝔮`，矛盾。

`short_ideal_unique` 把这条完整证出，`shortIdealUnique` 是它在
`ShortIdealUnique` 上的包装。用到的已有零件：`exists_short_vector_sq`、
`ray_uniqueness`、`exists_alpha_of_rayClass_eq`、
`classOfIdealStd_eq_iff_rayClassOfIdeal_eq`、
然后逐素位证明 `z ∈ 𝔮`。 -/

/-- **引理 2.2 第二段（短范数唯一性）**：同一条射线类中、且都与 `𝔮` 互素的两个整理想，
若范数都不超过 `X` 且 `8·B_K·X < N𝔮`，则它们相等。 -/
def ShortIdealUnique : Prop :=
  ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (X : ℕ), 1 ≤ X →
    8 * BConst K * (X : ℝ) < (Ideal.absNorm q : ℝ) →
      ∀ I ∈ idealsUpTo K X, ∀ J ∈ idealsUpTo K X,
        IsCoprimeTo K q (↑I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) →
        IsCoprimeTo K q (↑J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) →
        classOfIdealStd K q I = classOfIdealStd K q J → I = J

section ShortIdealUniqueProof

variable [IsTotallyComplex K]



/-- **引理 2.2 第二段（短范数唯一性）**。 -/
theorem short_ideal_unique (hfin : Module.finrank ℚ K = 2)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) {X : ℕ} (hX : 1 ≤ X)
    (hXQ : 8 * BConst K * (X : ℝ) < (Ideal.absNorm q : ℝ))
    {I J : Ideal (𝓞 K)} (hI : I ∈ idealsUpTo K X) (hJ : J ∈ idealsUpTo K X)
    (hcI : IsCoprimeTo K q (↑I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
    (hcJ : IsCoprimeTo K q (↑J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
    (hcls : classOfIdealStd K q I = classOfIdealStd K q J) : I = J := by
  classical
  -- 基本数据
  have hI0 : I ≠ 0 := (mem_idealsUpTo K).mp hI |>.1
  have hJ0 : J ≠ 0 := (mem_idealsUpTo K).mp hJ |>.1
  have hNI : Ideal.absNorm I ≤ X := (mem_idealsUpTo K).mp hI |>.2
  have hNJ : Ideal.absNorm J ≤ X := (mem_idealsUpTo K).mp hJ |>.2
  have hb : J ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using hJ0
  have hQpos : (0 : ℝ) < (Ideal.absNorm q : ℝ) := absNorm_pos_real K hq
  have hB1 : (1 : ℝ) ≤ BConst K := one_le_BConst K
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hJpos : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast absNorm_pos_of_ne_bot hb
  have hIpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) :=
    by exact_mod_cast absNorm_pos_of_ne_bot (by simpa [Ideal.zero_eq_bot] using hI0)
  -- 互素性换到 `unitToFrac`
  have hb' : IsCoprimeTo K q (unitToFrac J hb) := by
    rw [unitToFrac_eq]; exact hcJ
  -- 与 `J/P_𝔮` 的类相等
  have hold : rayClassOfIdeal K q I = rayClassOfIdeal K q J :=
    (classOfIdealStd_eq_iff_rayClassOfIdeal_eq q J hb hb' (a := I) hI0).mp hcls
  -- 第 1 步：`(I) = (α)(J)`，`α ≡ 1 (mod q)`
  obtain ⟨α, hα0, hα, hIeq⟩ := exists_alpha_of_rayClass_eq q J hb hI0 hold
  have hIeq' : ((I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α
          * ((J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [← coe_fracUnit I hI0, ← coe_fracUnit J hb, hIeq]
  -- 第 2 步：短向量
  obtain ⟨x, hxJ, hx0, hshort⟩ := exists_short_vector_sq K hfin J hb
  have hxK0 : ((x : 𝓞 K) : K) ≠ 0 := by
    intro h; exact hx0 (IsFractionRing.injective (𝓞 K) K (by simpa using h))
  -- `αx ∈ I` 且写成整元素 `y`
  have hxcoej : ((x : 𝓞 K) : K) ∈ ((J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨x, hxJ, rfl⟩
  have hαmem : α * ((x : 𝓞 K) : K)
      ∈ ((I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [hIeq']
    exact FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 K)) α) hxcoej
  obtain ⟨y, hyI, hy_eq⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp hαmem
  -- 第 3 步：`z = y − x = (α−1)x ∈ 𝓞 K`
  set z : 𝓞 K := y - x with hzdef
  have hzK : ((z : 𝓞 K) : K) = (α - 1) * ((x : 𝓞 K) : K) := by
    rw [hzdef]
    show ((y : 𝓞 K) : K) - ((x : 𝓞 K) : K) = (α - 1) * ((x : 𝓞 K) : K)
    rw [show ((y : 𝓞 K) : K) = algebraMap (𝓞 K) K y from rfl, hy_eq]
    ring
  have hzK' : ((z : 𝓞 K) : K) = α * ((x : 𝓞 K) : K) - ((x : 𝓞 K) : K) := by
    rw [hzK]; ring
  -- `z ∈ q`
  have hzq : z ∈ q := by
    rw [mem_ideal_iff_intValuation_le (K := K) q hq z]
    intro p hp
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K) p z]
    have hsplit : IsDedekindDomain.HeightOneSpectrum.valuation K p ((z : 𝓞 K) : K)
        = IsDedekindDomain.HeightOneSpectrum.valuation K p (α - 1)
          * IsDedekindDomain.HeightOneSpectrum.valuation K p ((x : 𝓞 K) : K) := by
      rw [hzK, Valuation.map_mul]
    rw [hsplit]
    have hxle : IsDedekindDomain.HeightOneSpectrum.valuation K p ((x : 𝓞 K) : K) ≤ 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one p x
    have hone := (hα p hp).2
    calc IsDedekindDomain.HeightOneSpectrum.valuation K p (α - 1)
          * IsDedekindDomain.HeightOneSpectrum.valuation K p ((x : 𝓞 K) : K)
        ≤ IsDedekindDomain.HeightOneSpectrum.valuation K p (α - 1) * 1 :=
          mul_le_mul_right hxle _
      _ = IsDedekindDomain.HeightOneSpectrum.valuation K p (α - 1) := mul_one _
      _ ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) := hone
  -- 无穷素位
  obtain ⟨w0, -⟩ := Fintype.card_eq_one_iff.mp (card_infinitePlace_eq_one K hfin)
  -- `z = 0` 的情形：直接得到 `I = J`
  by_cases hz0 : z = 0
  · -- `z = 0` 时 `(α−1)x = 0`，故 `α = 1`，于是 `(I) = (J)`
    have hα1 : α = 1 := by
      have h0 : (α - 1) * ((x : 𝓞 K) : K) = 0 := by
        rw [← hzK, hz0]
        rfl
      have h1 : α - 1 = 0 := (mul_eq_zero.mp h0).resolve_right hxK0
      linear_combination h1
    rw [hα1] at hIeq'
    rw [FractionalIdeal.spanSingleton_one, one_mul] at hIeq'
    exact FractionalIdeal.coeIdeal_injective hIeq'
  · -- 非零情形：三个范数界 + `ray_uniqueness`
    have hNz0 : (Algebra.norm ℚ) ((z : 𝓞 K) : K) ≠ 0 := by
      intro h0
      exact hz0 (IsFractionRing.injective (𝓞 K) K (Algebra.norm_eq_zero_iff.mp h0))
    -- `z ∈ q` 给出 `N q ∣ N z`
    have hlow : (Ideal.absNorm q : ℝ) ≤ ((|(Algebra.norm ℚ) ((z : 𝓞 K) : K)| : ℚ) : ℝ) := by
      have hdvd : ((Ideal.absNorm q : ℤ)) ∣ Algebra.norm ℤ z :=
        Ideal.absNorm_dvd_norm_of_mem (S := 𝓞 K) hzq
      have hnat : Ideal.absNorm q ∣ (Algebra.norm ℤ z).natAbs := by
        have h := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa using h
      have hNZ : Algebra.norm ℤ z ≠ 0 := by
        intro h0
        exact hNz0 (by
          have h := Algebra.norm_localization (R := ℤ) (S := 𝓞 K) (Rₘ := ℚ) (Sₘ := K)
            (nonZeroDivisors ℤ) z
          rw [h, h0]
          simp)
      have hle_nat : Ideal.absNorm q ≤ (Algebra.norm ℤ z).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hNZ) hnat
      have hnorm_eq : (Algebra.norm ℚ) ((z : 𝓞 K) : K) = ((Algebra.norm ℤ z : ℤ) : ℚ) := by
        have h := Algebra.norm_localization (R := ℤ) (S := 𝓞 K) (Rₘ := ℚ) (Sₘ := K)
          (nonZeroDivisors ℤ) z
        simpa using h
      rw [hnorm_eq, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hle_nat
    -- `|N x| ≤ BConst·N J`
    have hNb : ((|(Algebra.norm ℚ) ((x : 𝓞 K) : K)| : ℚ) : ℝ)
        ≤ (Ideal.absNorm q : ℝ) / 8 := by
      have hwx := hshort w0
      have hsq : (w0 ((x : 𝓞 K) : K)) ^ 2
          = ((|(Algebra.norm ℚ) ((x : 𝓞 K) : K)| : ℚ) : ℝ) :=
        sq_apply_eq_abs_norm K hfin w0 ((x : 𝓞 K) : K)
      rw [← hsq]
      calc (w0 ((x : 𝓞 K) : K)) ^ 2
          ≤ BConst K * (Ideal.absNorm J : ℝ) := hwx
        _ ≤ BConst K * (X : ℝ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNJ) (le_trans zero_le_one hB1)
        _ ≤ (Ideal.absNorm q : ℝ) / 8 := by linarith
    -- `|N y| = |N α|·|N x| ≤ BConst·N I ≤ BConst·X ≤ Nq/8`
    have hNa : ((|(Algebra.norm ℚ) ((y : 𝓞 K) : K)| : ℚ) : ℝ)
        ≤ (Ideal.absNorm q : ℝ) / 8 := by
      -- `|N α| · N J = N I`（有理数等式，再转到实数）
      have hαabs : ((|(Algebra.norm ℚ) α| : ℚ) * (Ideal.absNorm J : ℚ))
          = (Ideal.absNorm I : ℚ) := by
        have hcong := congrArg FractionalIdeal.absNorm hIeq'
        rw [FractionalIdeal.coeIdeal_absNorm, MonoidWithZeroHom.map_mul,
          FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm] at hcong
        exact hcong.symm
      have hfact : ((|(Algebra.norm ℚ) ((y : 𝓞 K) : K)| : ℚ) : ℝ)
          = ((|(Algebra.norm ℚ) α| : ℚ) : ℝ)
            * ((|(Algebra.norm ℚ) ((x : 𝓞 K) : K)| : ℚ) : ℝ) := by
        have h1 : (Algebra.norm ℚ) ((y : 𝓞 K) : K)
            = (Algebra.norm ℚ) α * (Algebra.norm ℚ) ((x : 𝓞 K) : K) := by
          rw [show ((y : 𝓞 K) : K) = algebraMap (𝓞 K) K y from rfl, hy_eq, map_mul]
        have hfactQ : |(Algebra.norm ℚ) ((y : 𝓞 K) : K)|
            = |(Algebra.norm ℚ) α| * |(Algebra.norm ℚ) ((x : 𝓞 K) : K)| := by
          rw [h1, abs_mul]
        rw [hfactQ]
        push_cast
        ring
      have hα_nn : (0 : ℝ) ≤ ((|(Algebra.norm ℚ) α| : ℚ) : ℝ) := by positivity
      have hαmult : ((|(Algebra.norm ℚ) α| : ℚ) : ℝ) * (Ideal.absNorm J : ℝ)
          = (Ideal.absNorm I : ℝ) := by
        have h := congrArg (fun r : ℚ => (r : ℝ)) hαabs
        push_cast at h ⊢
        exact h
      have hxbound : ((|(Algebra.norm ℚ) ((x : 𝓞 K) : K)| : ℚ) : ℝ)
          ≤ BConst K * (Ideal.absNorm J : ℝ) := by
        have hwx := hshort w0
        have hsq : (w0 ((x : 𝓞 K) : K)) ^ 2
            = ((|(Algebra.norm ℚ) ((x : 𝓞 K) : K)| : ℚ) : ℝ) :=
          sq_apply_eq_abs_norm K hfin w0 ((x : 𝓞 K) : K)
        rw [← hsq]
        exact hwx
      rw [hfact]
      calc ((|(Algebra.norm ℚ) α| : ℚ) : ℝ) * ((|(Algebra.norm ℚ) ((x : 𝓞 K) : K)| : ℚ) : ℝ)
          ≤ ((|(Algebra.norm ℚ) α| : ℚ) : ℝ) * (BConst K * (Ideal.absNorm J : ℝ)) :=
            mul_le_mul_of_nonneg_left hxbound hα_nn
        _ = BConst K * (((|(Algebra.norm ℚ) α| : ℚ) : ℝ) * (Ideal.absNorm J : ℝ)) := by ring
        _ = BConst K * (Ideal.absNorm I : ℝ) := by rw [hαmult]
        _ ≤ BConst K * (X : ℝ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNI) (le_trans zero_le_one hB1)
        _ ≤ (Ideal.absNorm q : ℝ) / 8 := by linarith
    -- 交给 `ray_uniqueness`
    exact False.elim (ray_uniqueness K hfin q z y x (by rw [hzdef]; push_cast; ring)
      hQpos hlow hNa hNb)

/-- **引理 2.2 第二段，包装成 `ShortIdealUnique`**。 -/
theorem shortIdealUnique (hfin : Module.finrank ℚ K = 2) : ShortIdealUnique K :=
  fun q hq X hX hXQ I hI J hJ hcI hcJ hcls =>

    short_ideal_unique K hfin hq hX hXQ hI hJ hcI hcJ hcls

end ShortIdealUniqueProof

/-! ## 六、在 `ShortIdealUnique` 之上组装 `StdFinalGap` 的路线

（`ShortIdealUnique` 已由 `shortIdealUnique` 证出。以下说明如何把它变成
`StdFinalGap` 的数学路线；具体形式化见后续各节。）

取 `B := max B₀ (BConst K)`，其中 `B₀` 是 `exists_sq_error_uncond` 的常数，
`X := ⌈N𝔮/(8B)⌉₊`，并令 `PX = PY = Pchi(X)`、`RX = RY = Rchi(X)`（即 `Y = X`）。
`StdSection5Data` 的 `X`、`Y` 字段填 `0`（它们是不参与计算的全局 `ℕ`，与 `PX` 等无关）。

* **`hI1`**：`I1 = (Σ_χ |P_χ(X)|²) = h_𝔮 Σ_C u_C(X)² − H(X)²`
  （`I1_diagonalized_std`，取 `X = Y`）。由 `ShortIdealUnique` 与
  `sq_sum_of_card_le_one`，`Σ_C u_C(X)² = Σ_{(𝔞,𝔮)=1, N𝔞≤X} 1/(N𝔞)²`，
  再由 `sum_uStd_eq_HqCoprime`（本文件）化成 `HqCoprimeSq K q X`；
  `tail_bound_uncond` 给出 `= ζ_K(2)·E_𝔮 + O(1/X)`，`exists_sq_error_uncond` 给出
  `H_𝔮(X)² = η_𝔮² + O(log Q)`；最后 `mainTermStd_eq_hzeta_minus_eta` 相减即得。

* **`hI2`/`hI3`**：记 `v_N(C) = u_C(N) − u_C(X)`。由 `Pchi_eq_sum_uStd`，
  `P_χ(N) − P_χ(X) = Σ_C χ(C)v_N(C)`。对每个 `N` 用 `I1_diagonalized_abstract`
  （`uY = u_X`、`uX = v_N`）得
  `(Σ_{χ≠1} P_χ(X)·conj(P_χ(N)−P_χ(X))).re
     = h_𝔮 Σ_C u_X(C)v_N(C) − H_𝔮(X)Σ_C v_N(C)`。
  由 `uStd_abel_diff`（本文件），`v_N(C) = c_𝔮 log(N/X) + e_N(C)`，`|e_N(C)| ≤ C'/N𝔮`；
  与 `C` 无关的 `c_𝔮 log(N/X)` 项严格抵消，剩下
  `h_𝔮 Σ_C u_X e_N − H_𝔮(X)Σ_C e_N`，其绝对值 `≤ 2h_𝔮 H_𝔮(X)·C'/N𝔮 ≤ C₂·log Q`
  （用 `rayClassNumberStd_le`（本文件）与 `HqCoprime_le_log_cutoff`）。
  令 `N → ∞`，用 `ModuleEGap`（`moduleEGap`，无条件）与有限和的极限保持性，即得 `hI2`；
  `hI3` 是 `hI2` 的共轭（实部相同）。

* **`hI4`**：对每个 `N`，由 `SK_diagonalization_abstract`（`L χ = P_χ(N)−P_χ(X)`、
  `ℓ_C = v_N(C)`）得
  `Σ_{χ≠1}|P_χ(N)−P_χ(X)|² = h_𝔮 Σ_C v_N(C)² − (Σ_C v_N(C))²`
  `= h_𝔮 Σ_C e_N(C)² − (Σ_C e_N(C))²`（`δ` 项抵消），
  其绝对值 `≤ 2(h_𝔮 C'/N𝔮)² ≤ C₄`。令 `N → ∞` 即得 `|I₄| ≤ C₄ = O(log Q)`。

这条路线**不需要**论文里的长截断 `Y = Q(log Q)^4`、Abel 积分表示
`R_χ(T) = ∫_T^∞ (A(x,χ)−A(T,χ))/x² dx`、`J₂` 正交展开或 Minkowski 不等式：
唯一的分析输入是逐类 Abel 桥 `uStd_abel_diff`。 -/

/-! ## 七、公理审计

预期只出现 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`，
不应出现 `sorryAx` 或自定义公理。 -/

#print axioms absNorm_pos_real
#print axioms wq_le_torsionOrder
#print axioms rayClassNumberStd_le
#print axioms primeDivs_dvd
#print axioms mem_primeDivs_of_dvd
#print axioms ideal_associated_eq
#print axioms primeDivs_not_dvd_iff_isCoprimeTo
#print axioms classOfIdealStd_eq_none_iff
#print axioms sum_uStd_eq_HqCoprime
#print axioms classCountStd_eq_sum_classFiberCount
#print axioms uStd_eq_sum_classFiberCount
#print axioms uStd_eq_harmSum
#print axioms partialCount_classFiberCount
#print axioms uStd_abel_diff
#print axioms short_ideal_unique
#print axioms shortIdealUnique

end RayClassHeckeMoment

open Ideal NumberField
open scoped BigOperators ComplexConjugate

/-!
# 统一常数平方误差与 `I₁` 的估计

这一部分在 `ShortIdealUnique` 的基础上补两块：

1. **任意 `B ≥ 1` 的引理 2.4 与平方误差**（`exists_sq_error_of_B`）；
2. **短范数唯一性给出的平方和坍缩**（`sum_uStd_sq_eq_HqCoprimeSq`）与
   **`I₁` 的估计**（`hI1_exists`）。

路线见第六节。
-/

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、任意 `B ≥ 1` 的引理 2.4 与平方误差

`lemma_2_4_of_B` 说明引理 2.4 对**任意** `B ≥ 1` 成立（不只是 `B_K`）。
这一点很关键：可以把截断点取得比 `N𝔮/(8B_K)` 更远，从而同时满足
「引理 2.4 的适用范围」和「短范数唯一性」。 -/

/-- **任意 `B ≥ 1` 的平方误差**（论文式 (2.5)）：

```
|H_𝔮(X)² − η_𝔮²| ≤ C·(log N𝔮 + 1)，      N𝔮/(8B) ≤ X ≤ N𝔮。
```

`C` 只依赖 `K` 与 `B`。 -/
theorem exists_sq_error_of_B [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ (X : ℝ),
      (Ideal.absNorm q : ℝ) / (8 * B) ≤ X → X ≤ (Ideal.absNorm q : ℝ) →
      |HqCoprime K q ⌈X⌉₊ ^ 2 - eta K q ^ 2| ≤ C * (Real.log (Ideal.absNorm q : ℝ) + 1) := by
  obtain ⟨C, hC, hb⟩ := lemma_2_4_of_B K hfin B hB
  let D : ModuleDOnPaper K :=
    { H := fun q X => HqCoprime K q ⌈X⌉₊
      B := B
      B_ge_one := hB
      bound := by
        refine ⟨C, hC, fun q hq X hX1 hX2 => ?_⟩
        have h1 : (Ideal.absNorm q : ℝ) / (8 * B) ≤ ((⌈X⌉₊ : ℕ) : ℝ) :=
          le_trans hX1 (Nat.le_ceil X)
        have h2 : ((⌈X⌉₊ : ℕ) : ℝ) ≤ (Ideal.absNorm q : ℝ) := by
          exact_mod_cast (Nat.ceil_le.mpr hX2)
        exact hb q hq ⌈X⌉₊ h1 h2 }
  obtain ⟨C', hC', hb'⟩ := ModuleDOnPaper.sq_error K D
  exact ⟨C', hC', fun q hq X hX1 hX2 => hb' q hq X hX1 hX2⟩

/-! ## 二、短范数唯一性 ⟹ 平方和坍缩

论文式 (5.5)：每类至多一个短理想，所以
`Σ_C u_C(X)² = Σ_{(𝔞,𝔮)=1, N𝔞≤X} 1/(N𝔞)² = HqCoprimeSq K q X`。 -/

/-- 类 `C` 中范数不超过 `X` 的理想组成的纤维。 -/
noncomputable def classSieve (q : Ideal (𝓞 K)) (X : ℕ) (C : rayClassGroupStd K q) :
    Finset (Ideal (𝓞 K)) :=
  (idealsUpTo K X).filter (fun I => classOfIdealStd K q I = some C)

/-- **平方和坍缩**（论文式 (5.5)）。 -/
theorem sum_uStd_sq_eq_HqCoprimeSq [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (X : ℕ) (hX : 1 ≤ X)
    (hXQ : 8 * BConst K * (X : ℝ) < (Ideal.absNorm q : ℝ)) :
    (∑ C ∈ classesStd K q hq, uStd K q X C ^ 2) = HqCoprimeSq K q X := by
  classical
  haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  -- (a) 每个纤维至多一个元素
  have hcard : ∀ C, (classSieve K q X C).card ≤ 1 := by
    intro C
    rw [Finset.card_le_one]
    intro a ha b hb
    have haU : a ∈ idealsUpTo K X := (Finset.mem_filter.mp ha).1
    have hbU : b ∈ idealsUpTo K X := (Finset.mem_filter.mp hb).1
    have ha_cls : classOfIdealStd K q a = some C := (Finset.mem_filter.mp ha).2
    have hb_cls : classOfIdealStd K q b = some C := (Finset.mem_filter.mp hb).2
    have hcls : classOfIdealStd K q a = classOfIdealStd K q b := by rw [ha_cls, hb_cls]
    obtain ⟨ha0, hca, -⟩ := exists_of_classOfIdealStd_eq_some (K := K) q a C ha_cls
    obtain ⟨hb0, hcb, -⟩ := exists_of_classOfIdealStd_eq_some (K := K) q b C hb_cls
    have hca' : IsCoprimeTo K q (↑a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [← unitToFrac_eq a ha0]; exact hca
    have hcb' : IsCoprimeTo K q (↑b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [← unitToFrac_eq b hb0]; exact hcb
    exact short_ideal_unique K hfin hq hX hXQ haU hbU hca' hcb' hcls
  -- (b) `u_C(X)` 就是纤维上的调和和
  have huStd : ∀ C, uStd K q X C = ∑ I ∈ classSieve K q X C, 1 / (Ideal.absNorm I : ℝ) := by
    intro C
    change (∑ I ∈ idealsUpTo K X,
      (if classOfIdealStd K q I = some C then 1 / (Ideal.absNorm I : ℝ) else 0))
      = ∑ I ∈ classSieve K q X C, 1 / (Ideal.absNorm I : ℝ)
    rw [classSieve, ← Finset.sum_filter]
  -- (c) 纤维的并就是「互素的理想」
  have hT : (classesStd K q hq).biUnion (fun C => classSieve K q X C)
      = (idealsUpTo K X).filter (fun I => ∀ p ∈ primeDivs K q, ¬ p ∣ I) := by
    ext I
    constructor
    · intro hI
      obtain ⟨C, -, hIsieve⟩ := Finset.mem_biUnion.mp hI
      obtain ⟨hIU, hcls⟩ := Finset.mem_filter.mp hIsieve
      refine Finset.mem_filter.mpr ⟨hIU, ?_⟩
      have hI0 : I ≠ 0 := (mem_idealsUpTo K).mp hIU |>.1
      have hne : classOfIdealStd K q I ≠ none := by rw [hcls]; simp
      have hc : IsCoprimeTo K q (unitToFrac I hI0) := by
        by_contra hnc
        exact hne ((classOfIdealStd_eq_none_iff K hI0).mpr hnc)
      exact (primeDivs_not_dvd_iff_isCoprimeTo K q I hq hI0).mpr hc
    · intro hI
      obtain ⟨hIU, hp⟩ := Finset.mem_filter.mp hI
      have hI0 : I ≠ 0 := (mem_idealsUpTo K).mp hIU |>.1
      have hc : IsCoprimeTo K q (unitToFrac I hI0) :=
        (primeDivs_not_dvd_iff_isCoprimeTo K q I hq hI0).mp hp
      have hne : classOfIdealStd K q I ≠ none := by
        intro hn
        exact (classOfIdealStd_eq_none_iff K hI0).mp hn hc
      cases hcl : classOfIdealStd K q I with
      | none => exact absurd hcl hne
      | some C =>
        exact Finset.mem_biUnion.mpr
          ⟨C, mem_classesStd K q hq C, Finset.mem_filter.mpr ⟨hIU, hcl⟩⟩
  -- (d) 不同类的纤维互不相交
  have hdisj : (↑(classesStd K q hq) : Set (rayClassGroupStd K q)).PairwiseDisjoint
      (fun C => classSieve K q X C) := by
    intro C1 _ C2 _ hne
    show Disjoint (classSieve K q X C1) (classSieve K q X C2)
    rw [Finset.disjoint_left]
    intro I hI1 hI2
    have h1 : classOfIdealStd K q I = some C1 := (Finset.mem_filter.mp hI1).2
    have h2 : classOfIdealStd K q I = some C2 := (Finset.mem_filter.mp hI2).2
    exact hne (Option.some.inj (h1.symm.trans h2))
  -- (e) 主计算
  calc (∑ C ∈ classesStd K q hq, uStd K q X C ^ 2)
      = ∑ C ∈ classesStd K q hq,
          ∑ I ∈ classSieve K q X C, (1 / (Ideal.absNorm I : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl (fun C _ => ?_)
        rw [huStd C, sq_sum_of_card_le_one _ _ (hcard C)]
    _ = ∑ I ∈ (classesStd K q hq).biUnion (fun C => classSieve K q X C),
          (1 / (Ideal.absNorm I : ℝ)) ^ 2 := (Finset.sum_biUnion hdisj).symm
    _ = ∑ I ∈ (idealsUpTo K X).filter (fun I => ∀ p ∈ primeDivs K q, ¬ p ∣ I),
          (1 / (Ideal.absNorm I : ℝ)) ^ 2 := by rw [hT]
    _ = HqCoprimeSq K q X := by
        unfold HqCoprimeSq
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [one_div_pow]

/-! ## 三、截断点与 `I₁` 的估计 -/

/-- 截断常数 `B = B_K + 1`：比 `B_K` 稍大，使「引理 2.4 的范围」与
「短范数唯一性」可以同时满足。 -/
noncomputable def gapB : ℝ := BConst K + 1

theorem one_le_gapB : 1 ≤ gapB K := by
  unfold gapB; have := one_le_BConst K; linarith

theorem BConst_lt_gapB : BConst K < gapB K := by unfold gapB; linarith

theorem gapB_pos : (0 : ℝ) < gapB K := lt_of_lt_of_le zero_lt_one (one_le_gapB K)

/-- 论文里的**实数**短截断点 `X = N𝔮/(8B)`。 -/
noncomputable def gapXreal (q : Ideal (𝓞 K)) : ℝ :=
  (Ideal.absNorm q : ℝ) / (8 * gapB K)

/-- 喂给 `Pchi` 的短截断点：把实数截断点**向下取整**。

对整数范数 `N𝔞` 有精确等价 `N𝔞 ≤ t ⟺ N𝔞 ≤ ⌊t⌋`（`t ≥ 0`）。
所以这是论文条件 `N𝔞 ≤ N𝔮/(8B)` 的逐字翻译：该算的理想一个不少，
不该算的一个不多。 -/
noncomputable def gapX (q : Ideal (𝓞 K)) : ℕ := ⌊gapXreal K q⌋₊

theorem gapX_le_real (q : Ideal (𝓞 K)) : (gapX K q : ℝ) ≤ gapXreal K q := by
  unfold gapX
  exact Nat.floor_le (by
    unfold gapXreal
    exact div_nonneg (Nat.cast_nonneg _) (by have := gapB_pos K; linarith))

theorem gapX_real_lt_add_one (q : Ideal (𝓞 K)) :
    gapXreal K q < (gapX K q : ℝ) + 1 := by
  unfold gapX
  simpa using Nat.lt_floor_add_one (gapXreal K q)

theorem gapX_pos {q : Ideal (𝓞 K)} (hQ : 8 * gapB K ≤ (Ideal.absNorm q : ℝ)) :
    1 ≤ gapX K q := by
  have h1 : (1 : ℝ) ≤ gapXreal K q := by
    unfold gapXreal
    rw [le_div_iff₀ (by have := gapB_pos K; linarith)]
    linarith
  unfold gapX
  exact Nat.le_floor (n := 1) (by simpa using h1)

theorem gapX_le_norm {q : Ideal (𝓞 K)} (hQ : 2 ≤ (Ideal.absNorm q : ℝ)) :
    (gapX K q : ℝ) ≤ (Ideal.absNorm q : ℝ) := by
  have h1 := gapX_le_real K q
  have h2 : gapXreal K q ≤ (Ideal.absNorm q : ℝ) := by
    unfold gapXreal
    rw [div_le_iff₀ (by have := gapB_pos K; linarith)]
    have h8 : (1 : ℝ) ≤ 8 * gapB K := by have := one_le_gapB K; linarith
    nlinarith
  linarith

/-- **短范数唯一性需要的前提**：`8·B_K·X < N𝔮`。

用向下取整之后这条**不需要任何阈值**：由 `X ≤ N𝔮/(8B)` 与 `B > B_K` 直接得到。
（用向上取整时这里必须靠一个大阈值来吸收多出来的 1。） -/
theorem gapX_uniqueness {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) :
    8 * BConst K * (gapX K q : ℝ) < (Ideal.absNorm q : ℝ) := by
  have hBg : (0 : ℝ) < gapB K := gapB_pos K
  have hBlt : BConst K < gapB K := BConst_lt_gapB K
  have hQpos : (0 : ℝ) < (Ideal.absNorm q : ℝ) := absNorm_pos_real K hq
  have h8B : (0 : ℝ) < 8 * BConst K := by
    have := one_le_BConst K; linarith
  have hle := gapX_le_real K q
  have hmul : 8 * BConst K * gapXreal K q
      = (Ideal.absNorm q : ℝ) * BConst K / gapB K := by
    unfold gapXreal; field_simp
  have hlt2 : (Ideal.absNorm q : ℝ) * BConst K / gapB K < (Ideal.absNorm q : ℝ) := by
    rw [div_lt_iff₀ hBg]; nlinarith
  calc 8 * BConst K * (gapX K q : ℝ)
      ≤ 8 * BConst K * gapXreal K q :=
        mul_le_mul_of_nonneg_left hle (le_of_lt h8B)
    _ = (Ideal.absNorm q : ℝ) * BConst K / gapB K := hmul
    _ < (Ideal.absNorm q : ℝ) := hlt2

/-- **`I₁` 的估计**。

存在只依赖 `K` 的 `C1 > 0` 与 `Q0 ≥ 2`，使所有非零 `𝔮`、`N𝔮 ≥ Q0` 满足

```
|Σ_{χ≠1} P_χ(X)·conj(P_χ(X)) − mainTermStd| ≤ C1·log N𝔮，
```

其中 `X = ⌈N𝔮/(8B)⌉`。 -/
theorem hI1_exists [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            Pchi K (pinnedWStd K q χ) (gapX K q)
              * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q))).re
          - mainTermStd K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) := by
  classical
  -- 模块 G 的尾和
  obtain ⟨Ct, hCtpos, htail⟩ := tail_bound_uncond (K := K)
  -- 引理 2.4 的平方误差（B = gapB）
  -- 用参数 B = 2·gapB：向下取整后 X ≤ N𝔮/(8gapB)，取 2 倍参数留出余量
  obtain ⟨Cs, hCspos, hsq⟩ :=
    exists_sq_error_of_B K hfin (2 * gapB K) (by linarith [one_le_gapB K])
  -- 类数常数与 `log 4`
  have hKpos : (0 : ℝ) < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  -- 向下取整使 Q/X ≤ 16·gapB（上整时是 8·gapB），所以常数取 16 倍
  set A : ℝ := (classNumber K : ℝ) * 16 * gapB K * Ct with hAdef
  have hApos : 0 < A := by
    rw [hAdef]
    have h1 : (0 : ℝ) < (classNumber K : ℝ) := hKpos
    have h4 : (0 : ℝ) < 16 := by norm_num
    have h5 : (0 : ℝ) < (classNumber K : ℝ) * 16 := mul_pos h1 (by norm_num)
    have h6 : (0 : ℝ) < (classNumber K : ℝ) * 16 * gapB K := mul_pos h5 (gapB_pos K)
    exact mul_pos h6 hCtpos
  refine ⟨A / Real.log 4 + Cs * (1 + 1 / Real.log 4), ?_,
    16 * gapB K + 4, ?_, ?_⟩
  · have h1 : 0 < A / Real.log 4 := div_pos hApos hlog4pos
    have h2 : 0 < Cs * (1 + 1 / Real.log 4) := by
      have : 0 < 1 + 1 / Real.log 4 := by positivity
      exact mul_pos hCspos this
    linarith
  · have hprod : (1 : ℝ) ≤ BConst K * gapB K := by
      have h1 := one_le_BConst K
      have h2 := one_le_gapB K
      have h3 : (0 : ℝ) ≤ BConst K := le_trans zero_le_one h1
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ BConst K * gapB K := mul_le_mul h1 h2 zero_le_one h3
    have hg := gapB_pos K
    nlinarith
  · intro q hq hQ0
    have hQ0big : 16 * gapB K + 4 ≤ (Ideal.absNorm q : ℝ) := hQ0
    have h8g : 8 * gapB K ≤ (Ideal.absNorm q : ℝ) := by
      have := gapB_pos K; linarith
    have hXQ0 : 8 * BConst K * (gapX K q : ℝ) < (Ideal.absNorm q : ℝ) :=
      gapX_uniqueness (K := K) (q := q) hq
    set Q : ℝ := (Ideal.absNorm q : ℝ) with hQdef
    have hQpos : 0 < Q := absNorm_pos_real K hq
    have hQ2 : 2 ≤ Q := by
      have hprod : (0 : ℝ) ≤ 8 * BConst K * gapB K := by
        have h1 : (0 : ℝ) ≤ 8 * BConst K := by
          have := one_le_BConst K; linarith
        exact mul_nonneg h1 (le_of_lt (gapB_pos K))
      have hg := gapB_pos K
      rw [hQdef]; linarith
    have hX1 : 1 ≤ gapX K q := gapX_pos K h8g
    have hXQ : 8 * BConst K * (gapX K q : ℝ) < Q := by
      rw [hQdef]; exact hXQ0
    have hXQle : (gapX K q : ℝ) ≤ Q := by
      rw [hQdef]; exact gapX_le_norm K hQ2
    have hX1r : (1 : ℝ) ≤ (gapX K q : ℝ) := by exact_mod_cast hX1
    -- 引理 2.4 用参数 `B = 2·gapB`：向下取整后 `X ≤ N𝔮/(8gapB)`，用 2 倍参数留余量。
    -- 由 `X > N𝔮/(8gapB) − 1` 与 `N𝔮/(8gapB) ≥ 2` 得 `X ≥ N𝔮/(16gapB)`。
    have hceil2 : Q / (8 * (2 * gapB K)) ≤ (gapX K q : ℝ) := by
      have hg8 : (0 : ℝ) < 8 * gapB K := by have := gapB_pos K; linarith
      have hquot2 : (2 : ℝ) ≤ (Ideal.absNorm q : ℝ) / (8 * gapB K) := by
        rw [le_div_iff₀ hg8]
        linarith [hQ0big]
      have h16 : (8 : ℝ) * (2 * gapB K) = 16 * gapB K := by ring
      rw [h16]
      have hhalf : ((Ideal.absNorm q : ℝ) / (8 * gapB K)) / 2
          = (Ideal.absNorm q : ℝ) / (16 * gapB K) := by
        rw [div_div]; ring_nf
      have hlt := gapX_real_lt_add_one K q
      unfold gapXreal at hlt
      have hstep : (Ideal.absNorm q : ℝ) / (8 * gapB K) / 2
          ≤ (Ideal.absNorm q : ℝ) / (8 * gapB K) - 1 := by linarith
      rw [hhalf] at hstep
      linarith
    -- 对角化：`I₁ = h_𝔮 Σ_C u_C(X)² − (Σ_C u_C(X))²`
    have hdiag := I1_diagonalized_std K q hq (gapX K q) (gapX K q)
    have hu : ∑ C ∈ classesStd K q hq,
        uStd K q (gapX K q) C * uStd K q (gapX K q) C
        = ∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C ^ 2 := by
      refine Finset.sum_congr rfl (fun C _ => ?_)
      ring
    have hsum := sum_uStd_eq_HqCoprime K q hq (gapX K q)
    have hsqsum := sum_uStd_sq_eq_HqCoprimeSq K hfin q hq (gapX K q) hX1 hXQ
    -- 尾和与平方误差
    have htailX := htail q hq (gapX K q : ℝ) hX1r
    have hSqR : HqCoprimeSqR K q (gapX K q : ℝ) = HqCoprimeSq K q (gapX K q) := by
      unfold HqCoprimeSqR
      rw [Nat.floor_natCast]
    rw [hSqR] at htailX
    have hsqX : |HqCoprime K q (gapX K q) ^ 2 - eta K q ^ 2| ≤ Cs * (Real.log Q + 1) := by
      have h := hsq q hq (gapX K q : ℝ) hceil2 hXQle
      rwa [Nat.ceil_natCast] at h
    -- 主项的恒等式
    have hmain := mainTermStd_eq_hzeta_minus_eta K q
    -- 代数化简
    rw [hdiag, hu, hsqsum, hsum, hmain]
    have hsqform : HqCoprime K q (gapX K q) * HqCoprime K q (gapX K q)
        = HqCoprime K q (gapX K q) ^ 2 := by ring
    rw [hsqform]
    have hsub : (rayClassNumberStd K q : ℝ) * HqCoprimeSq K q (gapX K q)
          - HqCoprime K q (gapX K q) ^ 2
          - ((rayClassNumberStd K q : ℝ) * zetaTwo K * eulerFactor K q - eta K q ^ 2)
        = (rayClassNumberStd K q : ℝ) *
            (HqCoprimeSq K q (gapX K q) - zetaTwo K * eulerFactor K q)
          - (HqCoprime K q (gapX K q) ^ 2 - eta K q ^ 2) := by ring
    rw [hsub]
    -- 第一项
    have h1 : |(rayClassNumberStd K q : ℝ) *
        (HqCoprimeSq K q (gapX K q) - zetaTwo K * eulerFactor K q)| ≤ A := by
      have hle : (rayClassNumberStd K q : ℝ) ≤ (classNumber K : ℝ) * Q := by
        rw [hQdef]; exact rayClassNumberStd_le K hfin q hq
      -- 向下取整给出的是 `X ≤ Q/(8gapB)`，所以 `Q ≤ 8gapB·(X+1) ≤ 16gapB·X`（因 `X ≥ 1`）
      have hQX : Q ≤ 16 * gapB K * (gapX K q : ℝ) := by
        have h8 : (0 : ℝ) < 8 * gapB K := by
          have := gapB_pos K; linarith
        have hlt := gapX_real_lt_add_one K q
        unfold gapXreal at hlt
        have hQle : Q ≤ 8 * gapB K * ((gapX K q : ℝ) + 1) := by
          rw [hQdef]
          have hlt' : (Ideal.absNorm q : ℝ) / (8 * gapB K) ≤ (gapX K q : ℝ) + 1 :=
            le_of_lt hlt
          rw [div_le_iff₀ h8] at hlt'
          linarith
        have hX1' : (1 : ℝ) ≤ (gapX K q : ℝ) := hX1r
        have hstep : (gapX K q : ℝ) + 1 ≤ 2 * (gapX K q : ℝ) := by linarith
        have hmul : 8 * gapB K * (2 * (gapX K q : ℝ)) = 16 * gapB K * (gapX K q : ℝ) := by ring
        nlinarith [hQle, hstep, h8, gapB_pos K]
      have hXpos : (0 : ℝ) < (gapX K q : ℝ) := by linarith
      calc |(rayClassNumberStd K q : ℝ) *
            (HqCoprimeSq K q (gapX K q) - zetaTwo K * eulerFactor K q)|
          = (rayClassNumberStd K q : ℝ) *
              |HqCoprimeSq K q (gapX K q) - zetaTwo K * eulerFactor K q| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ (rayClassNumberStd K q : ℝ) * (Ct / (gapX K q : ℝ)) :=
            mul_le_mul_of_nonneg_left htailX (Nat.cast_nonneg _)
        _ ≤ ((classNumber K : ℝ) * Q) * (Ct / (gapX K q : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hle
            positivity
        _ = (classNumber K : ℝ) * Ct * (Q / (gapX K q : ℝ)) := by ring
        _ ≤ (classNumber K : ℝ) * Ct * (16 * gapB K) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_iff₀ hXpos]
            linarith
        _ = A := by rw [hAdef]; ring
    -- 第二项
    have h2 : |HqCoprime K q (gapX K q) ^ 2 - eta K q ^ 2| ≤ Cs * (Real.log Q + 1) := hsqX
    -- `log 4 ≤ log Q`
    have hlogQ : Real.log 4 ≤ Real.log Q := by
      have hQ4 : (4 : ℝ) ≤ Q := by
        have hprod : (0 : ℝ) ≤ 8 * BConst K * gapB K := by
          have h1 : (0 : ℝ) ≤ 8 * BConst K := by
            have := one_le_BConst K; linarith
          exact mul_nonneg h1 (le_of_lt (gapB_pos K))
        have hg := gapB_pos K
        rw [hQdef]; linarith
      exact Real.log_le_log (by norm_num) hQ4
    have hQlog : (1 : ℝ) ≤ Real.log Q / Real.log 4 := (one_le_div hlog4pos).mpr hlogQ
    -- 合并
    have hA_le : A ≤ A * (Real.log Q / Real.log 4) := by
      calc A = A * 1 := (mul_one A).symm
        _ ≤ A * (Real.log Q / Real.log 4) :=
            mul_le_mul_of_nonneg_left hQlog (le_of_lt hApos)
    have hCs_le : Cs * (Real.log Q + 1)
        ≤ Cs * (Real.log Q / Real.log 4) + Cs * Real.log Q := by
      have hinner : Real.log Q + 1 ≤ Real.log Q / Real.log 4 + Real.log Q := by linarith
      calc Cs * (Real.log Q + 1)
          ≤ Cs * (Real.log Q / Real.log 4 + Real.log Q) :=
            mul_le_mul_of_nonneg_left hinner (le_of_lt hCspos)
        _ = Cs * (Real.log Q / Real.log 4) + Cs * Real.log Q := by ring
    have hC1eq : (A / Real.log 4 + Cs * (1 + 1 / Real.log 4)) * Real.log Q
        = A * (Real.log Q / Real.log 4) + Cs * (Real.log Q / Real.log 4) + Cs * Real.log Q := by
      field_simp
      ring
    calc |(rayClassNumberStd K q : ℝ) *
            (HqCoprimeSq K q (gapX K q) - zetaTwo K * eulerFactor K q)
          - (HqCoprime K q (gapX K q) ^ 2 - eta K q ^ 2)|
        ≤ |(rayClassNumberStd K q : ℝ) *
              (HqCoprimeSq K q (gapX K q) - zetaTwo K * eulerFactor K q)|
            + |HqCoprime K q (gapX K q) ^ 2 - eta K q ^ 2| := by
          simpa using abs_sub_le ((rayClassNumberStd K q : ℝ) *
            (HqCoprimeSq K q (gapX K q) - zetaTwo K * eulerFactor K q)) 0
            (HqCoprime K q (gapX K q) ^ 2 - eta K q ^ 2)
      _ ≤ A + Cs * (Real.log Q + 1) := add_le_add h1 h2
      _ ≤ A * (Real.log Q / Real.log 4) + (Cs * (Real.log Q / Real.log 4) + Cs * Real.log Q) := by
          linarith
      _ = (A / Real.log 4 + Cs * (1 + 1 / Real.log 4)) * Real.log Q := by
          rw [hC1eq]; ring

/-! ## 四、统一常数的引理 2.1（逐类计数误差与 `q` 无关）

`classCountStd_bound` 的常数是 `h_𝔮` 个存在量词常数之和，依赖 `q`。
最终定理要求常数只依赖 `K`，因此本节重新走一遍几何计数：

1. 把 `lattice_count_bound_shifted_of_diameter` 的显式常数证明复制过来
   （`lattice_count_shifted_explicit`）；
2. 得到与 `q, 𝔟` 无关的平移圆盘计数（`uniform_shifted_rayLattice_count`）；
3. 合成逐类计数误差（`classCountStd_bound_uniform`）。

常数里只会出现 `|D_K|`。 -/

section UniformCounting

open MeasureTheory Filter
open scoped Topology

/-- **显式常数的平移格点计数**。 -/
theorem lattice_count_shifted_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
    (hfin : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hdiam : ∃ b : Module.Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range b) = L ∧
      (∑ i, ‖b i‖) ^ 2 ≤ C₀ * ZLattice.covolume L volume)
    (v : E) :
    ∀ R : ℝ, 0 ≤ R →
      |({x : E | x ∈ L ∧ ‖v + x‖ ≤ R}.ncard : ℝ)
          - volume.real (Metric.ball (0 : E) R) / ZLattice.covolume L volume|
        ≤ (volume.real (Metric.ball (0 : E) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
            * (R / Real.sqrt (ZLattice.covolume L volume) + 1) := by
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
  intro R hR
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

/-- **统一常数的平移射线格点计数**（论文引理 2.1 的几何部分，常数只依赖 `K`）。

```
∃ C > 0，∀ 𝔮 𝔟（非零）x ≥ 1,
  |#{α ∈ 1+𝔮𝔟⁻¹ : |α|² ≤ x/N𝔟} − 2πx/(√|D_K|·N𝔮)| ≤ C·(√(x/N𝔮)+1)。
``` -/
theorem uniform_shifted_rayLattice_count [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) (x : ℝ), 1 ≤ x →
      |({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
          ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ))}.ncard : ℝ)
        - 2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))|
      ≤ C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hDD : (0 : ℝ) < |(discr K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hD : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos_of_pos hDD
  -- 统一的直径常数
  set C₀ : ℝ := 10 / Real.pi + Real.sqrt |(discr K : ℝ)| with hC₀def
  have hC₀ : 0 ≤ C₀ := by rw [hC₀def]; positivity
  -- 统一常数
  refine ⟨(volume.real (Metric.ball (0 : ℂ) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
    * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) + 1), ?_, ?_⟩
  · have h1' : 0 < volume.real (Metric.ball (0 : ℂ) 1) := volume_ball_one_pos
    have hs : 0 ≤ Real.sqrt C₀ := Real.sqrt_nonneg C₀
    have hC₀pos : 0 < C₀ := by rw [hC₀def]; positivity
    have h2' : 0 < 2 * Real.sqrt C₀ + 5 * C₀ := by nlinarith [hs, hC₀pos]
    have h3 : 0 < Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) + 1 := by
      have := Real.sqrt_nonneg (2 / Real.sqrt |(discr K : ℝ)|); linarith
    have hpos1 : 0 < volume.real (Metric.ball (0 : ℂ) 1) * (2 * Real.sqrt C₀ + 5 * C₀) :=
      mul_pos h1' h2'
    exact mul_pos (by linarith) h3
  · intro q b hq hb x hx
    have hQ : 0 < (Ideal.absNorm q : ℝ) := by
      have hne : Ideal.absNorm q ≠ 0 := fun h0 => hq (Ideal.absNorm_eq_zero_iff.mp h0)
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hNb : 0 < (Ideal.absNorm b : ℝ) := by
      have hne : Ideal.absNorm b ≠ 0 := fun h0 => hb (Ideal.absNorm_eq_zero_iff.mp h0)
      exact_mod_cast Nat.pos_of_ne_zero hne
    haveI : DiscreteTopology
        (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) :=
      instDiscreteTopologyComplexLattice h1 h2 _
    haveI : IsZLattice ℝ (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) :=
      instIsZLatticeComplexLattice h1 h2 _
    -- 统一直径界
    obtain ⟨bb, hbbspan, hbbdiam⟩ :=
      exists_basis_diameter_complexLattice (K := K) hfin (rayLattice q b hq hb)
    have hdiam : ∃ b' : Module.Basis (Fin 2) ℝ ℂ,
        Submodule.span ℤ (Set.range b') =
          idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
        (∑ i, ‖b' i‖) ^ 2 ≤ C₀ *
          ZLattice.covolume (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume :=
      ⟨bb, hbbspan, by rw [hC₀def]; exact hbbdiam⟩
    -- 协体积
    have hcov : ZLattice.covolume
          (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume =
        Real.sqrt |(discr K : ℝ)| / 2 *
          ((Ideal.absNorm q : ℝ) / (Ideal.absNorm b : ℝ)) := by
      rw [covolume_complexLattice_eq (K := K) h1 h2 hfin]
      exact covolume_rayLattice (K := K) h2 q b hq hb
    -- 显式常数的计数
    have hcount := lattice_count_shifted_explicit (E := ℂ) Complex.finrank_real_complex
      (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) C₀ hC₀ hdiam (1 : ℂ)
      (Real.sqrt (x / (Ideal.absNorm b : ℝ))) (Real.sqrt_nonneg _)
    -- 面积 / 协体积
    have hvol : volume.real (Metric.ball (0 : ℂ) (Real.sqrt (x / (Ideal.absNorm b : ℝ)))) =
        Real.pi * (x / (Ideal.absNorm b : ℝ)) := by
      rw [measureReal_def, Complex.volume_ball]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.coe_toReal, NNReal.coe_real_pi]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hmain : volume.real (Metric.ball (0 : ℂ)
          (Real.sqrt (x / (Ideal.absNorm b : ℝ)))) /
          ZLattice.covolume (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume =
        2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ)) := by
      rw [hvol, hcov]
      exact disc_area_div_covolume_formula |(discr K : ℝ)| (Ideal.absNorm q : ℝ)
        (Ideal.absNorm b : ℝ) x hD hQ hNb
    rw [hmain] at hcount
    -- `R/√covol = √(2/√|D|)·√(x/Q)`
    have hxnn : (0 : ℝ) ≤ x := by linarith
    have hratio : Real.sqrt (x / (Ideal.absNorm b : ℝ)) /
        Real.sqrt (ZLattice.covolume
          (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume) =
        Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) *
          Real.sqrt (x / (Ideal.absNorm q : ℝ)) := by
      rw [hcov]
      exact sqrt_ratio_rayLattice hDD hQ hNb hxnn
    calc |({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
            ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ))}.ncard : ℝ)
          - 2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))|
        ≤ (volume.real (Metric.ball (0 : ℂ) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
            * (Real.sqrt (x / (Ideal.absNorm b : ℝ)) /
              Real.sqrt (ZLattice.covolume
                (idealLatticeComplex (K := K) hfin (rayLattice q b hq hb)) volume) + 1) := hcount
      _ = (volume.real (Metric.ball (0 : ℂ) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
            * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) *
                Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by rw [hratio]
      _ ≤ (volume.real (Metric.ball (0 : ℂ) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
            * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) + 1)
            * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
          have hs : 0 ≤ Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) := Real.sqrt_nonneg _
          have hCpos : 0 ≤ volume.real (Metric.ball (0 : ℂ) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1 := by
            have hv1 : 0 < volume.real (Metric.ball (0 : ℂ) 1) := volume_ball_one_pos
            have hsum : 0 ≤ 2 * Real.sqrt C₀ + 5 * C₀ := by
              have hs' := Real.sqrt_nonneg C₀
              have hC₀nn : 0 ≤ C₀ := hC₀
              nlinarith [hs', hC₀nn]
            nlinarith [mul_nonneg hv1.le hsum]
          have hq' : 0 ≤ Real.sqrt (x / (Ideal.absNorm q : ℝ)) := Real.sqrt_nonneg _
          nlinarith [hCpos, hs, hq', mul_nonneg hs hq']
      _ = (volume.real (Metric.ball (0 : ℂ) 1) * (2 * Real.sqrt C₀ + 5 * C₀) + 1)
            * (Real.sqrt (2 / Real.sqrt |(discr K : ℝ)|) + 1)
            * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := rfl


/-- **统一常数的逐类计数误差**（论文引理 2.1，常数只依赖 `K`）。

与 `classCountStd_bound` 的区别：这里的 `K₀` 与 `q` 无关。 -/
theorem classCountStd_bound_uniform [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
      (C : rayClassGroupStd K q) (N : ℕ), 1 ≤ N →
      ‖(classCountStd K q C N : ℂ) - (moduleEMainCoeff (K := K) q : ℂ) * (N : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / (Ideal.absNorm q : ℝ)) + 1) := by
  classical
  obtain ⟨Cu, hCupos, hCu⟩ := uniform_shifted_rayLattice_count K hfin
  refine ⟨Cu + 1, by linarith, ?_⟩
  intro q hq C N hN
  -- 类代表（`ClassRepGap`）
  obtain ⟨b, hb, hb', hbcls⟩ := ClassRepGap_holds (K := K) q hq C
  have hb'u : IsCoprimeTo K q (unitToFrac b hb) := by
    rw [unitToFrac_eq]; exact hb'
  have hcop : IsCoprime b q := isCoprime_of_isCoprimeTo q b hb hb'
  -- 几何：统一常数
  have hgeom : ∀ x : ℝ, 1 ≤ x →
      |(Nat.card (MCAlphaSet q b hb x) : ℝ) -
        2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| ≤
        (Cu + 1) * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
    intro x hx
    have hdiscC := MCAlphaSetDiscGap_holds (K := K) hfin q b hq hb hcop x hx
    have hlatC := hCu q b hq hb x hx
    have hs1 : (1 : ℝ) ≤ Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1 := by
      have := Real.sqrt_nonneg (x / (Ideal.absNorm q : ℝ)); linarith
    calc |(Nat.card (MCAlphaSet q b hb x) : ℝ) -
          2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))|
        ≤ |(Nat.card (MCAlphaSet q b hb x) : ℝ) -
              ({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
                ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ))}.ncard : ℝ)|
            + |({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
                ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ))}.ncard : ℝ) -
              2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| :=
          abs_sub_le _ _ _
      _ ≤ 1 + Cu * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := add_le_add hdiscC hlatC
      _ ≤ (Cu + 1) * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
          have hsnn : (0 : ℝ) ≤ Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1 := by linarith
          nlinarith [mul_nonneg hCupos.le hsnn]
  -- 逐点估计
  have hpw := pointwise_std_of_geom_count (K := K) hfin q b hq hb (Cu + 1) hgeom
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpwN := hpw (N : ℝ) hN1
  -- 把 `classCountStd` 换成 `MC`
  have hEq := classCountStd_eq_MC_of_classOfIdealStd_eq_some q b hb hb'u hbcls N
  rw [hEq]
  have hnorm : ‖((MC q (rayClassOfIdeal K q b) (N : ℝ) : ℕ) : ℂ)
        - (moduleEMainCoeff (K := K) q : ℂ) * (N : ℂ)‖
      = |(MC q (rayClassOfIdeal K q b) (N : ℝ) : ℝ) - moduleEMainCoeff (K := K) q * (N : ℝ)| := by
    rw [show ((N : ℂ)) = ((N : ℝ) : ℂ) by push_cast; ring]
    push_cast
    exact norm_ofRealNatCast_sub_mul _ _ _
  rw [hnorm]
  exact hpwN

end UniformCounting

/-! ## 五、公理审计 -/

#print axioms exists_sq_error_of_B
#print axioms sum_uStd_sq_eq_HqCoprimeSq
#print axioms hI1_exists
#print axioms lattice_count_shifted_explicit
#print axioms uniform_shifted_rayLattice_count
#print axioms classCountStd_bound_uniform

end RayClassHeckeMoment

open Ideal NumberField
open scoped BigOperators ComplexConjugate

/-!
# `I₂` 的估计

结构：代数放缩放在**纯实数世界**（`hI2_alg_bound`，陈述里没有任何项目定义），
项目世界只有三条「大项」引理（`hI2Term_eq`、`hI2Term_eqH`、`uStd_abel_error`），
其余（逐点界、极限、常数合并）都在小项世界完成。
-/

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、纯实数世界的代数放缩 -/

/-- **代数引理**：`|h_𝔮 Σ u(δ+e) − H Σ(δ+e)| ≤ 2 h_𝔮 E H`。

陈述里只有 `Finset` 与 `ℝ`；`δ` 的公共项严格抵消。 -/
theorem hI2_alg_bound {ι : Type*} (s : Finset ι) (u e : ι → ℝ) (δ E H : ℝ)
    (hu : ∀ C ∈ s, 0 ≤ u C) (hH : (∑ C ∈ s, u C) = H) (hHnn : 0 ≤ H)
    (he : ∀ C ∈ s, |e C| ≤ E) (hEnn : 0 ≤ E) :
    |((s.card : ℝ) * (∑ C ∈ s, u C * (δ + e C)) - H * (∑ C ∈ s, (δ + e C)))|
      ≤ 2 * ((s.card : ℝ) * E * H) := by
  classical
  have hcardnn : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
  -- `Σ u(δ+e) = δ·H + Σ u e`
  have h1 : (∑ C ∈ s, u C * (δ + e C)) = δ * H + ∑ C ∈ s, u C * e C := by
    rw [show (∑ C ∈ s, u C * (δ + e C)) = ∑ C ∈ s, (u C * δ + u C * e C) from
      Finset.sum_congr rfl (fun C _ => by ring)]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hH]
    ring
  -- `Σ (δ+e) = card·δ + Σ e`
  have h2 : (∑ C ∈ s, (δ + e C)) = (s.card : ℝ) * δ + ∑ C ∈ s, e C := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hterm1 : |(∑ C ∈ s, u C * e C)| ≤ E * H := by
    calc |(∑ C ∈ s, u C * e C)|
        ≤ ∑ C ∈ s, |u C * e C| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ C ∈ s, u C * |e C| := by
          refine Finset.sum_congr rfl (fun C hC => ?_)
          rw [abs_mul, abs_of_nonneg (hu C hC)]
      _ ≤ ∑ C ∈ s, u C * E := by
          refine Finset.sum_le_sum (fun C hC => ?_)
          exact mul_le_mul_of_nonneg_left (he C hC) (hu C hC)
      _ = H * E := by rw [← Finset.sum_mul, hH]
      _ = E * H := by ring
  have hterm2 : |(∑ C ∈ s, e C)| ≤ (s.card : ℝ) * E := by
    calc |(∑ C ∈ s, e C)|
        ≤ ∑ C ∈ s, |e C| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C ∈ s, E := Finset.sum_le_sum he
      _ = (s.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  have halg : (s.card : ℝ) * (δ * H + ∑ C ∈ s, u C * e C)
        - H * ((s.card : ℝ) * δ + ∑ C ∈ s, e C)
      = (s.card : ℝ) * (∑ C ∈ s, u C * e C) - H * (∑ C ∈ s, e C) := by ring
  rw [halg]
  calc |(s.card : ℝ) * (∑ C ∈ s, u C * e C) - H * (∑ C ∈ s, e C)|
      ≤ |(s.card : ℝ) * (∑ C ∈ s, u C * e C)| + |H * (∑ C ∈ s, e C)| := by
        have h := abs_sub_le ((s.card : ℝ) * (∑ C ∈ s, u C * e C)) (0 : ℝ)
          (H * (∑ C ∈ s, e C))
        simpa using h
    _ = (s.card : ℝ) * |(∑ C ∈ s, u C * e C)| + H * |(∑ C ∈ s, e C)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hcardnn, abs_of_nonneg hHnn]
    _ ≤ (s.card : ℝ) * (E * H) + H * ((s.card : ℝ) * E) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hterm1 hcardnn
        · exact mul_le_mul_of_nonneg_left hterm2 hHnn
    _ = 2 * ((s.card : ℝ) * E * H) := by ring

/-! ## 二、项目世界的三条「大项」引理 -/

section Project

variable [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)

/-- 实部对称性。 -/
theorem re_mul_conj_swap (z w : ℂ) :
    (z * (starRingEnd ℂ) w).re = (w * (starRingEnd ℂ) z).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- 抽象求和恒等式。 -/
theorem sum_re_mul_conj_sub' {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    (∑ x ∈ s, g x * (starRingEnd ℂ) (f x - g x)).re
      = (∑ x ∈ s, f x * (starRingEnd ℂ) (g x)).re
        - (∑ x ∈ s, g x * (starRingEnd ℂ) (g x)).re := by
  have hsplit : (∑ x ∈ s, g x * (starRingEnd ℂ) (f x - g x))
      = (∑ x ∈ s, g x * (starRingEnd ℂ) (f x))
        - (∑ x ∈ s, g x * (starRingEnd ℂ) (g x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_sub, mul_sub]
  have hsym : (∑ x ∈ s, g x * (starRingEnd ℂ) (f x)).re
      = (∑ x ∈ s, f x * (starRingEnd ℂ) (g x)).re := by
    rw [Complex.re_sum, Complex.re_sum]
    exact Finset.sum_congr rfl (fun x _ => re_mul_conj_swap (g x) (f x))
  rw [hsplit]
  rw [Complex.sub_re]
  rw [hsym]

/-- 逐类调和和非负。 -/
theorem uStd_nonneg' (q : Ideal (𝓞 K)) (T : ℕ) (C : rayClassGroupStd K q) :
    0 ≤ uStd K q T C := by
  rw [uStd_eq_sum_classFiberCount]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))

/-- 逐类 Abel 误差界（`B = gapB`）。 -/
theorem uStd_abel_error_uniform [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (hQbig : 8 * gapB K ≤ (Ideal.absNorm q : ℝ)) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (hcount : ∀ (C : rayClassGroupStd K q) (N : ℕ), 1 ≤ N →
      ‖(classCountStd K q C N : ℂ) - (moduleEMainCoeff (K := K) q : ℂ) * (N : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / (Ideal.absNorm q : ℝ)) + 1))
    {N : ℕ} (hXN : gapX K q ≤ N) (C : rayClassGroupStd K q) :
    |uStd K q N C - uStd K q (gapX K q) C
        - moduleEMainCoeff (K := K) q * Real.log ((N : ℝ) / (gapX K q : ℝ))|
      ≤ (K₀ + |moduleEMainCoeff (K := K) q|)
          * (256 * gapB K / (Ideal.absNorm q : ℝ)) := by
  have hX1 : 1 ≤ gapX K q := gapX_pos K hQbig
  have hQX : (Ideal.absNorm q : ℝ) ≤ 16 * gapB K * (gapX K q : ℝ) := by
    have h8 : (0 : ℝ) < 8 * gapB K := by
      have := gapB_pos K; linarith
    have hlt := gapX_real_lt_add_one K q
    unfold gapXreal at hlt
    have hlt' : (Ideal.absNorm q : ℝ) / (8 * gapB K) ≤ (gapX K q : ℝ) + 1 := le_of_lt hlt
    rw [div_le_iff₀ h8] at hlt'
    have hstep : (gapX K q : ℝ) + 1 ≤ 2 * (gapX K q : ℝ) := by
      have h1 : (1 : ℝ) ≤ (gapX K q : ℝ) := by exact_mod_cast hX1
      linarith
    nlinarith [hlt', hstep, h8]
  have h := uStd_abel_diff K hfin q hq K₀ hK₀ hcount (gapB K) (one_le_gapB K)
    hX1 hXN hQX C
  have harith : (K₀ + |moduleEMainCoeff (K := K) q|)
      * (16 * (16 * gapB K) / (Ideal.absNorm q : ℝ))
      = (K₀ + |moduleEMainCoeff (K := K) q|)
          * (256 * gapB K / (Ideal.absNorm q : ℝ)) := by ring
  rwa [harith] at h

/-- 非主特征上 `P_χ(N) − P_χ(X)` 收敛到 `R_χ(X)`。 -/
theorem tendsto_pchi_sub_pchi [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) {χ : RayCharStd K q}
    (hχ : χ ≠ 1) (X : ℕ) :
    Filter.Tendsto
      (fun N : ℕ => Pchi K (pinnedWStd K q χ) N - Pchi K (pinnedWStd K q χ) X)
      Filter.atTop (nhds (Rchi K (pinnedWStd K q χ) X)) := by
  have hE : Filter.Tendsto (fun T => Pchi K (pinnedWStd K q χ) T) Filter.atTop
      (nhds (LK K (pinnedWStd K q χ))) := (moduleEGap (K := K) hfin) q hq χ hχ
  have hconst : Filter.Tendsto (fun _ : ℕ => Pchi K (pinnedWStd K q χ) X) Filter.atTop
      (nhds (Pchi K (pinnedWStd K q χ) X)) := tendsto_const_nhds
  have h := hE.sub hconst
  simpa [Rchi] using h

/-- `I₂` 的截断和。 -/
noncomputable def hI2Term (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (N : ℕ) : ℝ :=
  (∑ χ ∈ nonPrincipalCharsStd K q hq,
      Pchi K (pinnedWStd K q χ) (gapX K q)
        * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N
            - Pchi K (pinnedWStd K q χ) (gapX K q))).re

/-- `I₂` 的极限表达式。 -/
noncomputable def hI2Limit (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : ℝ :=
  (∑ χ ∈ nonPrincipalCharsStd K q hq,
      Pchi K (pinnedWStd K q χ) (gapX K q)
        * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q))).re

/-- 大项世界的对角化：`hI2Term` 写成「逐类主项 − 主特征项」。 -/
theorem hI2Term_eq (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (N : ℕ) :
    hI2Term K q hq N
      = (rayClassNumberStd K q : ℝ) *
            (∑ C ∈ classesStd K q hq, uStd K q N C * uStd K q (gapX K q) C)
          - (rayClassNumberStd K q : ℝ) *
            (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C * uStd K q (gapX K q) C)
          - ((∑ C ∈ classesStd K q hq, uStd K q N C)
              * (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C)
            - (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C)
              * (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C)) := by
  unfold hI2Term
  rw [sum_re_mul_conj_sub']
  rw [I1_diagonalized_std K q hq (gapX K q) N]
  rw [I1_diagonalized_std K q hq (gapX K q) (gapX K q)]
  ring

/-- 大项世界的化简：把 `hI2Term` 写成「逐类尾项」形式。 -/
theorem hI2Term_eqH (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (N : ℕ) :
    hI2Term K q hq N
      = (rayClassNumberStd K q : ℝ) *
          (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C
            * (uStd K q N C - uStd K q (gapX K q) C))
        - (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C)
          * (∑ C ∈ classesStd K q hq,
              (uStd K q N C - uStd K q (gapX K q) C)) := by
  rw [hI2Term_eq]
  have hA : (∑ C ∈ classesStd K q hq, uStd K q N C * uStd K q (gapX K q) C)
      = (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C * uStd K q (gapX K q) C)
        + (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C
            * (uStd K q N C - uStd K q (gapX K q) C)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    ring
  have hB : (∑ C ∈ classesStd K q hq, uStd K q N C)
      = (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C)
        + (∑ C ∈ classesStd K q hq, (uStd K q N C - uStd K q (gapX K q) C)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    ring
  rw [hA, hB]
  ring

/-- `hI2Term` 收敛到 `hI2Limit`。 -/
theorem hI2Term_tendsto [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Filter.Tendsto (fun N => hI2Term K q hq N) Filter.atTop (nhds (hI2Limit K q hq)) := by
  have hsum := tendsto_finsetSum (s := nonPrincipalCharsStd K q hq)
    (f := fun (χ : RayCharStd K q) (N : ℕ) =>
      Pchi K (pinnedWStd K q χ) (gapX K q)
        * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N
            - Pchi K (pinnedWStd K q χ) (gapX K q)))
    (x := Filter.atTop)
    (a := fun χ => Pchi K (pinnedWStd K q χ) (gapX K q)
        * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q)))
    (fun χ hχ => ?_)
  · exact (Complex.continuous_re.tendsto
        (∑ χ ∈ nonPrincipalCharsStd K q hq,
          Pchi K (pinnedWStd K q χ) (gapX K q)
            * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q)))).comp hsum
  · exact Filter.Tendsto.const_mul _
      ((Complex.continuous_conj.tendsto _).comp
        (tendsto_pchi_sub_pchi K hfin q hq (mem_nonPrincipalCharsStd K q hq |>.mp hχ) (gapX K q)))


/-- **`I₂` 的估计**：存在与 `𝔮` 无关的常数 `C2 ≥ 0` 与阈值 `Q0 ≥ 2`。 -/
theorem hI2_exists_final [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            Pchi K (pinnedWStd K q χ) (gapX K q)
              * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q))).re|
          ≤ C2 * Real.log (Ideal.absNorm q : ℝ) := by
  classical
  obtain ⟨K₀, hK₀nn, hcount⟩ := classCountStd_bound_uniform K hfin
  obtain ⟨Chq, hChqpos, hHq⟩ := HqCoprime_le_log_cutoff (K := K)
  have hKpos : (0 : ℝ) < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  have hlampos : (0 : ℝ) < lambdaK K := lambdaK_pos K
  refine ⟨512 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K) * Chq, ?_,
    8 * BConst K * gapB K + 4, ?_, ?_⟩
  · have h1 : (0 : ℝ) < 512 * gapB K := by
      have := gapB_pos K; linarith
    have h2 : (0 : ℝ) < (classNumber K : ℝ) := hKpos
    have h3 : (0 : ℝ) < K₀ + lambdaK K := by linarith
    have h5 : (0 : ℝ) < 512 * gapB K * (classNumber K : ℝ) := mul_pos h1 h2
    have h6 : (0 : ℝ) < 512 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K) := mul_pos h5 h3
    exact le_of_lt (mul_pos h6 hChqpos)
  · have h1 := one_le_BConst K
    have h2 := one_le_gapB K
    have h3 : (0 : ℝ) ≤ BConst K := le_trans zero_le_one h1
    have hprod : (1 : ℝ) ≤ BConst K * gapB K := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ BConst K * gapB K := mul_le_mul h1 h2 zero_le_one h3
    nlinarith
  · intro q hq hQ0
    have hQ0big : 8 * BConst K * gapB K + 4 ≤ (Ideal.absNorm q : ℝ) := hQ0
    have h8g : 8 * gapB K ≤ (Ideal.absNorm q : ℝ) := by
      have h1 := one_le_BConst K
      have hg := gapB_pos K
      nlinarith [hQ0big, h1, hg]
    have hXQ0 : 8 * BConst K * (gapX K q : ℝ) < (Ideal.absNorm q : ℝ) :=
      gapX_uniqueness (K := K) (q := q) hq
    set Q : ℝ := (Ideal.absNorm q : ℝ) with hQdef
    have hQpos : 0 < Q := absNorm_pos_real K hq
    have hQne : Q ≠ 0 := ne_of_gt hQpos
    have hhq1 : (1 : ℝ) ≤ (rayClassNumberStd K q : ℝ) := by
      haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
      haveI : Nonempty (rayClassGroupStd K q) := ⟨1⟩
      have hpos : 0 < rayClassNumberStd K q := Nat.card_pos
      exact_mod_cast (Nat.succ_le_of_lt hpos)
    have hprod8 : (0 : ℝ) ≤ 8 * BConst K * gapB K := by
      have h1 : (0 : ℝ) ≤ 8 * BConst K := by
        have := one_le_BConst K; linarith
      exact mul_nonneg h1 (le_of_lt (gapB_pos K))
    have hQ2 : 2 ≤ Q := by rw [hQdef]; linarith
    have hQ4 : (4 : ℝ) ≤ Q := by rw [hQdef]; linarith
    have hX1 : 1 ≤ gapX K q := gapX_pos K h8g
    have hXQle : (gapX K q : ℝ) ≤ Q := by
      rw [hQdef]; exact gapX_le_norm K hQ2
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)]
      exact le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))
    have hlog1 : (1 : ℝ) ≤ Real.log Q := by
      have hle : Real.log 4 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ4
      linarith
    have hlog0 : (0 : ℝ) ≤ Real.log Q := by linarith
    -- `H_𝔮(X) ≤ C log Q`
    have hHqX : HqCoprime K q (gapX K q) ≤ Chq * Real.log Q := by
      have hcond1 : 1 ≤ Real.log (Ideal.absNorm q : ℝ) := by rw [← hQdef]; exact hlog1
      have hcond2 : (gapX K q : ℝ) ≤ (Ideal.absNorm q : ℝ) * Real.log (Ideal.absNorm q : ℝ) ^ 4 := by
        rw [← hQdef]
        have hpow : Real.log Q ≤ Real.log Q ^ 4 := by
          nlinarith [sq_nonneg (Real.log Q), sq_nonneg (Real.log Q - 1)]
        calc (gapX K q : ℝ) ≤ Q := hXQle
          _ ≤ Q * Real.log Q ^ 4 := by nlinarith [hQpos, hpow, hlog0]
      have h := hHq q (gapX K q) hcond1 hX1 hcond2
      rwa [← hQdef] at h
    -- `0 < |c_𝔮| ≤ λ_K`
    have hphiQ : (eulerPhi K q : ℝ) ≤ Q := by
      rw [hQdef]; exact_mod_cast eulerPhi_le_absNorm K q hq
    have hphi0 : (0 : ℝ) < (eulerPhi K q : ℝ) := by exact_mod_cast eulerPhi_pos K q hq
    have hhq0 : (0 : ℝ) < (rayClassNumberStd K q : ℝ) := lt_of_lt_of_le zero_lt_one hhq1
    have hc0 : 0 < moduleEMainCoeff (K := K) q := by
      unfold moduleEMainCoeff
      exact div_pos (mul_pos hlampos hphi0) (mul_pos hhq0 hQpos)
    have hcpos : (0 : ℝ) < |moduleEMainCoeff (K := K) q| := by
      rwa [abs_of_pos hc0]
    have hc_le : |moduleEMainCoeff (K := K) q| ≤ lambdaK K := by
      rw [abs_of_pos hc0]
      have h1 : lambdaK K * (eulerPhi K q : ℝ) ≤ lambdaK K * Q :=
        mul_le_mul_of_nonneg_left hphiQ hlampos.le
      have h2 : lambdaK K * Q ≤ lambdaK K * ((rayClassNumberStd K q : ℝ) * Q) := by
        apply mul_le_mul_of_nonneg_left _ hlampos.le
        nlinarith [hQpos, hhq1]
      unfold moduleEMainCoeff
      rw [div_le_iff₀ (mul_pos hhq0 hQpos)]
      linarith
    -- 统一的 Abel 误差界
    set E : ℝ := (K₀ + |moduleEMainCoeff (K := K) q|) * (256 * gapB K / Q) with hEdef
    have hEpos : 0 < E := by
      rw [hEdef]
      have h1 : (0 : ℝ) < K₀ + |moduleEMainCoeff (K := K) q| := by nlinarith
      have h2 : (0 : ℝ) < 256 * gapB K / Q := by
        apply div_pos _ hQpos
        exact mul_pos (by norm_num) (gapB_pos K)
      exact mul_pos h1 h2
    have hQE : Q * E ≤ (K₀ + lambdaK K) * (256 * gapB K) := by
      rw [hEdef]
      have h1 : K₀ + |moduleEMainCoeff (K := K) q| ≤ K₀ + lambdaK K := by linarith
      have h2 : (0 : ℝ) ≤ 256 * gapB K := by
        have := gapB_pos K; linarith
      calc Q * ((K₀ + |moduleEMainCoeff (K := K) q|) * (256 * gapB K / Q))
          = (K₀ + |moduleEMainCoeff (K := K) q|) * (256 * gapB K) := by field_simp
        _ ≤ (K₀ + lambdaK K) * (256 * gapB K) := mul_le_mul_of_nonneg_right h1 h2
    -- 逐点界
    have hbound : ∀ N : ℕ, gapX K q ≤ N → |hI2Term K q hq N|
        ≤ 512 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K) * Chq * Real.log Q := by
      intro N hN
      rw [hI2Term_eqH K q hq N]
      set H : ℝ := ∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C with hHdef
      set δ : ℝ := moduleEMainCoeff (K := K) q * Real.log ((N : ℝ) / (gapX K q : ℝ)) with hδdef
      set e : rayClassGroupStd K q → ℝ :=
        fun C => (uStd K q N C - uStd K q (gapX K q) C) - δ with hedef
      have hHnn : 0 ≤ H := by
        rw [hHdef]
        exact Finset.sum_nonneg (fun C _ => uStd_nonneg' K q (gapX K q) C)
      have hHsum : H = HqCoprime K q (gapX K q) := by
        rw [hHdef]; exact sum_uStd_eq_HqCoprime K q hq (gapX K q)
      have hv : ∀ C, uStd K q N C - uStd K q (gapX K q) C = δ + e C := by
        intro C; rw [hedef]; ring
      have he : ∀ C ∈ classesStd K q hq, |e C| ≤ E := by
        intro C _
        rw [hedef, hδdef]
        exact uStd_abel_error_uniform K hfin q hq h8g K₀ hK₀nn (hcount q hq) hN C
      have hsumuv : (∑ C ∈ classesStd K q hq,
            uStd K q (gapX K q) C * (uStd K q N C - uStd K q (gapX K q) C))
          = ∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C * (δ + e C) :=
        Finset.sum_congr rfl (fun C _ => by rw [hv C])
      have hsumv : (∑ C ∈ classesStd K q hq, (uStd K q N C - uStd K q (gapX K q) C))
          = ∑ C ∈ classesStd K q hq, (δ + e C) :=
        Finset.sum_congr rfl (fun C _ => hv C)
      have hcardq : ((classesStd K q hq).card : ℝ) = (rayClassNumberStd K q : ℝ) := by
        haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
        haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
        have huniv : classesStd K q hq = Finset.univ :=
          Finset.eq_univ_of_forall (fun C => mem_classesStd K q hq C)
        rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
        rfl
      have hkey : |((classesStd K q hq).card : ℝ) *
              (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C * (δ + e C))
            - H * (∑ C ∈ classesStd K q hq, (δ + e C))|
          ≤ 2 * (((classesStd K q hq).card : ℝ) * E * H) := by
        have := hI2_alg_bound (s := classesStd K q hq)
          (u := fun C => uStd K q (gapX K q) C) (e := e) (δ := δ) (E := E) (H := H)
          (fun C _ => uStd_nonneg' K q (gapX K q) C) hHdef.symm hHnn he (le_of_lt hEpos)
        exact this
      rw [hsumuv, hsumv, ← hcardq]
      -- 常数合并
      have hHle : H ≤ Chq * Real.log Q := by rw [hHsum]; exact hHqX
      have hhq' : (rayClassNumberStd K q : ℝ) ≤ (classNumber K : ℝ) * Q := by
        rw [hQdef]; exact rayClassNumberStd_le K hfin q hq
      have hEbnn : 0 ≤ E := le_of_lt hEpos
      have hqE : (rayClassNumberStd K q : ℝ) * E
          ≤ (classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K)) := by
        calc (rayClassNumberStd K q : ℝ) * E
            ≤ ((classNumber K : ℝ) * Q) * E := mul_le_mul_of_nonneg_right hhq' hEbnn
          _ = (classNumber K : ℝ) * (Q * E) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hQE (Nat.cast_nonneg _)
      calc |((classesStd K q hq).card : ℝ) *
              (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C * (δ + e C))
            - H * (∑ C ∈ classesStd K q hq, (δ + e C))|
          ≤ 2 * (((classesStd K q hq).card : ℝ) * E * H) := by simpa only [] using hkey
        _ = 2 * ((rayClassNumberStd K q : ℝ) * E * H) := by rw [hcardq]
        _ ≤ 2 * ((classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K))) * (Chq * Real.log Q) := by
            have hstep1 : 2 * ((rayClassNumberStd K q : ℝ) * E * H)
                ≤ 2 * ((classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K))) * H := by
              have h2 : (0 : ℝ) ≤ 2 * H := by linarith
              nlinarith [hqE]
            have hstep2 : 2 * ((classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K))) * H
                ≤ 2 * ((classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K))) * (Chq * Real.log Q) := by
              apply mul_le_mul_of_nonneg_left hHle
              have h1 : (0:ℝ) < (classNumber K : ℝ) := hKpos
              have h2 : (0:ℝ) < K₀ + lambdaK K := by linarith
              have h3 : (0:ℝ) < 256 * gapB K := by
                have := gapB_pos K; linarith
              have h4 : (0:ℝ) < (classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K)) :=
                mul_pos h1 (mul_pos h2 h3)
              positivity
            linarith
        _ = 512 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K) * Chq * Real.log Q := by ring
    -- 取极限
    have habs_tendsto : Filter.Tendsto (fun N => |hI2Term K q hq N|) Filter.atTop
        (nhds |hI2Limit K q hq|) :=
      (continuous_abs.tendsto _).comp (hI2Term_tendsto K hfin q hq)
    have hevent : ∀ᶠ N : ℕ in Filter.atTop, |hI2Term K q hq N|
        ≤ 512 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K) * Chq * Real.log Q :=
      Filter.eventually_atTop.mpr ⟨gapX K q, fun N hN => hbound N hN⟩
    have hlim := le_of_tendsto habs_tendsto hevent
    rw [hQdef] at hlim
    simpa [hI2Limit] using hlim

end Project

/-! ## 四、`I₃` 的估计（由 `I₂` 的复共轭对称性直接得到） -/

section H3

variable [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)

/-- **`I₃` 的估计**：与 `I₂` 同一常数。 -/
theorem hI3_exists_final [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C3 : ℝ, 0 ≤ C3 ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            Rchi K (pinnedWStd K q χ) (gapX K q)
              * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q))).re|
          ≤ C3 * Real.log (Ideal.absNorm q : ℝ) := by
  obtain ⟨C2, hC2, Q0, hQ0, hI2⟩ := hI2_exists_final (K := K) hfin
  refine ⟨C2, hC2, Q0, hQ0, ?_⟩
  intro q hq hQ
  have hsym : (∑ χ ∈ nonPrincipalCharsStd K q hq,
        Rchi K (pinnedWStd K q χ) (gapX K q)
          * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q))).re
      = (∑ χ ∈ nonPrincipalCharsStd K q hq,
        Pchi K (pinnedWStd K q χ) (gapX K q)
          * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q))).re := by
    rw [Complex.re_sum, Complex.re_sum]
    exact Finset.sum_congr rfl (fun χ _ => re_mul_conj_swap _ _)
  rw [hsym]
  exact hI2 q hq hQ

end H3

/-! ## 五、`I₄` 的估计（`Σ_χ ‖R_χ(X)‖²` 的界） -/

section H4

variable [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)

/-- 纯实数世界的 `I₄` 代数恒等式：`δ` 的公共项抵消。 -/
theorem hI4_delta_cancel {ι : Type*} (s : Finset ι) (v e : ι → ℝ) (δ hq' : ℝ)
    (hcard : ((s.card : ℕ) : ℝ) = hq') (hv : ∀ C, v C = δ + e C) :
    hq' * (∑ C ∈ s, v C ^ 2) - (∑ C ∈ s, v C) ^ 2
      = hq' * (∑ C ∈ s, e C ^ 2) - (∑ C ∈ s, e C) ^ 2 := by
  classical
  have h1 : (∑ C ∈ s, v C ^ 2)
      = hq' * δ ^ 2 + 2 * δ * (∑ C ∈ s, e C) + (∑ C ∈ s, e C ^ 2) := by
    rw [show (∑ C ∈ s, v C ^ 2) = ∑ C ∈ s, (δ + e C) ^ 2 from
      Finset.sum_congr rfl (fun C _ => by rw [hv C])]
    rw [show (∑ C ∈ s, (δ + e C) ^ 2) = ∑ C ∈ s, (δ ^ 2 + 2 * δ * e C + (e C) ^ 2) from
      Finset.sum_congr rfl (fun C _ => by ring)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, hcard]
  have h2 : (∑ C ∈ s, v C) = hq' * δ + (∑ C ∈ s, e C) := by
    rw [show (∑ C ∈ s, v C) = ∑ C ∈ s, (δ + e C) from
      Finset.sum_congr rfl (fun C _ => hv C)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [h1, h2]
  ring

/-- 纯实数世界的 `I₄` 放缩。 -/
theorem hI4_alg_bound {ι : Type*} (s : Finset ι) (e : ι → ℝ) (E : ℝ)
    (he : ∀ C ∈ s, |e C| ≤ E) (hEnn : 0 ≤ E) :
    |((s.card : ℝ) * (∑ C ∈ s, e C ^ 2) - (∑ C ∈ s, e C) ^ 2)|
      ≤ 2 * ((s.card : ℝ) * E) ^ 2 := by
  classical
  have hcardnn : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ∑ C ∈ s, e C ^ 2 := Finset.sum_nonneg (fun C _ => sq_nonneg (e C))
  have h2 : (∑ C ∈ s, e C ^ 2) ≤ (s.card : ℝ) * E ^ 2 := by
    calc (∑ C ∈ s, e C ^ 2) ≤ ∑ C ∈ s, E ^ 2 := by
          refine Finset.sum_le_sum (fun C hC => ?_)
          have h := he C hC
          have hS := abs_le.mp h
          nlinarith [hS.1, hS.2, hEnn]
      _ = (s.card : ℝ) * E ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : |(∑ C ∈ s, e C)| ≤ (s.card : ℝ) * E := by
    calc |(∑ C ∈ s, e C)| ≤ ∑ C ∈ s, |e C| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C ∈ s, E := Finset.sum_le_sum he
      _ = (s.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
  have hAnn : (0 : ℝ) ≤ (s.card : ℝ) * E := mul_nonneg hcardnn hEnn
  have h4 : ((∑ C ∈ s, e C)) ^ 2 ≤ ((s.card : ℝ) * E) ^ 2 := by
    have hS := abs_le.mp h3
    nlinarith [hS.1, hS.2, hAnn]
  calc |((s.card : ℝ) * (∑ C ∈ s, e C ^ 2) - (∑ C ∈ s, e C) ^ 2)|
      ≤ |((s.card : ℝ) * (∑ C ∈ s, e C ^ 2))| + |((∑ C ∈ s, e C) ^ 2)| := by
        have h := abs_sub_le ((s.card : ℝ) * (∑ C ∈ s, e C ^ 2)) (0 : ℝ)
          ((∑ C ∈ s, e C) ^ 2)
        simpa using h
    _ = (s.card : ℝ) * (∑ C ∈ s, e C ^ 2) + ((∑ C ∈ s, e C) ^ 2) := by
        rw [abs_of_nonneg (mul_nonneg hcardnn h1), abs_of_nonneg (sq_nonneg _)]
    _ ≤ (s.card : ℝ) * ((s.card : ℝ) * E ^ 2) + ((s.card : ℝ) * E) ^ 2 := by
        nlinarith [h2, h4]
    _ = 2 * ((s.card : ℝ) * E) ^ 2 := by ring

/-- 纯实数世界的 `I₄` 代数恒等式（主项 `−2` 交叉项）。 -/
theorem hI4_alg {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (hq' : ℝ) :
    hq' * (∑ C ∈ s, (u C + v C) ^ 2) - (∑ C ∈ s, (u C + v C)) ^ 2
        - 2 * (hq' * ((∑ C ∈ s, u C ^ 2) + (∑ C ∈ s, v C * u C))
              - (∑ C ∈ s, (u C + v C)) * (∑ C ∈ s, u C))
        + (hq' * (∑ C ∈ s, u C ^ 2) - (∑ C ∈ s, u C) ^ 2)
      = hq' * (∑ C ∈ s, v C ^ 2) - (∑ C ∈ s, v C) ^ 2 := by
  classical
  have e1 : (∑ C ∈ s, (u C + v C) ^ 2)
      = (∑ C ∈ s, u C ^ 2) + 2 * (∑ C ∈ s, v C * u C) + (∑ C ∈ s, v C ^ 2) := by
    rw [show (∑ C ∈ s, (u C + v C) ^ 2) = ∑ C ∈ s, (u C ^ 2 + 2 * (v C * u C) + v C ^ 2) from
      Finset.sum_congr rfl (fun C _ => by ring)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e2 : (∑ C ∈ s, (u C + v C)) = (∑ C ∈ s, u C) + (∑ C ∈ s, v C) :=
    Finset.sum_add_distrib
  rw [e1, e2]
  ring

/-- `I₄` 的截断和：`Σ_χ ‖P_χ(N) − P_χ(X)‖²`。 -/
noncomputable def hI4Term (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (N : ℕ) : ℝ :=
  (∑ χ ∈ nonPrincipalCharsStd K q hq,
      (Pchi K (pinnedWStd K q χ) N - Pchi K (pinnedWStd K q χ) (gapX K q))
        * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N
            - Pchi K (pinnedWStd K q χ) (gapX K q))).re

/-- `I₄` 的极限表达式：`Σ_χ ‖R_χ(X)‖²`。 -/
noncomputable def hI4Limit (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : ℝ :=
  (∑ χ ∈ nonPrincipalCharsStd K q hq,
      Rchi K (pinnedWStd K q χ) (gapX K q)
        * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q))).re

/-- `hI4Term` 收敛到 `hI4Limit`。 -/
theorem hI4Term_tendsto [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Filter.Tendsto (fun N => hI4Term K q hq N) Filter.atTop (nhds (hI4Limit K q hq)) := by
  have hsum := tendsto_finsetSum (s := nonPrincipalCharsStd K q hq)
    (f := fun (χ : RayCharStd K q) (N : ℕ) =>
      (Pchi K (pinnedWStd K q χ) N - Pchi K (pinnedWStd K q χ) (gapX K q))
        * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N
            - Pchi K (pinnedWStd K q χ) (gapX K q)))
    (x := Filter.atTop)
    (a := fun χ => Rchi K (pinnedWStd K q χ) (gapX K q)
        * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q)))
    (fun χ hχ => ?_)
  · exact (Complex.continuous_re.tendsto
        (∑ χ ∈ nonPrincipalCharsStd K q hq,
          Rchi K (pinnedWStd K q χ) (gapX K q)
            * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q)))).comp hsum
  · exact (continuous_id.mul Complex.continuous_conj).tendsto _
      |>.comp (tendsto_pchi_sub_pchi K hfin q hq
        (mem_nonPrincipalCharsStd K q hq |>.mp hχ) (gapX K q))

/-- 逐 `N` 的对角化：`hI4Term` 化成逐类平方和。 -/
theorem hI4Term_eq (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (N : ℕ) :
    hI4Term K q hq N
      = (rayClassNumberStd K q : ℝ) *
          (∑ C ∈ classesStd K q hq, (uStd K q N C - uStd K q (gapX K q) C) ^ 2)
        - (∑ C ∈ classesStd K q hq, (uStd K q N C - uStd K q (gapX K q) C)) ^ 2 := by
  unfold hI4Term
  -- 展开成四项
  have hsum : (∑ χ ∈ nonPrincipalCharsStd K q hq,
        (Pchi K (pinnedWStd K q χ) N - Pchi K (pinnedWStd K q χ) (gapX K q))
          * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N
              - Pchi K (pinnedWStd K q χ) (gapX K q)))
      = (∑ χ ∈ nonPrincipalCharsStd K q hq,
          Pchi K (pinnedWStd K q χ) N * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N))
        - (∑ χ ∈ nonPrincipalCharsStd K q hq,
          Pchi K (pinnedWStd K q χ) N * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q)))
        - (∑ χ ∈ nonPrincipalCharsStd K q hq,
          Pchi K (pinnedWStd K q χ) (gapX K q) * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N))
        + (∑ χ ∈ nonPrincipalCharsStd K q hq,
          Pchi K (pinnedWStd K q χ) (gapX K q)
            * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q))) := by
    rw [show (∑ χ ∈ nonPrincipalCharsStd K q hq,
        (Pchi K (pinnedWStd K q χ) N - Pchi K (pinnedWStd K q χ) (gapX K q))
          * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N
              - Pchi K (pinnedWStd K q χ) (gapX K q)))
        = ∑ χ ∈ nonPrincipalCharsStd K q hq,
          (Pchi K (pinnedWStd K q χ) N * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N)
            - Pchi K (pinnedWStd K q χ) N
                * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q))
            - Pchi K (pinnedWStd K q χ) (gapX K q)
                * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N)
            + Pchi K (pinnedWStd K q χ) (gapX K q)
                * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q))) from
      Finset.sum_congr rfl (fun χ _ => by rw [map_sub]; ring)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum]
  rw [Complex.add_re, Complex.sub_re, Complex.sub_re]
  -- `P_N conj P_X` 与 `P_X conj P_N` 的实部相等
  have hBC : (∑ χ ∈ nonPrincipalCharsStd K q hq,
        Pchi K (pinnedWStd K q χ) (gapX K q) * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) N)).re
      = (∑ χ ∈ nonPrincipalCharsStd K q hq,
        Pchi K (pinnedWStd K q χ) N
          * (starRingEnd ℂ) (Pchi K (pinnedWStd K q χ) (gapX K q))).re := by
    rw [Complex.re_sum, Complex.re_sum]
    exact Finset.sum_congr rfl (fun χ _ => re_mul_conj_swap _ _)
  rw [hBC]
  rw [I1_diagonalized_std K q hq N N]
  rw [I1_diagonalized_std K q hq (gapX K q) (gapX K q)]
  rw [I1_diagonalized_std K q hq (gapX K q) N]
  -- 化成 `hI4_alg` 的形式
  set v : rayClassGroupStd K q → ℝ :=
    fun C => uStd K q N C - uStd K q (gapX K q) C with hvdef
  have huN : ∀ C, uStd K q N C = uStd K q (gapX K q) C + v C := by
    intro C; rw [hvdef]; ring
  have h1 : (∑ C ∈ classesStd K q hq, uStd K q N C * uStd K q N C)
      = ∑ C ∈ classesStd K q hq, (uStd K q (gapX K q) C + v C) ^ 2 := by
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [huN C]; ring
  have h2 : (∑ C ∈ classesStd K q hq, uStd K q N C)
      = ∑ C ∈ classesStd K q hq, (uStd K q (gapX K q) C + v C) :=
    Finset.sum_congr rfl (fun C _ => huN C)
  have h3 : (∑ C ∈ classesStd K q hq, uStd K q N C * uStd K q (gapX K q) C)
      = (∑ C ∈ classesStd K q hq, uStd K q (gapX K q) C ^ 2)
        + (∑ C ∈ classesStd K q hq, v C * uStd K q (gapX K q) C) := by
    rw [show (∑ C ∈ classesStd K q hq, uStd K q N C * uStd K q (gapX K q) C)
        = ∑ C ∈ classesStd K q hq,
            (uStd K q (gapX K q) C * uStd K q (gapX K q) C
              + v C * uStd K q (gapX K q) C) from
      Finset.sum_congr rfl (fun C _ => by rw [huN C]; ring)]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun C _ => by ring)
  rw [h1, h2, h3]
  rw [← hI4_alg (classesStd K q hq) (fun C => uStd K q (gapX K q) C) v
    (rayClassNumberStd K q : ℝ)]
  ring

/-- **`I₄` 的估计**：`C4 = 2·(256·B·h_K·(K₀+λ_K))²`，与 `𝔮` 无关。 -/
theorem hI4_exists_final [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C4 : ℝ, 0 ≤ C4 ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (q : Ideal (𝓞 K)) (hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
        |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            Rchi K (pinnedWStd K q χ) (gapX K q)
              * (starRingEnd ℂ) (Rchi K (pinnedWStd K q χ) (gapX K q))).re|
          ≤ C4 * Real.log (Ideal.absNorm q : ℝ) := by
  classical
  obtain ⟨K₀, hK₀nn, hcount⟩ := classCountStd_bound_uniform K hfin
  have hKpos : (0 : ℝ) < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  have hlampos : (0 : ℝ) < lambdaK K := lambdaK_pos K
  refine ⟨2 * (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K)) ^ 2, ?_,
    8 * BConst K * gapB K + 4, ?_, ?_⟩
  · positivity
  · have h1 := one_le_BConst K
    have h2 := one_le_gapB K
    have h3 : (0 : ℝ) ≤ BConst K := le_trans zero_le_one h1
    have hprod : (1 : ℝ) ≤ BConst K * gapB K := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ BConst K * gapB K := mul_le_mul h1 h2 zero_le_one h3
    nlinarith
  · intro q hq hQ0
    have hQ0big : 8 * BConst K * gapB K + 4 ≤ (Ideal.absNorm q : ℝ) := hQ0
    have h8g : 8 * gapB K ≤ (Ideal.absNorm q : ℝ) := by
      have h1 := one_le_BConst K
      have hg := gapB_pos K
      nlinarith [hQ0big, h1, hg]
    set Q : ℝ := (Ideal.absNorm q : ℝ) with hQdef
    have hQpos : 0 < Q := absNorm_pos_real K hq
    have hprod8 : (0 : ℝ) ≤ 8 * BConst K * gapB K := by
      have h1 : (0 : ℝ) ≤ 8 * BConst K := by
        have := one_le_BConst K; linarith
      exact mul_nonneg h1 (le_of_lt (gapB_pos K))
    have hQ2 : 2 ≤ Q := by rw [hQdef]; linarith
    have hQ4 : (4 : ℝ) ≤ Q := by rw [hQdef]; linarith
    have hX1 : 1 ≤ gapX K q := gapX_pos K h8g
    have hlog1 : (1 : ℝ) ≤ Real.log Q := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)]
        exact le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))
      have hle : Real.log 4 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ4
      linarith
    have hlog0 : (0 : ℝ) ≤ Real.log Q := by linarith
    have hhq1 : (1 : ℝ) ≤ (rayClassNumberStd K q : ℝ) := by
      haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
      haveI : Nonempty (rayClassGroupStd K q) := ⟨1⟩
      have hpos : 0 < rayClassNumberStd K q := Nat.card_pos
      exact_mod_cast (Nat.succ_le_of_lt hpos)
    have hhhq0 : (0 : ℝ) < (rayClassNumberStd K q : ℝ) := lt_of_lt_of_le zero_lt_one hhq1
    have hc_le : |moduleEMainCoeff (K := K) q| ≤ lambdaK K := by
      have hc0 : 0 ≤ moduleEMainCoeff (K := K) q := by
        unfold moduleEMainCoeff; positivity
      rw [abs_of_nonneg hc0]
      unfold moduleEMainCoeff
      have hphiQ : (eulerPhi K q : ℝ) ≤ Q := by
        rw [hQdef]; exact_mod_cast eulerPhi_le_absNorm K q hq
      have hden : (0 : ℝ) < (rayClassNumberStd K q : ℝ) * Q := mul_pos hhhq0 hQpos
      rw [div_le_iff₀ hden]
      have h1 : lambdaK K * (eulerPhi K q : ℝ) ≤ lambdaK K * Q :=
        mul_le_mul_of_nonneg_left hphiQ hlampos.le
      have h2 : lambdaK K * Q ≤ lambdaK K * ((rayClassNumberStd K q : ℝ) * Q) := by
        apply mul_le_mul_of_nonneg_left _ hlampos.le
        nlinarith [hQpos, hhq1]
      linarith
    have hcpos : (0 : ℝ) < |moduleEMainCoeff (K := K) q| := by
      have hphi0 : (0 : ℝ) < (eulerPhi K q : ℝ) := by exact_mod_cast eulerPhi_pos K q hq
      have hc0 : 0 < moduleEMainCoeff (K := K) q := by
        unfold moduleEMainCoeff
        exact div_pos (mul_pos hlampos hphi0) (mul_pos hhhq0 hQpos)
      rwa [abs_of_pos hc0]
    set E : ℝ := (K₀ + |moduleEMainCoeff (K := K) q|) * (256 * gapB K / Q) with hEdef
    have hEpos : 0 < E := by
      rw [hEdef]
      have h1 : (0 : ℝ) < K₀ + |moduleEMainCoeff (K := K) q| := by nlinarith [hK₀nn, hcpos]
      have h2 : (0 : ℝ) < 256 * gapB K / Q := by
        apply div_pos _ hQpos
        exact mul_pos (by norm_num) (gapB_pos K)
      exact mul_pos h1 h2
    have hQE : Q * E ≤ (K₀ + lambdaK K) * (256 * gapB K) := by
      rw [hEdef]
      have h1 : K₀ + |moduleEMainCoeff (K := K) q| ≤ K₀ + lambdaK K := by linarith
      have h2 : (0 : ℝ) ≤ 256 * gapB K := by
        have := gapB_pos K; linarith
      calc Q * ((K₀ + |moduleEMainCoeff (K := K) q|) * (256 * gapB K / Q))
          = (K₀ + |moduleEMainCoeff (K := K) q|) * (256 * gapB K) := by field_simp
        _ ≤ (K₀ + lambdaK K) * (256 * gapB K) := mul_le_mul_of_nonneg_right h1 h2
    -- 逐点界
    have hbound : ∀ N : ℕ, gapX K q ≤ N → |hI4Term K q hq N|
        ≤ 2 * (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K)) ^ 2 *
            Real.log Q := by
      intro N hN
      rw [hI4Term_eq K q hq N]
      set v : rayClassGroupStd K q → ℝ :=
        fun C => uStd K q N C - uStd K q (gapX K q) C with hvdef
      set δ : ℝ := moduleEMainCoeff (K := K) q * Real.log ((N : ℝ) / (gapX K q : ℝ)) with hδdef
      set e : rayClassGroupStd K q → ℝ := fun C => v C - δ with hedef
      have hcardq : ((classesStd K q hq).card : ℝ) = (rayClassNumberStd K q : ℝ) := by
        haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
        haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
        have huniv : classesStd K q hq = Finset.univ :=
          Finset.eq_univ_of_forall (fun C => mem_classesStd K q hq C)
        rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
        rfl
      have hveq : ∀ C, v C = δ + e C := by
        intro C; rw [hedef]; ring
      have he : ∀ C ∈ classesStd K q hq, |e C| ≤ E := by
        intro C _
        rw [hedef, hvdef, hδdef]
        exact uStd_abel_error_uniform K hfin q hq h8g K₀ hK₀nn (hcount q hq) hN C
      have hcancel := hI4_delta_cancel (classesStd K q hq) v e δ
        (rayClassNumberStd K q : ℝ) hcardq hveq
      rw [hcancel]
      rw [← hcardq]
      have hkey := hI4_alg_bound (classesStd K q hq) e E he (le_of_lt hEpos)
      have hqE : (rayClassNumberStd K q : ℝ) * E
          ≤ (classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K)) := by
        have hhq' : (rayClassNumberStd K q : ℝ) ≤ (classNumber K : ℝ) * Q := by
          rw [hQdef]; exact rayClassNumberStd_le K hfin q hq
        calc (rayClassNumberStd K q : ℝ) * E
            ≤ ((classNumber K : ℝ) * Q) * E :=
              mul_le_mul_of_nonneg_right hhq' (le_of_lt hEpos)
          _ = (classNumber K : ℝ) * (Q * E) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hQE (Nat.cast_nonneg _)
      have hcardq' : ((classesStd K q hq).card : ℝ) = (rayClassNumberStd K q : ℝ) := hcardq
      calc |((classesStd K q hq).card : ℝ) * (∑ C ∈ classesStd K q hq, e C ^ 2)
              - (∑ C ∈ classesStd K q hq, e C) ^ 2|
          ≤ 2 * (((classesStd K q hq).card : ℝ) * E) ^ 2 := hkey
        _ = 2 * ((rayClassNumberStd K q : ℝ) * E) ^ 2 := by rw [hcardq]
        _ ≤ 2 * ((classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K))) ^ 2 := by
            have hEbnn : 0 ≤ E := le_of_lt hEpos
            have h : 0 ≤ (rayClassNumberStd K q : ℝ) * E :=
              mul_nonneg (Nat.cast_nonneg _) hEbnn
            nlinarith [hqE]
        _ = 2 * (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K)) ^ 2 := by ring
        _ ≤ 2 * (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K)) ^ 2 * Real.log Q := by
            have hbase : (0 : ℝ) ≤ 2 * (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K)) ^ 2 := by
              positivity
            nlinarith [hbase, hlog1]
    -- 取极限
    have habs_tendsto : Filter.Tendsto (fun N => |hI4Term K q hq N|) Filter.atTop
        (nhds |hI4Limit K q hq|) :=
      (continuous_abs.tendsto _).comp (hI4Term_tendsto K hfin q hq)
    have hevent : ∀ᶠ N : ℕ in Filter.atTop, |hI4Term K q hq N|
        ≤ 2 * (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K)) ^ 2 * Real.log Q :=
      Filter.eventually_atTop.mpr ⟨gapX K q, fun N hN => hbound N hN⟩
    have hlim := le_of_tendsto habs_tendsto hevent
    rw [hQdef] at hlim
    simpa [hI4Limit] using hlim

end H4

/-! ## 六、装配 `StdSection5Data` 与最终定理 -/

section Assemble

variable [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)

/-- 四索引理 → 第 5 节数据包（取 `X = Y = ⌈N𝔮/(8B)⌉` 的截断）。 -/
theorem stdFinalGap_of_hI [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    StdFinalGap K := by
  intro _hTC _hfin
  obtain ⟨C1, hC1, Q01, hQ01, hI1⟩ := hI1_exists (K := K) hfin
  obtain ⟨C2, hC2, Q02, hQ02, hI2⟩ := hI2_exists_final (K := K) hfin
  obtain ⟨C3, hC3, Q03, hQ03, hI3⟩ := hI3_exists_final (K := K) hfin
  obtain ⟨C4, hC4, Q04, hQ04, hI4⟩ := hI4_exists_final (K := K) hfin
  -- 四个阈值的最大值
  set M2 : ℝ := max Q01 (max Q02 (max Q03 Q04)) with hM2
  set Q0 : ℝ := max 2 M2 with hQ0
  have hQ01le : Q01 ≤ Q0 := by
    rw [hQ0, hM2]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hQ02le : Q02 ≤ Q0 := by
    rw [hQ0, hM2]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hQ03le : Q03 ≤ Q0 := by
    rw [hQ0, hM2]
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)
  have hQ04le : Q04 ≤ Q0 := by
    rw [hQ0, hM2]
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)
  refine ⟨{
    X := 0
    Y := 0
    PX := fun q χ => Pchi K (pinnedWStd K q χ) (gapX K q)
    PY := fun q χ => Pchi K (pinnedWStd K q χ) (gapX K q)
    RX := fun q χ => Rchi K (pinnedWStd K q χ) (gapX K q)
    RY := fun q χ => Rchi K (pinnedWStd K q χ) (gapX K q)
    C1 := C1
    C2 := C2
    C3 := C3
    C4 := C4
    Q0 := Q0
    hC1 := hC1
    hC2 := hC2
    hC3 := hC3
    hC4 := hC4
    hQ0 := le_max_left _ _
    hY := fun q hq χ hχ => LK_eq_Pchi_add_Rchi K (pinnedWStd K q χ) (gapX K q)
    hXc := fun q hq χ hχ => by
      rw [LK_eq_Pchi_add_Rchi K (pinnedWStd K q χ) (gapX K q), map_add]
    hI1 := fun q hq hQ => hI1 q hq (le_trans hQ01le hQ)
    hI2 := fun q hq hQ => hI2 q hq (le_trans hQ02le hQ)
    hI3 := fun q hq hQ => hI3 q hq (le_trans hQ03le hQ)
    hI4 := fun q hq hQ => hI4 q hq (le_trans hQ04le hQ) }⟩

/-- **定理 1.1 的完整结论**（`S_K(𝔮)` 相对主项是 `O(log N𝔮)`）。 -/
theorem theorem_1_1_complete [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    Theorem11StdConclusion K :=
  theorem11StdConclusion_of_finalGap K (stdFinalGap_of_hI (K := K) hfin) ‹IsTotallyComplex K› hfin

/-- **定理 1.1 的完整陈述**（虚二次域、完全虚情形）。 -/
theorem theorem_1_1_complete_statement [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    Theorem11StdStatement K :=
  theorem_1_1_of_finalGap K (stdFinalGap_of_hI (K := K) hfin)

end Assemble

/-! ## 三、公理审计 -/

#print axioms hI2_alg_bound
#print axioms uStd_abel_error_uniform
#print axioms hI2Term_eq
#print axioms hI2Term_eqH
#print axioms hI2Term_tendsto
#print axioms hI2_exists_final
#print axioms hI3_exists_final
#print axioms hI4Term_eq
#print axioms hI4_exists_final
#print axioms stdFinalGap_of_hI
#print axioms theorem_1_1_complete
#print axioms theorem_1_1_complete_statement

end RayClassHeckeMoment
