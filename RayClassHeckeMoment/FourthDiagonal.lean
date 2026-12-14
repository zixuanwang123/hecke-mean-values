/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RayClassHeckeMoment.FourthEuler
import RayClassHeckeMoment.DivisorBasic
import RayClassHeckeMoment.DiagonalSeries

/-!
# 四次矩对角级数的显式 Euler 乘积

论文第 707–736 行。`diagonalK K 2 q = ∑_{(𝔞,𝔮)=1} d_{2,K}(𝔞)^2/(N𝔞)^2` 的局部因子是
`∑_j (j+1)^2 x^j`（`x = (N𝔭)^{-2}`），由

```
∑_j (j+1)^2 x^j = (1 + x)/(1 - x)^3 = (1 - x^2)/(1 - x)^4
```

得到显式 Euler 乘积；再用 `FourthEuler.lean` 的 `ζ_K(2)`、`ζ_K(4)` Euler 乘积与
去掉有限个素因子的乘积恒等式，得到论文的 `ζ_K(2)^4/ζ_K(4)` 常数形式。

主要结果：

* `tsum_succ_sq_mul_geometric`：局部恒等式；
* `diagonalK_two_eulerProduct`：`diagonalK K 2 q` 的显式 Euler 乘积；
* `diagonalK_two_eq_zeta_ratio`：论文的 `ζ_K(2)^4/ζ_K(4)` 形式。
-/

open NumberField Filter Topology
open scoped BigOperators Classical
noncomputable section

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、局部恒等式 `∑ (j+1)^2 x^j = (1+x)/(1-x)^3` -/

/-- `2 * choose(n+1,2) = (n+1) * n`。 -/
lemma two_mul_choose_two (n : ℕ) : 2 * ((n + 1).choose 2) = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
      nlinarith [ih]

/-- `(n+1)^2 = choose(n+2,2) + choose(n+1,2)`。 -/
lemma sq_eq_choose_add_nat (n : ℕ) :
    (n + 1) ^ 2 = (n + 2).choose 2 + (n + 1).choose 2 := by
  have h1 := two_mul_choose_two n
  have h2 := two_mul_choose_two (n + 1)
  nlinarith [h1, h2]

/-- `(n+1)^2 = choose(n+2,2) + choose(n+1,2)`（实数形式）。 -/
lemma sq_eq_choose_add (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ 2
      = (((n + 2).choose 2 : ℕ) : ℝ) + (((n + 1).choose 2 : ℕ) : ℝ) := by
  exact_mod_cast sq_eq_choose_add_nat n

/-- **局部恒等式**：`|x| < 1` 时 `∑_j (j+1)^2 x^j = (1+x)/(1-x)^3`。 -/
lemma tsum_succ_sq_mul_geometric {x : ℝ} (hx : |x| < 1) :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * x ^ j) = (1 + x) / (1 - x) ^ 3 := by
  have hx' : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hne : (1 - x) ≠ 0 := by
    have := (abs_lt.mp hx).2
    linarith
  have h1 := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hx'
  have h2 := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hx'
  have hsumA : Summable (fun n : ℕ => (((n + 2).choose 2 : ℕ) : ℝ) * x ^ n) :=
    summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 2 hx'
  have hsumB : Summable (fun n : ℕ => (((n + 1).choose 2 : ℕ) : ℝ) * x ^ n) :=
    (hsumA.sub (by
      have h := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1 hx'
      simpa [Nat.choose_one_right] using h)).congr fun n => by
        rw [show ((n + 2).choose 2 : ℕ) = (n + 1) + (n + 1).choose 2 from
          (by rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right])]
        push_cast
        ring
  have hsumC : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * x ^ n) := by
    have h := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1 hx'
    simpa [Nat.choose_one_right] using h
  have hC1 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) = 1 / (1 - x) ^ 2 := by
    have h := h1
    rw [show (∑' n : ℕ, ↑((n + 1).choose 1) * x ^ n)
        = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n from by
      apply tsum_congr; intro n; rw [Nat.choose_one_right]] at h
    exact h
  have hA : (∑' n : ℕ, (((n + 1).choose 2 : ℕ) : ℝ) * x ^ n)
      = (∑' n : ℕ, (((n + 2).choose 2 : ℕ) : ℝ) * x ^ n)
        - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n := by
    rw [← hsumA.tsum_sub hsumC]
    apply tsum_congr
    intro n
    rw [show ((n + 2).choose 2 : ℕ) = (n + 1) + (n + 1).choose 2 from
      (by rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right])]
    push_cast
    ring
  have hsq : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ n)
      = (∑' n : ℕ, (((n + 1).choose 2 : ℕ) : ℝ) * x ^ n)
        + ∑' n : ℕ, (((n + 2).choose 2 : ℕ) : ℝ) * x ^ n := by
    rw [← Summable.tsum_add hsumB hsumA]
    apply tsum_congr
    intro n
    rw [sq_eq_choose_add n]
    ring
  rw [hsq, hA, h2, hC1]
  field_simp
  ring

/-! ## 二、四次矩的对角项 -/

/-- `(𝔞,𝔮)=1` 时取 `d_{2,K}(𝔞)^2/(N𝔞)^2`，否则取 `0`。 -/
noncomputable def fourthTerm (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) : ℂ :=
  if I ≠ ⊥ ∧ IsCoprime I q then
    ((divisorK K 2 I : ℝ) ^ 2 / (Ideal.absNorm I : ℝ) ^ 2 : ℝ)
  else 0

/-- 在 `(𝔞,𝔮)=1` 且 `𝔞 ≠ ⊥` 处的取值。 -/
lemma fourthTerm_eq (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hc : IsCoprime I q) :
    fourthTerm (K := K) q I
      = ((divisorK K 2 I : ℝ) ^ 2 / (Ideal.absNorm I : ℝ) ^ 2 : ℝ) := by
  rw [fourthTerm, if_pos ⟨hI, hc⟩]

/-- 在 `(𝔞,𝔮)≠1` 处的取值。 -/
lemma fourthTerm_eq_zero (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K))
    (h : ¬ (I ≠ ⊥ ∧ IsCoprime I q)) :
    fourthTerm (K := K) q I = 0 := by
  rw [fourthTerm, if_neg h]

/-- 四次矩对角项的实数值 `d_{2,K}(𝔞)^2/(N𝔞)^2`。 -/
noncomputable def fourthReal (I : Ideal (𝓞 K)) : ℝ :=
  (divisorK K 2 I : ℝ) ^ 2 / (Ideal.absNorm I : ℝ) ^ 2

/-- 单位理想处的值。 -/
lemma fourthTerm_one (q : Ideal (𝓞 K)) : fourthTerm (K := K) q 1 = 1 := by
  have h1 : (1 : Ideal (𝓞 K)) ≠ ⊥ := by simp
  have hc : IsCoprime (1 : Ideal (𝓞 K)) q := by
    rw [Ideal.isCoprime_iff_sup_eq]; simp
  rw [fourthTerm_eq (K := K) q 1 h1 hc]
  simp [Ideal.one_eq_top]

/-- `fourthTerm` 在互素理想上乘性。 -/
lemma fourthTerm_mul (q : Ideal (𝓞 K)) {a b : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hab : IsCoprime a b) :
    fourthTerm (K := K) q (a * b)
      = fourthTerm (K := K) q a * fourthTerm (K := K) q b := by
  have hne : a * b ≠ ⊥ := mul_ne_zero ha hb
  have hcop : IsCoprime (a * b) q ↔ IsCoprime a q ∧ IsCoprime b q := IsCoprime.mul_left_iff
  have hd : divisorK K 2 (a * b) = divisorK K 2 a * divisorK K 2 b := divisorK_mul K 2 ha hb hab
  have hn : Ideal.absNorm (a * b) = Ideal.absNorm a * Ideal.absNorm b := map_mul Ideal.absNorm a b
  by_cases hc : IsCoprime (a * b) q
  · have hca : IsCoprime a q := (hcop.mp hc).1
    have hcb : IsCoprime b q := (hcop.mp hc).2
    rw [fourthTerm_eq (K := K) q (a * b) hne hc, fourthTerm_eq (K := K) q a ha hca,
      fourthTerm_eq (K := K) q b hb hcb, hd, hn]
    push_cast
    ring
  · have hnc : ¬ (IsCoprime a q ∧ IsCoprime b q) := fun h => hc (hcop.mpr h)
    have hL : fourthTerm (K := K) q (a * b) = 0 :=
      fourthTerm_eq_zero (K := K) q (a * b) (fun h => hc h.2)
    have hR : fourthTerm (K := K) q a * fourthTerm (K := K) q b = 0 := by
      by_cases h1 : IsCoprime a q
      · have h2 : ¬ IsCoprime b q := fun h => hnc ⟨h1, h⟩
        rw [fourthTerm_eq_zero (K := K) q b (fun h => h2 h.2), mul_zero]
      · rw [fourthTerm_eq_zero (K := K) q a (fun h => h1 h.2), zero_mul]
    rw [hL, hR]

/-- `fourthTerm` 在非零整理想上的绝对可和性。 -/
lemma summable_fourthTerm (q : Ideal (𝓞 K)) :
    Summable (fun a : IntegralIdealNZ K => fourthTerm (K := K) q a.val) := by
  obtain ⟨C, hC, hbound⟩ := divisorK_bound K 2 (1/4) (by norm_num) (by norm_num)
  have hbase : Summable (fun a : IntegralIdealNZ K =>
      1 / (Ideal.absNorm a.val : ℝ) ^ (3/2 : ℝ)) :=
    summable_norm_rpow K (3/2) (by norm_num)
  refine Summable.of_norm_bounded (hbase.mul_left (C ^ 2)) (fun a => ?_)
  have hp : 0 < (Ideal.absNorm a.val : ℝ) := by
    have := one_le_idealNorm K a
    linarith
  by_cases hc : a.val ≠ ⊥ ∧ IsCoprime a.val q
  · rw [fourthTerm_eq (K := K) q a.val hc.1 hc.2]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hd := hbound a.val a.property
    refine le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (divisorK_nonneg K (by norm_num) _) hd 2) (sq_nonneg _)) ?_
    rw [mul_pow, mul_div_assoc, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_natCast (Ideal.absNorm a.val : ℝ) 2, ← Real.rpow_sub hp,
      show (1 : ℝ) / 4 * (2 : ℕ) - (2 : ℕ) = -(3/2) by norm_num,
      Real.rpow_neg hp.le, one_div]
  · rw [fourthTerm_eq_zero (K := K) q a.val hc, norm_zero]
    positivity

/-! ## 三、素理想幂上的局部因子 -/

/-- 素理想幂上 `fourthTerm` 的取值：`(j+1)^2 x^j`（`x = (N𝔭)^{-2}`）。 -/
lemma fourthTerm_prime_pow (q : Ideal (𝓞 K)) (p : HeightSpectrum K) (j : ℕ) :
    fourthTerm (K := K) q (p.asIdeal ^ j)
      = if IsCoprime p.asIdeal q then
          ((((j + 1 : ℕ) : ℝ) ^ 2 * (((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ j : ℝ) : ℂ)
        else (if j = 0 then 1 else 0) := by
  have hxval : ∀ j : ℕ, ((((j + 1 : ℕ) : ℝ) ^ 2 * (((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ j : ℝ))
      = (((j + 1 : ℕ) : ℝ) ^ 2) / ((Ideal.absNorm p.asIdeal : ℝ) ^ j) ^ 2 := by
    intro j
    have hpow : (((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ j
        = (((Ideal.absNorm p.asIdeal : ℝ) ^ j) ^ 2)⁻¹ := by
      rw [inv_pow, pow_right_comm]
    rw [hpow, div_eq_mul_inv]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hp0 : p.asIdeal ^ 0 = (1 : Ideal (𝓞 K)) := by simp
    rw [hp0, fourthTerm_one]
    by_cases hc : IsCoprime p.asIdeal q <;> simp [hc]
  · have hpne : p.asIdeal ^ j ≠ ⊥ := pow_ne_zero j p.ne_bot
    have hcop : IsCoprime (p.asIdeal ^ j) q ↔ IsCoprime p.asIdeal q :=
      IsCoprime.pow_left_iff hj
    have hd : divisorK K 2 (p.asIdeal ^ j) = ((j + 1 : ℕ) : ℝ) := by
      rw [divisorK_prime_pow K 2 p.prime j]
      have := divisorLocal_nat_succ 1 j
      simpa using this
    have hn : (Ideal.absNorm (p.asIdeal ^ j) : ℝ) = (Ideal.absNorm p.asIdeal : ℝ) ^ j := by
      rw [map_pow]; push_cast; rfl
    by_cases hc : IsCoprime p.asIdeal q
    · rw [fourthTerm_eq (K := K) q (p.asIdeal ^ j) hpne (hcop.mpr hc), if_pos hc, hd, hn]
      rw [hxval j]
    · rw [fourthTerm_eq_zero (K := K) q (p.asIdeal ^ j) (fun h => hc (hcop.mp h.2)), if_neg hc]
      simp [hj.ne']

/-- 素理想处的局部级数可和。 -/
lemma summable_fourthTerm_prime_pow (q : Ideal (𝓞 K)) (p : HeightSpectrum K) :
    Summable (fun j : ℕ => fourthTerm (K := K) q (p.asIdeal ^ j)) := by
  classical
  by_cases hc : IsCoprime p.asIdeal q
  · have hfun : (fun j : ℕ => fourthTerm (K := K) q (p.asIdeal ^ j))
        = fun j : ℕ =>
            ((((j + 1 : ℕ) : ℝ) ^ 2 * (((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ j : ℝ) : ℂ) := by
      funext j
      rw [fourthTerm_prime_pow]
      simp [hc]
    rw [hfun]
    have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
        p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
      have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
        p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
      omega
    have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
    have hxpos : 0 < ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := by positivity
    have hxlt : ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      nlinarith
    have hnorm : ‖((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hxpos]
      exact hxlt
    have hsum2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hnorm
    have hsum1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have hsum0 := summable_geometric_of_norm_lt_one hnorm
    have hsum : Summable (fun j : ℕ =>
        ((j + 1 : ℕ) : ℝ) ^ 2 * (((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ j) := by
      have h := (hsum2.add (hsum1.mul_left 2)).add hsum0
      refine h.congr fun j => ?_
      push_cast
      ring
    refine Summable.of_norm (hsum.congr fun j => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg]
    positivity
  · have hfun : (fun j : ℕ => fourthTerm (K := K) q (p.asIdeal ^ j))
        = fun j : ℕ => if j = 0 then (1 : ℂ) else 0 := by
      funext j
      rw [fourthTerm_prime_pow]
      simp [hc]
    rw [hfun]
    exact summable_of_ne_finset_zero (s := {0}) (fun j hj => by
      simp only [Finset.mem_singleton] at hj
      simp [hj])

/-- 素理想处的局部和：`x = (N𝔭)^{-2}` 时，互素时等于 `(1+x)/(1-x)^3`，否则为 `1`。 -/
lemma tsum_fourthTerm_prime_pow (q : Ideal (𝓞 K)) (p : HeightSpectrum K) :
    (∑' j : ℕ, fourthTerm (K := K) q (p.asIdeal ^ j))
      = if IsCoprime p.asIdeal q then
          (((1 + ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) /
            (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ 3 : ℝ) : ℂ)
        else 1 := by
  classical
  by_cases hc : IsCoprime p.asIdeal q
  · have hfun : (fun j : ℕ => fourthTerm (K := K) q (p.asIdeal ^ j))
        = fun j : ℕ =>
          ((((j + 1 : ℕ) : ℝ) ^ 2 * (((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ j : ℝ) : ℂ) := by
      funext j
      rw [fourthTerm_prime_pow]
      simp [hc]
    rw [hfun, ← Complex.ofReal_tsum, if_pos hc]
    congr 1
    have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
        p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
      have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
        p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
      omega
    have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
    have hxpos : 0 < ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := by positivity
    have hxlt : ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      nlinarith
    have hx : |((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹| < 1 := by
      rw [abs_of_pos hxpos]
      exact hxlt
    exact tsum_succ_sq_mul_geometric hx
  · have hfun : (fun j : ℕ => fourthTerm (K := K) q (p.asIdeal ^ j))
        = fun j : ℕ => if j = 0 then (1 : ℂ) else 0 := by
      funext j
      rw [fourthTerm_prime_pow]
      simp [hc]
    rw [hfun, if_neg hc, tsum_eq_single 0]
    · simp
    · intro j hj
      simp [hj]

/-! ## 四、`diagonalK K 2 q` 的 Euler 乘积 -/

/-- 四次矩的实局部因子 `(1+x)/(1-x)^3`，`x = (N𝔭)^{-2}`。 -/
noncomputable def localFourth (p : HeightSpectrum K) : ℝ :=
  (1 + ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) /
    (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ 3

/-- 有限 Euler 乘积的极限（复形式）。 -/
theorem tendsto_finsetProd_fourth (q : Ideal (𝓞 K)) :
    Tendsto (fun s : Finset (HeightSpectrum K) =>
        ∏ p ∈ s, ∑' j : ℕ, fourthTerm (K := K) q (p.asIdeal ^ j))
      atTop (𝓝 (∑' a : IntegralIdealNZ K, fourthTerm (K := K) q a.val)) :=
  globalEulerWeighted K (fun I => fourthTerm (K := K) q I) (fourthTerm_one (K := K) q)
    (fun a b ha hb hab => fourthTerm_mul (K := K) q ha hb hab)
    (summable_fourthTerm (K := K) q) (summable_fourthTerm_prime_pow (K := K) q)

/-- `fourthTerm` 在非零理想上的和就是 `diagonalK K 2 q`。 -/
lemma tsum_fourthTerm_eq (q : Ideal (𝓞 K)) :
    (∑' a : IntegralIdealNZ K, fourthTerm (K := K) q a.val)
      = (diagonalK K 2 q : ℂ) := by
  classical
  have h1 : (∑' a : IntegralIdealNZ K, fourthTerm (K := K) q a.val)
      = ∑' I : Ideal (𝓞 K), fourthTerm (K := K) q I := by
    have hts := tsum_subtype (s := {a : Ideal (𝓞 K) | a ≠ ⊥})
      (f := fun I : Ideal (𝓞 K) => fourthTerm (K := K) q I)
    rw [show (∑' a : IntegralIdealNZ K, fourthTerm (K := K) q a.val)
        = ∑' a : ({a : Ideal (𝓞 K) | a ≠ ⊥} : Set (Ideal (𝓞 K))),
            fourthTerm (K := K) q a.val from rfl, hts]
    apply tsum_congr
    intro I
    by_cases hI : I = ⊥
    · subst hI
      rw [fourthTerm_eq_zero (K := K) q ⊥ (fun h => h.1 rfl)]
      simp
    · simp [hI]
  have h2 : (∑' I : Ideal (𝓞 K), fourthTerm (K := K) q I)
      = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I q},
          ((fourthReal K I.val : ℝ) : ℂ) := by
    have hts := tsum_subtype (s := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ IsCoprime I q})
      (f := fun I : Ideal (𝓞 K) => ((fourthReal K I : ℝ) : ℂ))
    rw [show (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I q},
          ((fourthReal K I.val : ℝ) : ℂ))
        = ∑' x : ({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ IsCoprime I q} : Set (Ideal (𝓞 K))),
            ((fourthReal K x.val : ℝ) : ℂ) from rfl]
    rw [hts]
    apply tsum_congr
    intro I
    by_cases hI : I ∈ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ IsCoprime I q}
    · have hIc : I ≠ ⊥ ∧ IsCoprime I q := hI
      rw [Set.indicator_of_mem hI, fourthTerm_eq (K := K) q I hIc.1 hIc.2]
      rfl
    · have hIc : ¬ (I ≠ ⊥ ∧ IsCoprime I q) := hI
      rw [Set.indicator_of_notMem hI, fourthTerm_eq_zero (K := K) q I hIc]
  have h3 : (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I q},
        ((fourthReal K I.val : ℝ) : ℂ))
      = ↑(∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I q}, fourthReal K I.val) :=
    (Complex.ofReal_tsum _).symm
  rw [h1, h2, h3]
  rfl

/-- 有限 Euler 乘积的极限（实形式）：互素时取 `localFourth`，否则取 `1`。 -/
lemma tendsto_finsetProd_localFourth (q : Ideal (𝓞 K)) :
    Tendsto (fun s : Finset (HeightSpectrum K) =>
        ∏ p ∈ s, if IsCoprime p.asIdeal q then localFourth K p else 1)
      atTop (𝓝 (diagonalK K 2 q)) := by
  have h := tendsto_finsetProd_fourth K q
  have hre := (Complex.continuous_re.tendsto
    (∑' a : IntegralIdealNZ K, fourthTerm (K := K) q a.val)).comp h
  rw [tsum_fourthTerm_eq K q] at hre
  refine hre.congr' (Eventually.of_forall fun s => ?_)
  change (∏ p ∈ s, ∑' j : ℕ, fourthTerm (K := K) q (p.asIdeal ^ j)).re
    = ∏ p ∈ s, (if IsCoprime p.asIdeal q then localFourth K p else 1)
  have hfac : ∀ p : HeightSpectrum K,
      ∑' j : ℕ, fourthTerm (K := K) q (p.asIdeal ^ j)
        = ((if IsCoprime p.asIdeal q then localFourth K p else 1 : ℝ) : ℂ) := by
    intro p
    rw [tsum_fourthTerm_prime_pow]
    split_ifs <;> simp [localFourth]
  have hprod : (∏ p ∈ s, ∑' j : ℕ, fourthTerm (K := K) q (p.asIdeal ^ j))
      = ((∏ p ∈ s, (if IsCoprime p.asIdeal q then localFourth K p else 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro p _
    exact hfac p
  rw [hprod, Complex.ofReal_re]

/-! ## 五、`ζ_K(2)^4/ζ_K(4)` 常数形式 -/

/-- 实局部因子 `(1 − (N𝔭)^{-m})^{-1}`。 -/
noncomputable def localZetaFactor (m : ℕ) (p : HeightSpectrum K) : ℝ :=
  (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ m)⁻¹)⁻¹

lemma localZetaFactor_cast (m : ℕ) (p : HeightSpectrum K) :
    ((localZetaFactor K m p : ℝ) : ℂ) = localEulerFactorPow K m p := by
  unfold localZetaFactor localEulerFactorPow
  push_cast
  ring

/-- 实有限 Euler 乘积的极限就是 `ζ_K(m)` 的实部。 -/
lemma tendsto_finsetProd_localZetaFactor (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun s : Finset (HeightSpectrum K) => ∏ p ∈ s, localZetaFactor K m p)
      atTop (𝓝 ((NumberField.dedekindZeta K (m : ℂ)).re)) := by
  have h := tendsto_finsetProd_localEulerFactorPow K m hm
  have hre := (Complex.continuous_re.tendsto (NumberField.dedekindZeta K (m : ℂ))).comp h
  refine hre.congr' (Eventually.of_forall fun s => ?_)
  change (∏ p ∈ s, localEulerFactorPow K m p).re = ∏ p ∈ s, localZetaFactor K m p
  have hprod : ((∏ p ∈ s, localZetaFactor K m p : ℝ) : ℂ)
      = ∏ p ∈ s, localEulerFactorPow K m p := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro p _
    exact localZetaFactor_cast K m p
  rw [← hprod, Complex.ofReal_re]

/-- 素理想互素判别：`IsCoprime p q ↔ p ∉ primeDivs q`。 -/
lemma isCoprime_iff_notMem_primeDivs {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (p : HeightSpectrum K) :
    IsCoprime p.asIdeal q ↔ p.asIdeal ∉ primeDivs K q := by
  constructor
  · intro hcop hmem
    have hdvd : p.asIdeal ∣ q := primeDivs_dvd K hmem
    obtain ⟨r, hr⟩ := hdvd
    have hcop' : IsCoprime p.asIdeal (p.asIdeal * r) := by rw [← hr]; exact hcop
    have hpp : IsCoprime p.asIdeal p.asIdeal := IsCoprime.of_mul_right_left hcop'
    have htop : p.asIdeal = ⊤ := by
      have := Ideal.isCoprime_iff_sup_eq.mp hpp
      simpa using this
    exact p.isPrime.ne_top htop
  · intro hnot
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have hmax := p.isPrime.isMaximal p.ne_bot
    have hle : p.asIdeal ⊔ q ≤ p.asIdeal := by
      by_contra hgt
      exact hne (hmax.out.2 (p.asIdeal ⊔ q) (lt_of_le_not_ge le_sup_left hgt))
    exact hnot (mem_primeDivs_of_dvd K hq (Ideal.dvd_iff_le.mpr (le_trans le_sup_right hle)))

/-- 局部因子 `localFourth` 用 `localZetaFactor` 表示。 -/
lemma localFourth_eq (p : HeightSpectrum K) :
    localFourth K p = (localZetaFactor K 2 p) ^ 4 / localZetaFactor K 4 p := by
  set x : ℝ := ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ with hxdef
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hx1 : x < 1 := by
    rw [hxdef, inv_lt_one_iff₀]
    right
    nlinarith
  have hx4 : ((Ideal.absNorm p.asIdeal : ℝ) ^ 4)⁻¹ = x ^ 2 := by
    rw [hxdef, inv_pow]
    congr 1
    rw [← pow_mul]
  have hL : localFourth K p = (1 + x) / (1 - x) ^ 3 := by
    unfold localFourth
    rw [← hxdef]
  have hZ2 : localZetaFactor K 2 p = (1 - x)⁻¹ := by
    unfold localZetaFactor
    rw [← hxdef]
  have hZ4 : localZetaFactor K 4 p = (1 - x ^ 2)⁻¹ := by
    unfold localZetaFactor
    rw [hx4]
  rw [hL, hZ2, hZ4]
  have h1 : (1 - x) ≠ 0 := by linarith
  have h2' : (1 - x ^ 2) ≠ 0 := by nlinarith [hx0, hx1]
  field_simp
  ring

/-- `localFourth` 的倒数就是论文中的 `(1−x)^3/(1+x)`。 -/
lemma localFourth_inv (p : HeightSpectrum K) :
    (localFourth K p)⁻¹
      = (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ 3
        / (1 + ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) := by
  set x : ℝ := ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ with hxdef
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hx1 : x < 1 := by
    rw [hxdef, inv_lt_one_iff₀]
    right
    nlinarith
  have hL : localFourth K p = (1 + x) / (1 - x) ^ 3 := by
    unfold localFourth
    rw [← hxdef]
  rw [hL]
  have h1 : 1 + x ≠ 0 := by linarith
  have h2' : 1 - x ≠ 0 := by linarith
  field_simp

/-- `localFourth` 为正。 -/
lemma localFourth_pos (p : HeightSpectrum K) : 0 < localFourth K p := by
  set x : ℝ := ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ with hxdef
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hx1 : x < 1 := by
    rw [hxdef, inv_lt_one_iff₀]
    right
    nlinarith
  have hL : localFourth K p = (1 + x) / (1 - x) ^ 3 := by
    unfold localFourth
    rw [← hxdef]
  rw [hL]
  have hpos : 0 < 1 - x := by linarith
  positivity

/-- 素理想因子集合搬到 `primeDivs` 后乘积不变。 -/
lemma prod_primeDivsSpectrum_eq (q : Ideal (𝓞 K)) (f : Ideal (𝓞 K) → ℝ) :
    ∏ p ∈ primeDivsSpectrum K q, f p.asIdeal = ∏ p ∈ primeDivs K q, f p := by
  classical
  unfold primeDivsSpectrum
  rw [Finset.prod_image (f := fun z : HeightSpectrum K => f z.asIdeal)]
  · rw [← Finset.prod_attach (primeDivs K q) (fun p => f p)]
    apply Finset.prod_congr rfl
    intro x _
    rfl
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

/-- `ζ_K(4)` 的实部为正（单位理想项为 `1`，其余非负）。 -/
lemma zetaFour_re_pos : 0 < (NumberField.dedekindZeta K 4).re := by
  have hsum : Summable (fun I : Ideal (𝓞 K) => 1 / (Ideal.absNorm I : ℝ) ^ (4 : ℕ)) := by
    have h := summable_idealTermPow_norm K 4 (by norm_num)
    exact h.congr fun I => norm_idealTermPow K 4 I
  have hre : (NumberField.dedekindZeta K 4).re
      = ∑' I : Ideal (𝓞 K), 1 / (Ideal.absNorm I : ℝ) ^ 4 := by
    rw [show NumberField.dedekindZeta K 4
        = NumberField.dedekindZeta K ((4 : ℕ) : ℂ) from rfl,
      dedekindZeta_eq_tsum_idealTermPow K 4 (by norm_num)]
    have hfun : ∀ I : Ideal (𝓞 K), idealTermPow (K := K) 4 I
        = ((1 / (Ideal.absNorm I : ℝ) ^ 4 : ℝ) : ℂ) := by
      intro I
      rw [idealTermPow]
      push_cast
      rw [div_eq_mul_inv]
      ring
    simp_rw [hfun]
    rw [← Complex.ofReal_tsum]
    exact Complex.ofReal_re _
  rw [hre]
  have hle : (1 : ℝ) ≤ ∑' I : Ideal (𝓞 K), 1 / (Ideal.absNorm I : ℝ) ^ 4 := by
    have h := hsum.sum_le_tsum ({⊤} : Finset (Ideal (𝓞 K))) (fun I _ => by positivity)
    simpa using h
  linarith

/-- 对包含 `primeDivsSpectrum q` 的 `s`，互素指示的乘积等于
`(∏_{s} L_2)^4 / (∏_{s} L_4) · (∏_{𝔭|𝔮} L_𝔭)^{-1}`。 -/
lemma prod_localFourth_factor_eq (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (s : Finset (HeightSpectrum K))
    (hS : primeDivsSpectrum K q ⊆ s) :
    (∏ p ∈ s, if IsCoprime p.asIdeal q then localFourth K p else 1)
      = ((∏ p ∈ s, localZetaFactor K 2 p) ^ 4 / (∏ p ∈ s, localZetaFactor K 4 p))
        * (∏ p ∈ primeDivsSpectrum K q, localFourth K p)⁻¹ := by
  classical
  have h1 : ∀ p : HeightSpectrum K,
      (if IsCoprime p.asIdeal q then localFourth K p else 1)
        = if p ∈ primeDivsSpectrum K q then 1 else localFourth K p := by
    intro p
    have hiff : IsCoprime p.asIdeal q ↔ p ∉ primeDivsSpectrum K q := by
      rw [isCoprime_iff_notMem_primeDivs K hq p, mem_primeDivsSpectrum]
    by_cases hp : p ∈ primeDivsSpectrum K q
    · have hc : ¬ IsCoprime p.asIdeal q := fun h => (hiff.mp h) hp
      rw [if_neg hc, if_pos hp]
    · have hc : IsCoprime p.asIdeal q := hiff.mpr hp
      rw [if_pos hc, if_neg hp]
  have hfilter : (s.filter (fun p => p ∉ primeDivsSpectrum K q))
      = s \ primeDivsSpectrum K q := by
    ext p
    simp [Finset.mem_sdiff]
  have hF : (∏ p ∈ s, if IsCoprime p.asIdeal q then localFourth K p else 1)
      = ∏ p ∈ s \ primeDivsSpectrum K q, localFourth K p := by
    simp_rw [h1]
    rw [← hfilter, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : p ∈ primeDivsSpectrum K q <;> simp [hp]
  have hBSne : (∏ p ∈ primeDivsSpectrum K q, localFourth K p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => (localFourth_pos K p).ne')
  have hprod_sdiff :
      (∏ p ∈ s \ primeDivsSpectrum K q, localFourth K p)
        * (∏ p ∈ primeDivsSpectrum K q, localFourth K p)
      = ∏ p ∈ s, localFourth K p :=
    Finset.prod_sdiff hS
  have hLprod : (∏ p ∈ s, localFourth K p)
      = (∏ p ∈ s, localZetaFactor K 2 p) ^ 4 / (∏ p ∈ s, localZetaFactor K 4 p) := by
    simp_rw [localFourth_eq]
    rw [Finset.prod_div_distrib, Finset.prod_pow]
  have hA : (∏ p ∈ s \ primeDivsSpectrum K q, localFourth K p)
      = (∏ p ∈ s, localFourth K p) / (∏ p ∈ primeDivsSpectrum K q, localFourth K p) :=
    eq_div_of_mul_eq hBSne hprod_sdiff
  rw [hF, hA, hLprod, div_eq_mul_inv]

/-- **论文的 `ζ_K(2)^4/ζ_K(4)` 形式**（第 707–736 行的推论常数）。 -/
theorem diagonalK_two_eq_zeta_ratio (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    diagonalK K 2 q
      = (NumberField.dedekindZeta K 2).re ^ 4 / (NumberField.dedekindZeta K 4).re
        * ∏ p ∈ primeDivs K q,
          ((1 - ((Ideal.absNorm p : ℝ) ^ 2)⁻¹) ^ 3
            / (1 + ((Ideal.absNorm p : ℝ) ^ 2)⁻¹)) := by
  classical
  have h2 := tendsto_finsetProd_localZetaFactor K 2 (by norm_num)
  have h4 := tendsto_finsetProd_localZetaFactor K 4 (by norm_num)
  have hpow : Tendsto (fun s : Finset (HeightSpectrum K) =>
      (∏ p ∈ s, localZetaFactor K 2 p) ^ 4) atTop
      (𝓝 ((NumberField.dedekindZeta K 2).re ^ 4)) := h2.pow 4
  have hdiv := hpow.div h4 (zetaFour_re_pos K).ne'
  have hG : Tendsto (fun s : Finset (HeightSpectrum K) =>
      ((∏ p ∈ s, localZetaFactor K 2 p) ^ 4 / (∏ p ∈ s, localZetaFactor K 4 p))
        * (∏ p ∈ primeDivsSpectrum K q, localFourth K p)⁻¹)
      atTop (𝓝 (((NumberField.dedekindZeta K 2).re ^ 4
        / (NumberField.dedekindZeta K 4).re)
        * (∏ p ∈ primeDivsSpectrum K q, localFourth K p)⁻¹)) :=
    hdiv.mul tendsto_const_nhds
  have hFG : (fun s : Finset (HeightSpectrum K) =>
        ∏ p ∈ s, if IsCoprime p.asIdeal q then localFourth K p else 1)
      =ᶠ[atTop] (fun s : Finset (HeightSpectrum K) =>
        ((∏ p ∈ s, localZetaFactor K 2 p) ^ 4 / (∏ p ∈ s, localZetaFactor K 4 p))
          * (∏ p ∈ primeDivsSpectrum K q, localFourth K p)⁻¹) := by
    refine Filter.eventually_atTop.mpr ⟨primeDivsSpectrum K q, fun s hS => ?_⟩
    exact prod_localFourth_factor_eq K q hq s hS
  have hdiag' : Tendsto (fun s : Finset (HeightSpectrum K) =>
      ((∏ p ∈ s, localZetaFactor K 2 p) ^ 4 / (∏ p ∈ s, localZetaFactor K 4 p))
        * (∏ p ∈ primeDivsSpectrum K q, localFourth K p)⁻¹)
      atTop (𝓝 (diagonalK K 2 q)) :=
    (tendsto_finsetProd_localFourth K q).congr' hFG
  have key := tendsto_nhds_unique hdiag' hG
  rw [key]
  congr 1
  rw [← Finset.prod_inv_distrib]
  have hSprod : (∏ p ∈ primeDivsSpectrum K q, (localFourth K p)⁻¹)
      = ∏ p ∈ primeDivsSpectrum K q,
          ((1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ 3
            / (1 + ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro p _
    exact localFourth_inv K p
  rw [hSprod, prod_primeDivsSpectrum_eq K q (fun I =>
    (1 - ((Ideal.absNorm I : ℝ) ^ 2)⁻¹) ^ 3 / (1 + ((Ideal.absNorm I : ℝ) ^ 2)⁻¹))]

/-- 局部因子对 `1` 偏差的估计：`|L_𝔭 − 1| ≤ 16 x_𝔭`，`x_𝔭 = (N𝔭)^{-2}`。 -/
lemma localFourth_sub_one_abs_le (p : HeightSpectrum K) :
    |localFourth K p - 1| ≤ 16 * ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := by
  set x : ℝ := ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ with hxdef
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxle : x ≤ 1 / 4 := by
    rw [hxdef, one_div]
    have h4 : (4 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by nlinarith
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
  have hx1 : x < 1 := by linarith
  have hL : localFourth K p = (1 + x) / (1 - x) ^ 3 := by
    unfold localFourth
    rw [← hxdef]
  have hx1' : 1 - x ≠ 0 := by linarith
  have hsub : localFourth K p - 1 = x * (4 - 3 * x + x ^ 2) / (1 - x) ^ 3 := by
    rw [hL]
    field_simp
    ring
  rw [hsub]
  have hquad : 0 ≤ 4 - 3 * x + x ^ 2 := by nlinarith [sq_nonneg (x - 3 / 2)]
  have hnum0 : 0 ≤ x * (4 - 3 * x + x ^ 2) := by positivity
  have hdenpos : 0 < (1 - x) ^ 3 := by positivity
  rw [abs_of_nonneg (div_nonneg hnum0 hdenpos.le)]
  have hnum : x * (4 - 3 * x + x ^ 2) ≤ 4 * x := by nlinarith [hx0, hxle]
  have hden : (1 / 4 : ℝ) ≤ (1 - x) ^ 3 := by
    have h1 : (3 / 4 : ℝ) ≤ 1 - x := by linarith
    have h2' : (3 / 4 : ℝ) ^ 3 ≤ (1 - x) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    norm_num at h2'
    linarith
  calc x * (4 - 3 * x + x ^ 2) / (1 - x) ^ 3
      ≤ (4 * x) / (1 - x) ^ 3 := div_le_div_of_nonneg_right hnum hdenpos.le
    _ ≤ 16 * x := by
      rw [div_le_iff₀ hdenpos]
      calc 4 * x = 16 * x * (1 / 4) := by ring
        _ ≤ 16 * x * (1 - x) ^ 3 :=
          mul_le_mul_of_nonneg_left hden (by positivity)

/-- `∑_𝔭 ‖L_𝔭 − 1‖` 可和。 -/
lemma summable_localFourth_sub_one_norm :
    Summable (fun p : HeightSpectrum K => ‖localFourth K p - 1‖) := by
  have hinj : Function.Injective (fun p : HeightSpectrum K => p.asIdeal) := by
    intro p q h
    exact IsDedekindDomain.HeightOneSpectrum.ext h
  have hsumx : Summable (fun p : HeightSpectrum K => ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) := by
    have h1 : Summable (fun p : HeightSpectrum K => ‖idealTerm (K := K) p.asIdeal‖) :=
      ((summable_idealTerm K).comp_injective hinj).norm
    refine h1.congr fun p => ?_
    rw [norm_idealTerm, one_div]
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) (hsumx.mul_left 16)
  rw [Real.norm_eq_abs]
  exact localFourth_sub_one_abs_le K p

/-- **`diagonalK K 2 q` 的显式 Euler 乘积**（`IsCoprime` 形式）。 -/
theorem diagonalK_two_eulerProduct (q : Ideal (𝓞 K)) :
    diagonalK K 2 q
      = ∏' p : HeightSpectrum K,
          if IsCoprime p.asIdeal q then localFourth K p else 1 := by
  have hsum : Summable (fun p : HeightSpectrum K =>
      ‖(if IsCoprime p.asIdeal q then localFourth K p else 1) - 1‖) := by
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_)
      (summable_localFourth_sub_one_norm K)
    by_cases hc : IsCoprime p.asIdeal q <;> simp [hc]
  have hmul : Multipliable (fun p : HeightSpectrum K =>
      if IsCoprime p.asIdeal q then localFourth K p else 1) := by
    have h := multipliable_one_add_of_summable (f := fun p : HeightSpectrum K =>
      (if IsCoprime p.asIdeal q then localFourth K p else 1) - 1) hsum
    exact h.congr fun p => by ring
  have h1 := tendsto_finsetProd_localFourth K q
  have h2 : Tendsto (fun s : Finset (HeightSpectrum K) =>
      ∏ p ∈ s, if IsCoprime p.asIdeal q then localFourth K p else 1)
      atTop (𝓝 (∏' p : HeightSpectrum K,
        if IsCoprime p.asIdeal q then localFourth K p else 1)) := by
    have h := hmul.hasProd
    rwa [HasProd, SummationFilter.unconditional] at h
  exact tendsto_nhds_unique h1 h2

/-- 局部因子的论文形式 `(1−x^2)/(1−x)^4`，`x = (N𝔭)^{-2}`。 -/
lemma localFourth_eq_form (p : HeightSpectrum K) :
    localFourth K p
      = (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 4)⁻¹)
        / (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ 4 := by
  set x : ℝ := ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ with hxdef
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxle : x ≤ 1 / 4 := by
    rw [hxdef, one_div]
    have h4 : (4 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by nlinarith
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
  have hx4 : ((Ideal.absNorm p.asIdeal : ℝ) ^ 4)⁻¹ = x ^ 2 := by
    rw [hxdef, inv_pow]
    congr 1
    rw [← pow_mul]
  have hL : localFourth K p = (1 + x) / (1 - x) ^ 3 := by
    unfold localFourth
    rw [← hxdef]
  rw [hL, hx4]
  have h1 : 1 - x ≠ 0 := by linarith
  field_simp
  ring

/-- **论文形式（`𝔭 ∤ 𝔮` 的局部因子展开）**。 -/
theorem diagonalK_two_eulerProduct_primeDivs (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    diagonalK K 2 q
      = ∏' p : HeightSpectrum K,
          if p.asIdeal ∈ primeDivs K q then 1
          else (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 4)⁻¹)
            / (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) ^ 4 := by
  rw [diagonalK_two_eulerProduct K q]
  apply tprod_congr
  intro p
  by_cases hp : p.asIdeal ∈ primeDivs K q
  · have hc : ¬ IsCoprime p.asIdeal q :=
      fun h => (isCoprime_iff_notMem_primeDivs K hq p).mp h hp
    rw [if_neg hc, if_pos hp]
  · have hc : IsCoprime p.asIdeal q :=
      (isCoprime_iff_notMem_primeDivs K hq p).mpr hp
    rw [if_pos hc, if_neg hp, localFourth_eq_form K p]

end RayClassHeckeMoment
