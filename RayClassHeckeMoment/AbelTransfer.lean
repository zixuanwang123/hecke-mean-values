/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Module

/-!
# Abel 权重传递

论文第 327–349 行用 Abel 求和把带权部分和转成端点项与校正项。这里把其中纯分析的
一步抽出来：若部分和 `A n` 在 `n ≥ X` 时的平方和有一致上界 `C`，且 `A X = 0`，
权重 `w` 在 `n > X` 时非负、不超过 `1` 且单调不增，则加权增量
`∑_{n = X}^{N-1} w (n+1) (A (n+1) - A n)` 的平方和仍以 `C` 为上界。

证明先对每个坐标写 Abel 恒等式，再在有限维欧氏空间 `EuclideanSpace ℂ s` 上用三角
不等式和权重的望远镜求和估计范数。校正项从 `n = X+1` 开始，`n = X` 处的边界项因为
`A X = 0` 而消失。
-/

open scoped BigOperators

namespace RayClassHeckeMoment

set_option autoImplicit false

/-- 标量 Abel 求和恒等式（增量的加权和等于端点项加校正项）。 -/
lemma abel_sum_range (a : ℕ → ℂ) (w : ℕ → ℝ) (X m : ℕ) (hX0 : a X = 0) :
    ∑ k ∈ Finset.range m, (w (X + k + 1) : ℂ) * (a (X + k + 1) - a (X + k))
      = (w (X + m) : ℂ) * a (X + m)
        + ∑ k ∈ Finset.range m, (((w (X + k) - w (X + k + 1)) : ℝ) : ℂ) * a (X + k) := by
  have hsplit :
      ∑ k ∈ Finset.range m, (w (X + k + 1) : ℂ) * (a (X + k + 1) - a (X + k))
        = ∑ k ∈ Finset.range m,
            (((w (X + k + 1) : ℂ) * a (X + k + 1) - (w (X + k) : ℂ) * a (X + k))
              + (((w (X + k) - w (X + k + 1)) : ℝ) : ℂ) * a (X + k)) := by
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  have htel : ∑ k ∈ Finset.range m,
      ((w (X + k + 1) : ℂ) * a (X + k + 1) - (w (X + k) : ℂ) * a (X + k))
      = (w (X + m) : ℂ) * a (X + m) - (w X : ℂ) * a X := by
    have h := Finset.sum_range_sub (fun j => (w (X + j) : ℂ) * a (X + j)) m
    have h' : ∑ k ∈ Finset.range m,
        ((w (X + k + 1) : ℂ) * a (X + k + 1) - (w (X + k) : ℂ) * a (X + k))
        = ∑ k ∈ Finset.range m,
            ((fun j => (w (X + j) : ℂ) * a (X + j)) (k + 1)
              - (fun j => (w (X + j) : ℂ) * a (X + j)) k) := by
      apply Finset.sum_congr rfl
      intro k _
      rfl
    rw [h', h]
    rfl
  rw [hsplit, Finset.sum_add_distrib, htel]
  have h0 : (w X : ℂ) * a X = 0 := by rw [hX0, mul_zero]
  rw [h0, sub_zero]

/-- 欧氏空间中的 Abel 求和恒等式。 -/
lemma abel_sum_range_vec {α : Type*} [Fintype α] (V : ℕ → EuclideanSpace ℂ α)
    (w : ℕ → ℝ) (X m : ℕ) (hX0 : V X = 0) :
    ∑ k ∈ Finset.range m, (w (X + k + 1) : ℂ) • (V (X + k + 1) - V (X + k))
      = (w (X + m) : ℂ) • V (X + m)
        + ∑ k ∈ Finset.range m, (((w (X + k) - w (X + k + 1)) : ℝ) : ℂ) • V (X + k) := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact abel_sum_range (fun n => (V n).ofLp i) w X m (by simp [hX0])

/-- 单调权重的 Abel 传递：加权增量平方和不超过部分和平方和的一致上界。 -/
theorem abel_weighted_sq_sum_le {ι : Type*} (s : Finset ι) (A : ℕ → ι → ℂ)
    (X N : ℕ) (hXN : X ≤ N) (hX0 : A X = 0) (C : ℝ)
    (hA : ∀ n, X ≤ n → ∑ i ∈ s, ‖A n i‖ ^ 2 ≤ C)
    (w : ℕ → ℝ)
    (hw_nonneg : ∀ n, X < n → 0 ≤ w n)
    (hw_le_one : ∀ n, X < n → w n ≤ 1)
    (hw_anti : ∀ n, X < n → w (n + 1) ≤ w n) :
    ∑ i ∈ s, ‖∑ n ∈ Finset.Ico X N, (w (n + 1) : ℂ) * (A (n + 1) i - A n i)‖ ^ 2 ≤ C := by
  classical
  have hC : 0 ≤ C := by
    simpa [hX0] using hA X le_rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hXN
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simpa [hX0] using hA X le_rfl
  · -- 主情形 `m > 0`
    let α := {i // i ∈ s}
    let V : ℕ → EuclideanSpace ℂ α := fun n => WithLp.toLp 2 (fun i => A n i.1)
    let c : ℕ → ℂ := fun n => ((w n - w (n + 1) : ℝ) : ℂ)
    have hV0 : V X = 0 := by
      apply WithLp.ofLp_injective 2
      funext i
      simp [V, hX0]
    have hVnorm : ∀ n, X ≤ n → ‖V n‖ ^ 2 ≤ C := by
      intro n hn
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : α, ‖(V n).ofLp i‖ ^ 2 = ∑ i ∈ s, ‖A n i‖ ^ 2 := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach s]
      rw [hsum]
      exact hA n hn
    have hVle : ∀ n, X ≤ n → ‖V n‖ ≤ Real.sqrt C := fun n hn =>
      Real.le_sqrt_of_sq_le (hVnorm n hn)
    let S : EuclideanSpace ℂ α :=
      ∑ k ∈ Finset.range m, (w (X + k + 1) : ℂ) • (V (X + k + 1) - V (X + k))
    have hAbel : S = (w (X + m) : ℂ) • V (X + m)
        + ∑ k ∈ Finset.range m, c (X + k) • V (X + k) := by
      simpa [S, c] using abel_sum_range_vec V w X m hV0
    have hwXm : 0 ≤ w (X + m) := hw_nonneg (X + m) (by omega)
    have hwX1 : w (X + 1) ≤ 1 := hw_le_one (X + 1) (by omega)
    have hcoef : ∀ k ∈ Finset.range (m - 1), 0 ≤ w (X + k + 1) - w (X + k + 2) := by
      intro k _
      have h := hw_anti (X + k + 1) (by omega)
      have h' : w (X + k + 2) ≤ w (X + k + 1) := by
        simpa [Nat.add_assoc] using h
      linarith
    have htel : ∑ k ∈ Finset.range (m - 1), (w (X + k + 1) - w (X + k + 2)) =
        w (X + 1) - w (X + m) := by
      have h := Finset.sum_range_sub' (fun j => w (X + j + 1)) (m - 1)
      have hidx : X + (m - 1) + 1 = X + m := by omega
      rw [hidx] at h
      simpa using h
    have hsplit : ∑ k ∈ Finset.range m, c (X + k) • V (X + k)
        = ∑ k ∈ Finset.range (m - 1), c (X + k + 1) • V (X + k + 1) := by
      have hm : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm]
      rw [Finset.sum_range_succ']
      simp only [hV0, smul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    have hterm : ∀ k ∈ Finset.range (m - 1),
        ‖c (X + k + 1) • V (X + k + 1)‖
          = (w (X + k + 1) - w (X + k + 2)) * ‖V (X + k + 1)‖ := by
      intro k hk
      have hc : c (X + k + 1) = (((w (X + k + 1) - w (X + k + 2)) : ℝ) : ℂ) := rfl
      rw [hc, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hcoef k hk)]
    have hcorr : ‖∑ k ∈ Finset.range (m - 1), c (X + k + 1) • V (X + k + 1)‖
        ≤ (w (X + 1) - w (X + m)) * Real.sqrt C := by
      calc ‖∑ k ∈ Finset.range (m - 1), c (X + k + 1) • V (X + k + 1)‖
          ≤ ∑ k ∈ Finset.range (m - 1), ‖c (X + k + 1) • V (X + k + 1)‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (m - 1),
              (w (X + k + 1) - w (X + k + 2)) * ‖V (X + k + 1)‖ := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hterm k hk
        _ ≤ ∑ k ∈ Finset.range (m - 1),
              (w (X + k + 1) - w (X + k + 2)) * Real.sqrt C := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hVle (X + k + 1) (by omega)) (hcoef k hk)
        _ = (∑ k ∈ Finset.range (m - 1), (w (X + k + 1) - w (X + k + 2))) * Real.sqrt C := by
            rw [Finset.sum_mul]
        _ = (w (X + 1) - w (X + m)) * Real.sqrt C := by rw [htel]
    have hboundary : ‖(w (X + m) : ℂ) • V (X + m)‖ = w (X + m) * ‖V (X + m)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hwXm]
    have hS : ‖S‖ ≤ Real.sqrt C := by
      rw [hAbel]
      calc ‖(w (X + m) : ℂ) • V (X + m) + ∑ k ∈ Finset.range m, c (X + k) • V (X + k)‖
          ≤ ‖(w (X + m) : ℂ) • V (X + m)‖
            + ‖∑ k ∈ Finset.range m, c (X + k) • V (X + k)‖ :=
            norm_add_le _ _
        _ = w (X + m) * ‖V (X + m)‖
            + ‖∑ k ∈ Finset.range (m - 1), c (X + k + 1) • V (X + k + 1)‖ := by
            rw [hboundary, hsplit]
        _ ≤ w (X + m) * Real.sqrt C + (w (X + 1) - w (X + m)) * Real.sqrt C := by
            have h1 : w (X + m) * ‖V (X + m)‖ ≤ w (X + m) * Real.sqrt C :=
              mul_le_mul_of_nonneg_left (hVle (X + m) (by omega)) hwXm
            linarith [hcorr]
        _ = w (X + 1) * Real.sqrt C := by ring
        _ ≤ 1 * Real.sqrt C := by
            exact mul_le_mul_of_nonneg_right hwX1 (Real.sqrt_nonneg C)
        _ = Real.sqrt C := by ring
    have hsq : ‖S‖ ^ 2 ≤ C := by
      have h1 : ‖S‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := pow_le_pow_left₀ (norm_nonneg S) hS 2
      rwa [Real.sq_sqrt hC] at h1
    have hgoal : ∑ i ∈ s,
        ‖∑ n ∈ Finset.Ico X (X + m), (w (n + 1) : ℂ) * (A (n + 1) i - A n i)‖ ^ 2 = ‖S‖ ^ 2 := by
      have hpt : ∀ i : α, S.ofLp i =
          ∑ n ∈ Finset.Ico X (X + m), (w (n + 1) : ℂ) * (A (n + 1) i.1 - A n i.1) := by
        intro i
        rw [Finset.sum_Ico_eq_sum_range]
        have hsub : X + m - X = m := by omega
        rw [hsub]
        simp [S, V, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub]
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_eq_attach, ← Finset.sum_attach s]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpt i]
    rw [hgoal]
    exact hsq

end RayClassHeckeMoment

