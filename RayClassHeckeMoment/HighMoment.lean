import RayClassHeckeMoment.UniformTail
import RayClassHeckeMoment.ShortHighMoment
import RayClassHeckeMoment.HighCutoff

/-!
# `HighMoment`：一般 `2k` 阶矩的一致上界

给定 `UniformMomentTail K`（论文第 767–773 行的尾项估计），对固定正整数 `k`
证明

`(∑_{χ ≠ 1} ‖L(σ,χ)‖^{2k}) / h_𝔮 ≤ B`

对所有 `1 ≤ σ`、`N𝔮 → ∞` 一致。路线是论文第 767–779 行：

* 取整数截断 `T = T(𝔮)`，满足 `T^k ≤ X_𝔮` 且
  `log(N𝔮)^{2k-2}(1/T + 1/h_𝔮) → 0`（`HighCutoff`）；
* 截断部分用 `short_high_moment` 的 `2k` 阶矩界（`ShortHighMoment`）；
* 尾项用 `UniformMomentTail` 的逐点界和平方和界：
  `‖R‖^{2k} = ‖R‖^{2k-2}·‖R‖² ≤ (C log N𝔮)^{2k-2}‖R‖²`。
-/

open NumberField Filter Topology
open scoped BigOperators

noncomputable section

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **一般 `2k` 阶矩的一致上界**（论文第 767–779 行）。 -/
theorem high_moment_of_tail [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (ht : UniformMomentTail K) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, ∀ᶠ q : IntegralIdealNZ K in modulusLimit K, ∀ σ : ℝ, 1 ≤ σ →
      (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
        ‖momentL K σ q χ‖ ^ (2 * k)) / (rayClassNumberStd K q.val : ℝ) ≤ B := by
  classical
  obtain ⟨C, hC, huniform⟩ := ht
  obtain ⟨T, hTev, hTlim⟩ := high_cutoff_exists K hfin k (by omega)
  let D : ℝ := ∑' a : IntegralIdealNZ K,
    divisorK K k a.val ^ 2 / (Ideal.absNorm a.val : ℝ) ^ 2
  have hDnn : 0 ≤ D := by
    dsimp [D]
    exact tsum_nonneg (fun a => by positivity)
  let B : ℝ := 2 ^ (2 * k - 1) * (D + 1)
  refine ⟨B, ?_⟩
  -- 高阶矩余项最终 ≤ 1
  have hsmall : ∀ᶠ q : IntegralIdealNZ K in modulusLimit K,
      C ^ (2 * k - 1) *
        (Real.log (Ideal.absNorm q.val : ℝ) ^ (2 * k - 2) *
          (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))) ≤ 1 := by
    have h := hTlim.const_mul (C ^ (2 * k - 1))
    rw [mul_zero] at h
    have hmem : Set.Iic (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds zero_lt_one
    simpa [mul_comm] using h.eventually hmem
  filter_upwards [huniform, hTev, hsmall] with q hu hT hsmallq
  intro σ hσ
  have hqpos : (0 : ℝ) < (rayClassNumberStd K q.val : ℝ) := classNumberStd_pos K q
  have hQ1 : (1 : ℝ) ≤ (Ideal.absNorm q.val : ℝ) := one_le_idealNorm K q
  have hlog : 0 ≤ Real.log (Ideal.absNorm q.val : ℝ) := Real.log_nonneg hQ1
  have hT1 : 1 ≤ T q := hT.1
  have hTk : (T q) ^ k ≤ gapX K q.val := hT.2
  have hTle : T q ≤ gapX K q.val := by
    have hpow : T q ≤ (T q) ^ k := by
      cases k with
      | zero => omega
      | succ k =>
        rw [pow_succ]
        have h1 : 1 ≤ (T q) ^ k := Nat.one_le_pow k (T q) hT1
        nlinarith
    exact hpow.trans hTk
  obtain ⟨hRpoint, hRsq⟩ := hu σ hσ (T q) hT1 hTle
  -- 截断部分的 2k 阶矩
  have hP : (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentP K σ q χ (T q)‖ ^ (2 * k)) ≤
      (rayClassNumberStd K q.val : ℝ) * D := by
    simpa [momentP, D] using
      (short_high_moment K hfin k q (T q) σ hTk hσ)
  -- 尾项的逐点 2k 阶界
  have hRpow : ∀ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k) ≤
        (C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
          ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2 := by
    intro χ hχ
    have hb := hRpoint χ hχ
    have hnonneg : 0 ≤ C * Real.log (Ideal.absNorm q.val : ℝ) :=
      mul_nonneg hC hlog
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hb (2 * k - 2)
    calc ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k)
        = ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k - 2) *
            ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ (C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
            ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  -- 尾项平方和乘上逐点界
  have hRsum : (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k)) ≤
      (C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
        (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
          ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2) := by
    calc (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
          ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k))
        ≤ ∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
            (C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
              ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2 :=
          Finset.sum_le_sum hRpow
      _ = (C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
            (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
              ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2) := by
          rw [← Finset.mul_sum]
  -- 截断部分归一化
  have hPnorm : (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentP K σ q χ (T q)‖ ^ (2 * k)) /
      (rayClassNumberStd K q.val : ℝ) ≤ D := by
    calc (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
          ‖momentP K σ q χ (T q)‖ ^ (2 * k)) /
          (rayClassNumberStd K q.val : ℝ)
        ≤ ((rayClassNumberStd K q.val : ℝ) * D) /
            (rayClassNumberStd K q.val : ℝ) :=
          div_le_div_of_nonneg_right hP hqpos.le
      _ = D := by field_simp [hqpos.ne']
  -- 尾项归一化
  have hRnorm : (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k)) /
      (rayClassNumberStd K q.val : ℝ) ≤
      C ^ (2 * k - 1) *
        (Real.log (Ideal.absNorm q.val : ℝ) ^ (2 * k - 2) *
          (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))) := by
    have hCL : 0 ≤ C * Real.log (Ideal.absNorm q.val : ℝ) :=
      mul_nonneg hC hlog
    calc (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
          ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k)) /
          (rayClassNumberStd K q.val : ℝ)
        ≤ ((C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
            (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
              ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2)) /
            (rayClassNumberStd K q.val : ℝ) :=
          div_le_div_of_nonneg_right hRsum hqpos.le
      _ = (C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
            ((∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
              ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ 2) /
              (rayClassNumberStd K q.val : ℝ)) := by
          field_simp [hqpos.ne']
      _ ≤ (C * Real.log (Ideal.absNorm q.val : ℝ)) ^ (2 * k - 2) *
            (C * (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))) :=
          mul_le_mul_of_nonneg_left hRsq (pow_nonneg hCL _)
      _ = C ^ (2 * k - 1) *
            (Real.log (Ideal.absNorm q.val : ℝ) ^ (2 * k - 2) *
              (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))) := by
          rw [mul_pow]
          have hCp : C ^ (2 * k - 2) * C = C ^ (2 * k - 1) := by
            rw [← pow_succ]
            congr 1
            omega
          calc C ^ (2 * k - 2) * Real.log (Ideal.absNorm q.val : ℝ) ^ (2 * k - 2) *
                (C * (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ)))
              = (C ^ (2 * k - 2) * C) *
                  (Real.log (Ideal.absNorm q.val : ℝ) ^ (2 * k - 2) *
                    (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))) := by
                ring
            _ = C ^ (2 * k - 1) *
                  (Real.log (Ideal.absNorm q.val : ℝ) ^ (2 * k - 2) *
                    (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))) := by
                rw [hCp]
  -- 三角不等式：`L = P + R`
  have hLsum : (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖momentL K σ q χ‖ ^ (2 * k)) ≤
      2 ^ (2 * k - 1) *
        ((∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
            ‖momentP K σ q χ (T q)‖ ^ (2 * k)) +
          (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
            ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k))) := by
    calc (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
          ‖momentL K σ q χ‖ ^ (2 * k))
        ≤ ∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
            2 ^ (2 * k - 1) *
              (‖momentP K σ q χ (T q)‖ ^ (2 * k) +
                ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k)) := by
          refine Finset.sum_le_sum (fun χ hχ => ?_)
          have hPnonneg : 0 ≤ ‖momentP K σ q χ (T q)‖ := norm_nonneg _
          have hRnonneg : 0 ≤ ‖momentL K σ q χ - momentP K σ q χ (T q)‖ := norm_nonneg _
          have htri : ‖momentL K σ q χ‖ ≤
              ‖momentP K σ q χ (T q)‖ +
                ‖momentL K σ q χ - momentP K σ q χ (T q)‖ := by
            calc ‖momentL K σ q χ‖
                = ‖momentP K σ q χ (T q) +
                    (momentL K σ q χ - momentP K σ q χ (T q))‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          exact (pow_le_pow_left₀ (norm_nonneg _) htri (2 * k)).trans
            (add_pow_le hPnonneg hRnonneg (2 * k))
      _ = 2 ^ (2 * k - 1) *
            ((∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
                ‖momentP K σ q χ (T q)‖ ^ (2 * k)) +
              (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
                ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  -- 合并
  calc (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
        ‖momentL K σ q χ‖ ^ (2 * k)) /
        (rayClassNumberStd K q.val : ℝ)
      ≤ (2 ^ (2 * k - 1) *
          ((∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
              ‖momentP K σ q χ (T q)‖ ^ (2 * k)) +
            (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
              ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k)))) /
          (rayClassNumberStd K q.val : ℝ) :=
        div_le_div_of_nonneg_right hLsum hqpos.le
    _ = 2 ^ (2 * k - 1) *
          ((∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
              ‖momentP K σ q χ (T q)‖ ^ (2 * k)) /
              (rayClassNumberStd K q.val : ℝ) +
            (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
              ‖momentL K σ q χ - momentP K σ q χ (T q)‖ ^ (2 * k)) /
              (rayClassNumberStd K q.val : ℝ)) := by
        field_simp [hqpos.ne']
    _ ≤ 2 ^ (2 * k - 1) * (D + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine add_le_add hPnorm ?_
        exact hRnorm.trans hsmallq
    _ = B := by
        dsimp [B]

end RayClassHeckeMoment
