import RayClassHeckeMoment.WeightedMean
import RayClassHeckeMoment.FinalGap

/-!
# `LongPartial`：长截断点之后有限部分和的统一平方界

论文第 317–349 行（引理 3.6）在 `σ = 1` 时给出
`Σ_{χ ≠ χ₀} ‖R_χ(X_𝔮)‖² ≪ 1`。本文件证明更强的、对**任意有限** `N ≥ X_𝔮`
的一致版本：

`Σ_{χ ≠ χ₀} ‖P_χ(N) − P_χ(X_𝔮)‖² ≤ C`。

证明只用两件事：

* `uStd_abel_error_uniform`：每个类的增量是同一个主项 `δ` 加一个
  `O(1/N𝔮)` 的小误差；
* 有限 `N` 的对角化 `hI4Term_eq`（`FinalGap.lean` 中 `hI4_exists_final`
  的逐点估计的核心）：`δ` 在
  `h_𝔮 Σ_C v_C² − (Σ_C v_C)²` 中严格抵消，只剩小误差的平方和。

因此常数只依赖 `K`，与 `𝔮`、`N` 都无关。
-/

open NumberField Filter Topology
open scoped BigOperators ComplexConjugate

noncomputable section

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **长截断点后的有限部分和一致有界**（论文引理 3.6，`σ = 1`，有限 `N` 版本）。

存在只依赖 `K` 的常数 `C ≥ 0`，使得当 `N𝔮 → ∞` 时，对所有 `N ≥ gapX K 𝔮`，
非主特征上的平方尾和一致不超过 `C`。 -/
theorem longPartial_uniform [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ q : IntegralIdealNZ K in modulusLimit K, ∀ N : ℕ,
        gapX K q.val ≤ N →
        (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
            ‖Pchi K (pinnedWStd K q.val χ) N
              - Pchi K (pinnedWStd K q.val χ) (gapX K q.val)‖ ^ 2) ≤ C := by
  classical
  -- 逐类计数误差的统一常数
  obtain ⟨K₀, hK₀nn, hcount⟩ := classCountStd_bound_uniform K hfin
  -- 与 `hI4_exists_final` 相同的常数与阈值（该文件的逐点界是这里估计的特例）
  let C : ℝ := 2 * (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K)) ^ 2
  let Q0 : ℕ := ⌈8 * BConst K * gapB K + 4⌉₊
  have hC : 0 ≤ C := by
    have hbase : 0 ≤ 256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K) := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (gapB_pos K).le) (Nat.cast_nonneg _))
        (add_nonneg hK₀nn (lambdaK_pos K).le)
    dsimp [C]
    nlinarith [sq_nonneg (256 * gapB K * (classNumber K : ℝ) * (K₀ + lambdaK K))]
  refine ⟨C, hC, ?_⟩
  -- 把 `modulusLimit` 展开成 `N𝔮 → ∞`
  rw [modulusLimit, Filter.eventually_comap]
  refine (Filter.eventually_atTop (α := ℕ)).2 ⟨Q0, ?_⟩
  intro Q hQ q hq
  -- `hQ : Q0 ≤ Q`，`hq : Ideal.absNorm q.val = Q`
  have hQ0le_nat : 8 * BConst K * gapB K + 4 ≤ (Q : ℝ) := by
    have hceil : 8 * BConst K * gapB K + 4 ≤ (Q0 : ℝ) := Nat.le_ceil _
    exact le_trans hceil (by exact_mod_cast hQ)
  have hQdef : (Ideal.absNorm q.val : ℝ) = (Q : ℝ) := by exact_mod_cast hq
  have hQpos : (0 : ℝ) < (Ideal.absNorm q.val : ℝ) := absNorm_pos_real K q.property
  -- 阈值保证 `8·gapB ≤ N𝔮`
  have h8g : 8 * gapB K ≤ (Ideal.absNorm q.val : ℝ) := by
    have hB1 : (1 : ℝ) ≤ BConst K := one_le_BConst K
    have hg : 0 < gapB K := gapB_pos K
    rw [hQdef]
    nlinarith
  have hX1 : 1 ≤ gapX K q.val := gapX_pos K h8g
  intro N hN
  -- 目标平方和就是 `hI4Term`
  have hterm :
      (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
          ‖Pchi K (pinnedWStd K q.val χ) N
            - Pchi K (pinnedWStd K q.val χ) (gapX K q.val)‖ ^ 2)
        = hI4Term K q.val q.property N := by
    unfold hI4Term
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    let z : ℂ := Pchi K (pinnedWStd K q.val χ) N
      - Pchi K (pinnedWStd K q.val χ) (gapX K q.val)
    have hz : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hz.symm
  rw [hterm]
  -- 逐点对角化
  rw [hI4Term_eq K q.val q.property N]
  set v : rayClassGroupStd K q.val → ℝ :=
    fun C => uStd K q.val N C - uStd K q.val (gapX K q.val) C with hvdef
  set δ : ℝ := moduleEMainCoeff (K := K) q.val
    * Real.log ((N : ℝ) / (gapX K q.val : ℝ)) with hδdef
  set e : rayClassGroupStd K q.val → ℝ := fun C => v C - δ with hedef
  have hcardq : ((classesStd K q.val q.property).card : ℝ)
      = (rayClassNumberStd K q.val : ℝ) := by
    haveI hfin0 : Finite (rayClassGroupStd K q.val) :=
      finite_rayClassGroupStd_of_ne_bot K q.val q.property
    haveI : Fintype (rayClassGroupStd K q.val) := Fintype.ofFinite _
    have huniv : classesStd K q.val q.property = Finset.univ :=
      Finset.eq_univ_of_forall (fun C => mem_classesStd K q.val q.property C)
    rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have hveq : ∀ C, v C = δ + e C := by
    intro C
    rw [hedef]
    ring
  -- 每个类的小误差
  set E : ℝ := (K₀ + |moduleEMainCoeff (K := K) q.val|)
    * (256 * gapB K / (Ideal.absNorm q.val : ℝ)) with hEdef
  have hEnn : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (add_nonneg hK₀nn (abs_nonneg _))
      (div_nonneg (mul_nonneg (by norm_num) (gapB_pos K).le) hQpos.le)
  have he : ∀ C ∈ classesStd K q.val q.property, |e C| ≤ E := by
    intro C _
    rw [hedef, hvdef, hδdef, hEdef]
    exact uStd_abel_error_uniform K hfin q.val q.property h8g K₀ hK₀nn
      (hcount q.val q.property) hN C
  -- `δ` 抵消，只剩小误差
  have hcancel := hI4_delta_cancel (classesStd K q.val q.property) v e δ
    (rayClassNumberStd K q.val : ℝ) hcardq hveq
  rw [hcancel]
  rw [← hcardq]
  have hkey := hI4_alg_bound (classesStd K q.val q.property) e E he hEnn
  have hkey' : ((classesStd K q.val q.property).card : ℝ)
      * (∑ C ∈ classesStd K q.val q.property, e C ^ 2)
      - (∑ C ∈ classesStd K q.val q.property, e C) ^ 2
      ≤ 2 * (((classesStd K q.val q.property).card : ℝ) * E) ^ 2 :=
    le_trans (le_abs_self _) hkey
  -- 常数估计
  have hc_le : |moduleEMainCoeff (K := K) q.val| ≤ lambdaK K := by
    have hc0 : 0 ≤ moduleEMainCoeff (K := K) q.val := by
      unfold moduleEMainCoeff
      exact div_nonneg (mul_nonneg (lambdaK_pos K).le (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [abs_of_nonneg hc0]
    unfold moduleEMainCoeff
    have hphiQ : (eulerPhi K q.val : ℝ) ≤ (Ideal.absNorm q.val : ℝ) := by
      exact_mod_cast eulerPhi_le_absNorm K q.val q.property
    have hqcardpos : (0 : ℝ) < (rayClassNumberStd K q.val : ℝ) := by
      haveI hfin0 : Finite (rayClassGroupStd K q.val) :=
        finite_rayClassGroupStd_of_ne_bot K q.val q.property
      haveI : Nonempty (rayClassGroupStd K q.val) := ⟨1⟩
      exact_mod_cast (Nat.card_pos (α := rayClassGroupStd K q.val))
    have hden : (0 : ℝ) < (rayClassNumberStd K q.val : ℝ)
        * (Ideal.absNorm q.val : ℝ) := mul_pos hqcardpos hQpos
    rw [div_le_iff₀ hden]
    have hlam : 0 ≤ lambdaK K := (lambdaK_pos K).le
    have h1 : lambdaK K * (eulerPhi K q.val : ℝ)
        ≤ lambdaK K * (Ideal.absNorm q.val : ℝ) :=
      mul_le_mul_of_nonneg_left hphiQ hlam
    have hq1 : (1 : ℝ) ≤ (rayClassNumberStd K q.val : ℝ) := by
      haveI hfin0 : Finite (rayClassGroupStd K q.val) :=
        finite_rayClassGroupStd_of_ne_bot K q.val q.property
      haveI : Nonempty (rayClassGroupStd K q.val) := ⟨1⟩
      exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α := rayClassGroupStd K q.val)))
    have hqQ : (Ideal.absNorm q.val : ℝ)
        ≤ (rayClassNumberStd K q.val : ℝ) * (Ideal.absNorm q.val : ℝ) := by
      calc (Ideal.absNorm q.val : ℝ)
          = 1 * (Ideal.absNorm q.val : ℝ) := (one_mul _).symm
        _ ≤ (rayClassNumberStd K q.val : ℝ) * (Ideal.absNorm q.val : ℝ) :=
            mul_le_mul_of_nonneg_right hq1 hQpos.le
    have h2 : lambdaK K * (Ideal.absNorm q.val : ℝ)
        ≤ lambdaK K * ((rayClassNumberStd K q.val : ℝ)
            * (Ideal.absNorm q.val : ℝ)) :=
      mul_le_mul_of_nonneg_left hqQ hlam
    linarith
  have hhhq0 : (0 : ℝ) < (rayClassNumberStd K q.val : ℝ) := by
    haveI hfin0 : Finite (rayClassGroupStd K q.val) :=
      finite_rayClassGroupStd_of_ne_bot K q.val q.property
    haveI : Nonempty (rayClassGroupStd K q.val) := ⟨1⟩
    exact_mod_cast (Nat.card_pos (α := rayClassGroupStd K q.val))
  have hhq' : (rayClassNumberStd K q.val : ℝ)
      ≤ (classNumber K : ℝ) * (Ideal.absNorm q.val : ℝ) :=
    rayClassNumberStd_le K hfin q.val q.property
  have hQE : (Ideal.absNorm q.val : ℝ) * E
      ≤ (K₀ + lambdaK K) * (256 * gapB K) := by
    rw [hEdef]
    have h1 : K₀ + |moduleEMainCoeff (K := K) q.val| ≤ K₀ + lambdaK K := by
      linarith
    have h2 : (0 : ℝ) ≤ 256 * gapB K := by
      have := gapB_pos K
      linarith
    calc (Ideal.absNorm q.val : ℝ)
          * ((K₀ + |moduleEMainCoeff (K := K) q.val|)
            * (256 * gapB K / (Ideal.absNorm q.val : ℝ)))
        = (K₀ + |moduleEMainCoeff (K := K) q.val|) * (256 * gapB K) := by
          field_simp [ne_of_gt hQpos]
      _ ≤ (K₀ + lambdaK K) * (256 * gapB K) :=
          mul_le_mul_of_nonneg_right h1 h2
  have hqE : (rayClassNumberStd K q.val : ℝ) * E
      ≤ (classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K)) := by
    calc (rayClassNumberStd K q.val : ℝ) * E
        ≤ ((classNumber K : ℝ) * (Ideal.absNorm q.val : ℝ)) * E :=
          mul_le_mul_of_nonneg_right hhq' hEnn
      _ = (classNumber K : ℝ) * ((Ideal.absNorm q.val : ℝ) * E) := by ring
      _ ≤ (classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K)) :=
          mul_le_mul_of_nonneg_left hQE (Nat.cast_nonneg _)
  calc ((classesStd K q.val q.property).card : ℝ)
          * (∑ C ∈ classesStd K q.val q.property, e C ^ 2)
        - (∑ C ∈ classesStd K q.val q.property, e C) ^ 2
      ≤ 2 * (((classesStd K q.val q.property).card : ℝ) * E) ^ 2 := hkey'
    _ = 2 * (((rayClassNumberStd K q.val : ℝ) * E) ^ 2) := by rw [hcardq]
    _ ≤ 2 * (((classNumber K : ℝ) * ((K₀ + lambdaK K) * (256 * gapB K))) ^ 2) := by
        have hbnn : 0 ≤ (rayClassNumberStd K q.val : ℝ) * E :=
          mul_nonneg (Nat.cast_nonneg _) hEnn
        nlinarith [hqE]
    _ = C := by
        dsimp [C]
        ring

end RayClassHeckeMoment
