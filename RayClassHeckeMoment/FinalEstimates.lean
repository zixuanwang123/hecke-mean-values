import RayClassHeckeMoment.StdBridge
import RayClassHeckeMoment.StdEstimates

/-! # `FinalEstimates`：第 5 节数据与最终估计（收敛到定理 1.1） -/
/-
# 第 5 节与最终估计：把四条估计收敛成定理 1.1

本文件是「最终组装」那一层：把论文第 5 节的数据（`StdSection5Data`）和
无条件模块 E、G 的结论接起来，最后落到 `Theorem11StdConclusion`。

主要内容分四块：

1. **四项估计与一条均匀界等价**（`theorem11StdConclusion_iff_threshold`）：
   因为 `I2 = I3 = I4 := 0`、`I1 := S_K` 总能取，四项包装不多给自由度。
   所以真正的目标是 `Theorem11StdConclusion`。
2. **模块 D 的论文版**（`moduleDOnPaperOfLemma24`）：用无条件的引理 2.4 构造
   `ModuleDOnPaper`，把结构要求的实数 `X` 换成 `⌈X⌉₊`。
3. **第 5 节数据包**（`StdSection5Data` 与 `StdSection5Data.ofPchi`）：
   取 `PX = Pchi X`、`PY = Pchi Y` 等，`hY`、`hXc` 由 `LK_eq_Pchi_add_Rchi` 直接得到。
4. **三块缺口**：`StdFinalGap`（第 5 节数据存在）、`ModuleEGap`（模块 E 的逐类收敛）、
   `ModuleGGap`（模块 G 的互素欧拉乘积），以及它们之间、与最终结论之间的推导。

注意：文件里出现的 `rayClassOfIdeal` 属于 `RayClassCorrect` 的无限群 `J/P_𝔮` 接口；
最终定理的链条走标准射线类群的有限群，`J/P_𝔮` 只用于兼容。
-/

universe u_1 u_2 u_3
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
namespace RayClassHeckeMoment

/-- 由「一条均匀误差界」推出「四项估计」。

给定 `C1, C2, C3, C4, Q0` 和四项估计，取均匀常数 `C = C1 + C2 + C3 + C4`。
对每个 `𝔮`，把 `S_K(𝔮)` 拆成 `I1 + I2 + I3 + I4`，用三角不等式把
`|S_K - 主项|` 压到四项之和，再用各自的对数界相加。 -/
theorem uniform_error_of_threshold : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K],
  Theorem11StdEstimatesThreshold K → Theorem11StdConclusion K := by
  intro K _ _ h
  obtain ⟨C1, C2, C3, C4, Q0, hC1, hC2, hC3, hC4, hQ0, hest⟩ := h
  refine ⟨C1 + C2 + C3 + C4, by linarith, Q0, hQ0, ?_⟩
  intro q hq hQ
  obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := hest q hq hQ
  have htri : |I1 + I2 + I3 + I4 - mainTermStd K q|
      ≤ |I1 - mainTermStd K q| + |I2| + |I3| + |I4| := by
    calc |I1 + I2 + I3 + I4 - mainTermStd K q|
        = |(I1 - mainTermStd K q) + I2 + I3 + I4| := by ring_nf
      _ ≤ |(I1 - mainTermStd K q) + I2 + I3| + |I4| := abs_add_le _ _
      _ ≤ (|(I1 - mainTermStd K q) + I2| + |I3|) + |I4| := by
          linarith [abs_add_le (I1 - mainTermStd K q + I2) I3]
      _ ≤ ((|I1 - mainTermStd K q| + |I2|) + |I3|) + |I4| := by
          linarith [abs_add_le (I1 - mainTermStd K q) I2]
      _ = |I1 - mainTermStd K q| + |I2| + |I3| + |I4| := by ring
  calc |SKStd K q - mainTermStd K q|
      = |I1 + I2 + I3 + I4 - mainTermStd K q| := by rw [hS]
    _ ≤ |I1 - mainTermStd K q| + |I2| + |I3| + |I4| := htri
    _ ≤ C1 * Real.log ↑(Ideal.absNorm q) + C2 * Real.log ↑(Ideal.absNorm q)
          + C3 * Real.log ↑(Ideal.absNorm q) + C4 * Real.log ↑(Ideal.absNorm q) := by
        linarith
    _ = (C1 + C2 + C3 + C4) * Real.log ↑(Ideal.absNorm q) := by ring

/-- 由「四项估计」推出「一条均匀误差界」。

反向的直接做法：给定均匀常数 `C`，取 `C1 = C`、`C2 = C3 = C4 = 0`，
并取 `I1 = S_K(𝔮)`、`I2 = I3 = I4 = 0`。这样和式恰好等于 `S_K(𝔮)`，
第一个估计就是原来的均匀界，其余三个是 `0 ≤ 0`。 -/
theorem threshold_of_uniform_error : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K],
  Theorem11StdConclusion K → Theorem11StdEstimatesThreshold K := by
  intro K _ _ h
  obtain ⟨C, hC, Q0, hQ0, hbound⟩ := h
  refine ⟨C, 0, 0, 0, Q0, hC, le_rfl, le_rfl, le_rfl, hQ0, ?_⟩
  intro q hq hQ
  refine ⟨SKStd K q, 0, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · simpa using hbound q hq hQ
  · simp
  · simp
  · simp

/-- 「四项估计」与「一条均匀误差界」等价。

四个 `I2`–`I4` 总可以取 0、`I1` 取 `S_K`，所以四项包装不多给自由度。 -/
theorem theorem11StdConclusion_iff_threshold : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K],
  Theorem11StdConclusion K ↔ Theorem11StdEstimatesThreshold K :=
fun K [Field K] [NumberField K] =>
  { mp := threshold_of_uniform_error K, mpr := uniform_error_of_threshold K }

/-- 由 `Theorem11StdConclusion` 直接得到定理 1.1 的标准形式。 -/
theorem theorem_1_1_std_of_conclusion : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K],
  Theorem11StdConclusion K → Theorem11StdStatement K :=
fun K [Field K] [NumberField K] h _x _x_1 => h

/-- 用无条件的引理 2.4 构造论文版的 `ModuleDOnPaper`。

关键技巧：结构要实数 `X`，引理 2.4 要自然数 `T`，取 `T = ⌈X⌉₊`。 -/
noncomputable def moduleDOnPaperOfLemma24 : (K : Type u_1) →
  [_inst : Field K] →
    [_inst_1 : NumberField K] →
      [NumberField.IsTotallyComplex K] → Module.finrank ℚ K = 2 → ModuleDOnPaper K :=
fun K [Field K] [NumberField K] [NumberField.IsTotallyComplex K] hfin =>
  have h := lemma_2_4 K hfin;
  { H := fun q X => HqCoprime K q ⌈X⌉₊,
    B := h.choose_spec.choose,
    B_ge_one := h.choose_spec.choose_spec.right.left,
    bound := ⟨h.choose, h.choose_spec.choose_spec.left, fun q hq X hX1 hX2 =>
      h.choose_spec.choose_spec.right.right q hq ⌈X⌉₊
        (le_trans hX1 (Nat.le_ceil X))
        (by exact_mod_cast (Nat.ceil_le.mpr hX2))⟩ }

/-- `moduleDOnPaperOfLemma24` 的 `H` 字段就是 `HqCoprime` 在 `⌈X⌉₊` 处的取值。 -/
theorem moduleDOnPaperOfLemma24_H : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K]
  [_inst_2 : NumberField.IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) (q : Ideal (NumberField.RingOfIntegers K))
  (X : ℝ), (moduleDOnPaperOfLemma24 K hfin).H q X = HqCoprime K q ⌈X⌉₊ :=
fun K [Field K] [NumberField K] [NumberField.IsTotallyComplex K] _hfin q X =>
  of_eq_true (eq_self (HqCoprime K q ⌈X⌉₊))

/-- 论文 (2.5) 的无条件版：存在统一常数 `C, B`，使得在 `N𝔮/(8B) ≤ X ≤ N𝔮` 上有
`|H_𝔮(X)² − η_𝔮²| ≤ C(log N𝔮 + 1)`。 -/
theorem exists_sq_error_uncond : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K]
  [NumberField.IsTotallyComplex K],
  Module.finrank ℚ K = 2 →
    ∃ C B,
      0 < C ∧
        1 ≤ B ∧
          ∀ (q : Ideal (NumberField.RingOfIntegers K)),
            q ≠ ⊥ →
              ∀ (X : ℝ),
                ↑(Ideal.absNorm q) / (8 * B) ≤ X →
                  X ≤ ↑(Ideal.absNorm q) →
                    |HqCoprime K q ⌈X⌉₊ ^ 2 - eta K q ^ 2| ≤
                      C * (Real.log ↑(Ideal.absNorm q) + 1) :=
fun K [Field K] [NumberField K] [NumberField.IsTotallyComplex K] hfin =>
  let D := moduleDOnPaperOfLemma24 K hfin;
  Exists.casesOn (ModuleDOnPaper.sq_error K D) fun C h =>
    And.casesOn h fun hC hbd =>
      Exists.intro C
        (Exists.intro D.B
          ⟨hC,
            ⟨D.B_ge_one, fun q hq X hX1 hX2 =>
              have h := hbd q hq X hX1 hX2;
              Eq.mp
                (congrArg (fun _a => |_a ^ 2 - eta K q ^ 2| ≤ C * (Real.log ↑(Ideal.absNorm q) + 1))
                  (moduleDOnPaperOfLemma24_H K hfin q X))
                h⟩⟩)

/-- 第 5 节的双截断数据包。

把「截断参数 `X`、`Y`（都写成自然数），四项主项/误差函数 `PX`、`PY`、`RX`、`RY`，
四个常数 `C1`–`C4`，阈值 `Q0`」以及它们的全部假设打进一个结构，
后续结论只依赖这包数据存在。字段说明：

* `PX`、`PY`：`P_χ(X)`、`P_χ(Y)`，即主项部分的截断；
* `RX`、`RY`：`R_χ(X)`、`R_χ(Y)`，即误差部分的截断；
* `hY`：`L_K(1,χ)` 在 `Y` 处的截断展开；
* `hXc`：`X` 处的截断展开取复共轭后的形式；
* `hI1`–`hI4`：论文中的四项估计，阈值统一为 `Q0 ≤ N𝔮`。 -/
structure StdSection5Data (K : Type u_2) [Field K] [NumberField K] : Type u_2 where
  X : ℕ
  Y : ℕ
  PX : (q : Ideal (NumberField.RingOfIntegers K)) → RayCharStd K q → ℂ
  PY : (q : Ideal (NumberField.RingOfIntegers K)) → RayCharStd K q → ℂ
  RX : (q : Ideal (NumberField.RingOfIntegers K)) → RayCharStd K q → ℂ
  RY : (q : Ideal (NumberField.RingOfIntegers K)) → RayCharStd K q → ℂ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  C4 : ℝ
  Q0 : ℝ
  hC1 : 0 < C1
  hC2 : 0 ≤ C2
  hC3 : 0 ≤ C3
  hC4 : 0 ≤ C4
  hQ0 : 2 ≤ Q0
  hY : ∀ (q : Ideal (NumberField.RingOfIntegers K)), q ≠ ⊥ →
      ∀ (χ : RayCharStd K q), χ ≠ 1 → LK K (pinnedWStd K q χ) = PY q χ + RY q χ
  hXc : ∀ (q : Ideal (NumberField.RingOfIntegers K)), q ≠ ⊥ →
      ∀ (χ : RayCharStd K q), χ ≠ 1 →
        (starRingEnd ℂ) (LK K (pinnedWStd K q χ)) =
          (starRingEnd ℂ) (PX q χ) + (starRingEnd ℂ) (RX q χ)
  hI1 : ∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
      Q0 ≤ ↑(Ideal.absNorm q) →
        |(∑ χ ∈ nonPrincipalCharsStd K q _hq, PY q χ * (starRingEnd ℂ) (PX q χ)).re -
              mainTermStd K q| ≤
          C1 * Real.log ↑(Ideal.absNorm q)
  hI2 : ∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
      Q0 ≤ ↑(Ideal.absNorm q) →
        |(∑ χ ∈ nonPrincipalCharsStd K q _hq, PY q χ * (starRingEnd ℂ) (RX q χ)).re| ≤
          C2 * Real.log ↑(Ideal.absNorm q)
  hI3 : ∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
      Q0 ≤ ↑(Ideal.absNorm q) →
        |(∑ χ ∈ nonPrincipalCharsStd K q _hq, RY q χ * (starRingEnd ℂ) (PX q χ)).re| ≤
          C3 * Real.log ↑(Ideal.absNorm q)
  hI4 : ∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
      Q0 ≤ ↑(Ideal.absNorm q) →
        |(∑ χ ∈ nonPrincipalCharsStd K q _hq, RY q χ * (starRingEnd ℂ) (RX q χ)).re| ≤
          C4 * Real.log ↑(Ideal.absNorm q)

/-- 由第 5 节的数据包推出 `Theorem11StdConclusion`。

取 `C = C1 + C2 + C3 + C4`，把 `S_K` 拆成四项、用三角不等式相加。 -/
theorem theorem11StdConclusion_of_section5Data : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K] (_D : StdSection5Data K), Theorem11StdConclusion K :=
fun K [Field K] [NumberField K] D =>
  Exists.intro (D.C1 + D.C2 + D.C3 + D.C4)
    ⟨lt_of_not_ge fun a =>
        Mathlib.Tactic.Linarith.lt_irrefl
          (Eq.mp
            (congrArg (fun _a => _a < 0)
              (Mathlib.Tactic.Ring.of_eq
                (Mathlib.Tactic.Ring.Common.add_congr
                  (Mathlib.Tactic.Ring.Common.add_congr
                    (Mathlib.Tactic.Ring.Common.add_congr
                      (Mathlib.Tactic.Ring.Common.add_congr
                        (Mathlib.Tactic.Ring.Common.sub_congr
                          (Mathlib.Tactic.Ring.Common.add_congr
                            (Mathlib.Tactic.Ring.Common.add_congr
                              (Mathlib.Tactic.Ring.Common.add_congr
                                (Mathlib.Tactic.Ring.Common.atom_pf D.C1 rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C1 ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.atom_pf D.C2 rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C2 ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                              (Mathlib.Tactic.Ring.Common.atom_pf D.C3 rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a => D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C3 ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                            (Mathlib.Tactic.Ring.Common.atom_pf D.C4 rfl
                              (Eq.mpr
                                (id
                                  (congrArg (fun _a => D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C4 ^ Nat.rawCast 1 * _a)
                                    (Eq.symm rfl)))
                                (Eq.refl (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))
                          (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                          (Mathlib.Tactic.Ring.Common.sub_pf Mathlib.Tactic.Ring.Common.neg_zero
                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                              (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                  (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                    (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))))
                        (Mathlib.Tactic.Ring.Common.sub_congr
                          (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                          (Mathlib.Tactic.Ring.Common.atom_pf D.C1 rfl
                            (Eq.mpr
                              (id
                                (congrArg (fun _a => D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C1 ^ Nat.rawCast 1 * _a)
                                  (Eq.symm rfl)))
                              (Eq.refl (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                          (Mathlib.Tactic.Ring.Common.sub_pf
                            (Mathlib.Tactic.Ring.Common.neg_add
                              (Mathlib.Tactic.Ring.Common.neg_mul D.C1 (Nat.rawCast 1)
                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                  (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                    (Eq.refl (Int.negOfNat 1)))))
                              Mathlib.Tactic.Ring.Common.neg_zero)
                            (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                              (D.C1 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                          (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C1 (Nat.rawCast 1)
                            (Mathlib.Meta.NormNum.IsInt.to_isNat
                              (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0)))))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                            (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 +
                              (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 + (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))
                      (Mathlib.Tactic.Ring.Common.sub_congr
                        (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                        (Mathlib.Tactic.Ring.Common.atom_pf D.C2 rfl
                          (Eq.mpr
                            (id
                              (congrArg (fun _a => D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C2 ^ Nat.rawCast 1 * _a)
                                (Eq.symm rfl)))
                            (Eq.refl (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                        (Mathlib.Tactic.Ring.Common.sub_pf
                          (Mathlib.Tactic.Ring.Common.neg_add
                            (Mathlib.Tactic.Ring.Common.neg_mul D.C2 (Nat.rawCast 1)
                              (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Eq.refl (Int.negOfNat 1)))))
                            Mathlib.Tactic.Ring.Common.neg_zero)
                          (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                            (D.C2 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                        (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C2 (Nat.rawCast 1)
                          (Mathlib.Meta.NormNum.IsInt.to_isNat
                            (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                              (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                              (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0)))))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                          (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 + (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                    (Mathlib.Tactic.Ring.Common.sub_congr
                      (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                      (Mathlib.Tactic.Ring.Common.atom_pf D.C3 rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C3 ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.sub_pf
                        (Mathlib.Tactic.Ring.Common.neg_add
                          (Mathlib.Tactic.Ring.Common.neg_mul D.C3 (Nat.rawCast 1)
                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                              (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Eq.refl (Int.negOfNat 1)))))
                          Mathlib.Tactic.Ring.Common.neg_zero)
                        (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                          (D.C3 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                      (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C3 (Nat.rawCast 1)
                        (Mathlib.Meta.NormNum.IsInt.to_isNat
                          (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                            (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                            (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0)))))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                  (Mathlib.Tactic.Ring.Common.sub_congr
                    (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                    (Mathlib.Tactic.Ring.Common.atom_pf D.C4 rfl
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C4 ^ Nat.rawCast 1 * _a)
                            (Eq.symm rfl)))
                        (Eq.refl (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                    (Mathlib.Tactic.Ring.Common.sub_pf
                      (Mathlib.Tactic.Ring.Common.neg_add
                        (Mathlib.Tactic.Ring.Common.neg_mul D.C4 (Nat.rawCast 1)
                          (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                            (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                              (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                              (Eq.refl (Int.negOfNat 1)))))
                        Mathlib.Tactic.Ring.Common.neg_zero)
                      (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                        (D.C4 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))
                  (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                    (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C4 (Nat.rawCast 1)
                      (Mathlib.Meta.NormNum.IsInt.to_isNat
                        (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                          (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0)))))
                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add 0)))
                (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))))
            (Mathlib.Tactic.Linarith.add_lt_of_neg_of_le
              (Mathlib.Tactic.Linarith.add_lt_of_neg_of_le
                (Mathlib.Tactic.Linarith.add_lt_of_neg_of_le
                  (Mathlib.Tactic.Linarith.add_lt_of_le_of_neg (Mathlib.Tactic.Linarith.sub_nonpos_of_le a)
                    (Mathlib.Tactic.Linarith.sub_neg_of_lt D.hC1))
                  (Mathlib.Tactic.Linarith.sub_nonpos_of_le D.hC2))
                (Mathlib.Tactic.Linarith.sub_nonpos_of_le D.hC3))
              (Mathlib.Tactic.Linarith.sub_nonpos_of_le D.hC4))),
      Exists.intro D.Q0
        ⟨D.hQ0, fun q hq hQ =>
          have hSK :=
            Eq.mpr
              (id
                (congrArg
                  (fun _a =>
                    _a =
                      ∑ χ ∈ nonPrincipalCharsStd K q hq,
                        Complex.normSq (LK K (pinnedWStd K q χ)))
                  (SKStd_eq_sum K q hq)))
              (Finset.sum_congr rfl fun χ _x =>
                Eq.symm (Complex.normSq_eq_norm_sq (LK K (pinnedWStd K q χ))));
          have hY := fun χ hχ => D.hY q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ);
          have hXc := fun χ hχ => D.hXc q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ);
          have hdec :=
            double_truncation (nonPrincipalCharsStd K q hq)
              (fun χ => LK K (pinnedWStd K q χ)) (D.PX q) (D.PY q) (D.RX q)
              (D.RY q) hY hXc;
          let I1 := (∑ χ ∈ nonPrincipalCharsStd K q hq, D.PY q χ * (starRingEnd ℂ) (D.PX q χ)).re;
          have hI1def := rfl;
          let I2 := (∑ χ ∈ nonPrincipalCharsStd K q hq, D.PY q χ * (starRingEnd ℂ) (D.RX q χ)).re;
          have hI2def := rfl;
          let I3 := (∑ χ ∈ nonPrincipalCharsStd K q hq, D.RY q χ * (starRingEnd ℂ) (D.PX q χ)).re;
          have hI3def := rfl;
          let I4 := (∑ χ ∈ nonPrincipalCharsStd K q hq, D.RY q χ * (starRingEnd ℂ) (D.RX q χ)).re;
          have hI4def := rfl;
          have hSK4 :=
            Eq.mpr (id (congrArg (fun _a => _a = I1 + I2 + I3 + I4) hSK))
              (Eq.mpr
                (id
                  (congrArg (fun _a => _a = I1 + I2 + I3 + I4)
                    (Eq.mp
                      (congrArg
                        (fun _a =>
                          ∑ χ ∈ nonPrincipalCharsStd K q hq,
                              Complex.normSq
                                ((fun χ => LK K (pinnedWStd K q χ)) χ) =
                            I1 + I2 + I3 + _a)
                        (have this := rfl;
                        this))
                      (Eq.mp
                        (congrArg
                          (fun _a =>
                            ∑ χ ∈ nonPrincipalCharsStd K q hq,
                                Complex.normSq
                                  ((fun χ => LK K (pinnedWStd K q χ)) χ) =
                              I1 + I2 + _a +
                                (∑ χ ∈ nonPrincipalCharsStd K q hq,
                                    D.RY q χ * (starRingEnd ℂ) (D.RX q χ)).re)
                          (have this := rfl;
                          this))
                        (Eq.mp
                          (congrArg
                            (fun _a =>
                              ∑ χ ∈ nonPrincipalCharsStd K q hq,
                                  Complex.normSq
                                    ((fun χ => LK K (pinnedWStd K q χ)) χ) =
                                I1 + _a +
                                    (∑ χ ∈ nonPrincipalCharsStd K q hq,
                                        D.RY q χ * (starRingEnd ℂ) (D.PX q χ)).re +
                                  (∑ χ ∈ nonPrincipalCharsStd K q hq,
                                      D.RY q χ * (starRingEnd ℂ) (D.RX q χ)).re)
                            (have this := rfl;
                            this))
                          (Eq.mp
                            (congrArg
                              (fun _a =>
                                ∑ χ ∈ nonPrincipalCharsStd K q hq,
                                    Complex.normSq
                                      ((fun χ => LK K (pinnedWStd K q χ)) χ) =
                                  _a +
                                        (∑ χ ∈ nonPrincipalCharsStd K q hq,
                                            D.PY q χ * (starRingEnd ℂ) (D.RX q χ)).re +
                                      (∑ χ ∈ nonPrincipalCharsStd K q hq,
                                          D.RY q χ * (starRingEnd ℂ) (D.PX q χ)).re +
                                    (∑ χ ∈ nonPrincipalCharsStd K q hq,
                                        D.RY q χ * (starRingEnd ℂ) (D.RX q χ)).re)
                              (have this := rfl;
                              this))
                            hdec))))))
                (Eq.refl (I1 + I2 + I3 + I4)));
          have h1 :=
            Eq.mpr
              (id
                (congrArg (fun _a => |_a - mainTermStd K q| ≤ D.C1 * Real.log (↑(Ideal.absNorm q) : ℝ))
                  hI1def))
              (D.hI1 q hq hQ);
          have h2 :=
            Eq.mpr (id (congrArg (fun _a => |_a| ≤ D.C2 * Real.log (↑(Ideal.absNorm q) : ℝ)) hI2def)) (D.hI2 q hq hQ);
          have h3 :=
            Eq.mpr (id (congrArg (fun _a => |_a| ≤ D.C3 * Real.log (↑(Ideal.absNorm q) : ℝ)) hI3def)) (D.hI3 q hq hQ);
          have h4 :=
            Eq.mpr (id (congrArg (fun _a => |_a| ≤ D.C4 * Real.log (↑(Ideal.absNorm q) : ℝ)) hI4def)) (D.hI4 q hq hQ);
          have _hlog0 :=
            Real.log_nonneg
              (have h2Q := le_trans D.hQ0 hQ;
              le_of_not_gt fun a =>
                Mathlib.Tactic.Linarith.lt_irrefl
                  (Eq.mp
                    (congrArg (fun _a => _a < 0)
                      (Mathlib.Tactic.Ring.of_eq
                        (Mathlib.Tactic.Ring.Common.add_congr
                          (Mathlib.Tactic.Ring.Common.add_congr
                            (Mathlib.Tactic.Ring.Common.neg_congr
                              (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))
                              (Mathlib.Tactic.Ring.Common.neg_add
                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                  (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                    (Eq.refl (Int.negOfNat 1))))
                                Mathlib.Tactic.Ring.Common.neg_zero))
                            (Mathlib.Tactic.Ring.Common.sub_congr
                              (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2)))
                              (Mathlib.Tactic.Ring.Common.atom_pf ((↑(Ideal.absNorm q) : ℝ)) rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a =>
                                        (↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                          (↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl ((↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.sub_pf
                                (Mathlib.Tactic.Ring.Common.neg_add
                                  (Mathlib.Tactic.Ring.Common.neg_mul ((↑(Ideal.absNorm q) : ℝ)) (Nat.rawCast 1)
                                    (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                      (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                        (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                        (Eq.refl (Int.negOfNat 1)))))
                                  Mathlib.Tactic.Ring.Common.neg_zero)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt (Nat.rawCast 2)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    ((↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0)))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_overlap
                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                (Mathlib.Meta.NormNum.IsInt.to_isNat
                                  (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                    (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 2))
                                    (Eq.refl (Int.ofNat 1)))))
                              (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                ((↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))
                          (Mathlib.Tactic.Ring.Common.sub_congr
                            (Mathlib.Tactic.Ring.Common.atom_pf ((↑(Ideal.absNorm q) : ℝ)) rfl
                              (Eq.mpr
                                (id
                                  (congrArg
                                    (fun _a =>
                                      (↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                        (↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * _a)
                                    (Eq.symm rfl)))
                                (Eq.refl ((↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                            (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))
                            (Mathlib.Tactic.Ring.Common.sub_pf
                              (Mathlib.Tactic.Ring.Common.neg_add
                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                  (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                    (Eq.refl (Int.negOfNat 1))))
                                Mathlib.Tactic.Ring.Common.neg_zero)
                              (Mathlib.Tactic.Ring.Common.add_pf_add_gt (Int.negOfNat 1).rawCast
                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                  ((↑(Ideal.absNorm q) : ℝ) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                            (Mathlib.Meta.NormNum.IsInt.to_isNat
                              (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                              (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero ((↑(Ideal.absNorm q) : ℝ)) (Nat.rawCast 1)
                                (Mathlib.Meta.NormNum.IsInt.to_isNat
                                  (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                    (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                    (Eq.refl (Int.ofNat 0)))))
                              (Mathlib.Tactic.Ring.Common.add_pf_zero_add 0))))
                        (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))))
                    (Mathlib.Tactic.Linarith.add_neg
                      (Mathlib.Tactic.Linarith.add_lt_of_neg_of_le (neg_neg_of_pos Mathlib.Tactic.Linarith.zero_lt_one)
                        (Mathlib.Tactic.Linarith.sub_nonpos_of_le h2Q))
                      (Mathlib.Tactic.Linarith.sub_neg_of_lt a))));
          have hsub :=
            Eq.mpr
              (id
                (congrArg
                  (fun _a =>
                    _a - mainTermStd K q = I1 - mainTermStd K q + I2 + I3 + I4)
                  hSK4))
              (Mathlib.Tactic.Ring.of_eq
                (Mathlib.Tactic.Ring.Common.sub_congr
                  (Mathlib.Tactic.Ring.Common.add_congr
                    (Mathlib.Tactic.Ring.Common.add_congr
                      (Mathlib.Tactic.Ring.Common.add_congr
                        (Mathlib.Tactic.Ring.Common.atom_pf I1 rfl
                          (Eq.mpr
                            (id
                              (congrArg (fun _a => I1 ^ Nat.rawCast 1 * Nat.rawCast 1 = I1 ^ Nat.rawCast 1 * _a)
                                (Eq.symm rfl)))
                            (Eq.refl (I1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                        (Mathlib.Tactic.Ring.Common.atom_pf I2 rfl
                          (Eq.mpr
                            (id
                              (congrArg (fun _a => I2 ^ Nat.rawCast 1 * Nat.rawCast 1 = I2 ^ Nat.rawCast 1 * _a)
                                (Eq.symm rfl)))
                            (Eq.refl (I2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.add_pf_zero_add (I2 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                      (Mathlib.Tactic.Ring.Common.atom_pf I3 rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => I3 ^ Nat.rawCast 1 * Nat.rawCast 1 = I3 ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (I3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.add_pf_zero_add (I3 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                    (Mathlib.Tactic.Ring.Common.atom_pf I4 rfl
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => I4 ^ Nat.rawCast 1 * Nat.rawCast 1 = I4 ^ Nat.rawCast 1 * _a)
                            (Eq.symm rfl)))
                        (Eq.refl (I4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I3 ^ Nat.rawCast 1 * Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.add_pf_zero_add (I4 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))
                  (Mathlib.Tactic.Ring.Common.atom_pf (mainTermStd K q) rfl
                    (Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            mainTermStd K q ^ Nat.rawCast 1 * Nat.rawCast 1 =
                              mainTermStd K q ^ Nat.rawCast 1 * _a)
                          (Eq.symm rfl)))
                      (Eq.refl (mainTermStd K q ^ Nat.rawCast 1 * Nat.rawCast 1))))
                  (Mathlib.Tactic.Ring.Common.sub_pf
                    (Mathlib.Tactic.Ring.Common.neg_add
                      (Mathlib.Tactic.Ring.Common.neg_mul (mainTermStd K q) (Nat.rawCast 1)
                        (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                          (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                            (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                            (Eq.refl (Int.negOfNat 1)))))
                      Mathlib.Tactic.Ring.Common.neg_zero)
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I3 ^ Nat.rawCast 1 * Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I4 ^ Nat.rawCast 1 * Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                              (mainTermStd K q ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast +
                                0))))))))
                (Mathlib.Tactic.Ring.Common.add_congr
                  (Mathlib.Tactic.Ring.Common.add_congr
                    (Mathlib.Tactic.Ring.Common.add_congr
                      (Mathlib.Tactic.Ring.Common.sub_congr
                        (Mathlib.Tactic.Ring.Common.atom_pf I1 rfl
                          (Eq.mpr
                            (id
                              (congrArg (fun _a => I1 ^ Nat.rawCast 1 * Nat.rawCast 1 = I1 ^ Nat.rawCast 1 * _a)
                                (Eq.symm rfl)))
                            (Eq.refl (I1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                        (Mathlib.Tactic.Ring.Common.atom_pf (mainTermStd K q) rfl
                          (Eq.mpr
                            (id
                              (congrArg
                                (fun _a =>
                                  mainTermStd K q ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                    mainTermStd K q ^ Nat.rawCast 1 * _a)
                                (Eq.symm rfl)))
                            (Eq.refl (mainTermStd K q ^ Nat.rawCast 1 * Nat.rawCast 1))))
                        (Mathlib.Tactic.Ring.Common.sub_pf
                          (Mathlib.Tactic.Ring.Common.neg_add
                            (Mathlib.Tactic.Ring.Common.neg_mul (mainTermStd K q) (Nat.rawCast 1)
                              (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Eq.refl (Int.negOfNat 1)))))
                            Mathlib.Tactic.Ring.Common.neg_zero)
                          (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                              (mainTermStd K q ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0)))))
                      (Mathlib.Tactic.Ring.Common.atom_pf I2 rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => I2 ^ Nat.rawCast 1 * Nat.rawCast 1 = I2 ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (I2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_add_gt (I2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                            (mainTermStd K q ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0)))))
                    (Mathlib.Tactic.Ring.Common.atom_pf I3 rfl
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => I3 ^ Nat.rawCast 1 * Nat.rawCast 1 = I3 ^ Nat.rawCast 1 * _a)
                            (Eq.symm rfl)))
                        (Eq.refl (I3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_add_gt (I3 ^ Nat.rawCast 1 * Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                            (mainTermStd K q ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))))
                  (Mathlib.Tactic.Ring.Common.atom_pf I4 rfl
                    (Eq.mpr
                      (id
                        (congrArg (fun _a => I4 ^ Nat.rawCast 1 * Nat.rawCast 1 = I4 ^ Nat.rawCast 1 * _a)
                          (Eq.symm rfl)))
                      (Eq.refl (I4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (I3 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_add_gt (I4 ^ Nat.rawCast 1 * Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                            (mainTermStd K q ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))))));
          have htri :=
            have h34 := abs_add_le (I1 - mainTermStd K q + I2 + I3) I4;
            have h23 := abs_add_le (I1 - mainTermStd K q + I2) I3;
            have h12 := abs_add_le (I1 - mainTermStd K q) I2;
            le_of_not_gt fun a =>
              Mathlib.Tactic.Linarith.lt_irrefl
                (Eq.mp
                  (congrArg (fun _a => _a < 0)
                    (Mathlib.Tactic.Ring.of_eq
                      (Mathlib.Tactic.Ring.Common.add_congr
                        (Mathlib.Tactic.Ring.Common.add_congr
                          (Mathlib.Tactic.Ring.Common.add_congr
                            (Mathlib.Tactic.Ring.Common.sub_congr
                              (Mathlib.Tactic.Ring.Common.atom_pf
                                |I1 - mainTermStd K q + I2 + I3 + I4| rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a =>
                                        |I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                            Nat.rawCast 1 =
                                          |I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                            _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl
                                    (|I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                      Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.add_congr
                                (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q + I2 + I3|
                                  rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a =>
                                          |I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 *
                                              Nat.rawCast 1 =
                                            |I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl
                                      (|I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 *
                                        Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.atom_pf |I4| rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => |I4| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I4| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                              (Mathlib.Tactic.Ring.Common.sub_pf
                                (Mathlib.Tactic.Ring.Common.neg_add
                                  (Mathlib.Tactic.Ring.Common.neg_mul
                                    |I1 - mainTermStd K q + I2 + I3| (Nat.rawCast 1)
                                    (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                      (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                        (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                        (Eq.refl (Int.negOfNat 1)))))
                                  (Mathlib.Tactic.Ring.Common.neg_add
                                    (Mathlib.Tactic.Ring.Common.neg_mul |I4| (Nat.rawCast 1)
                                      (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                        (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                          (Eq.refl (Int.negOfNat 1)))))
                                    Mathlib.Tactic.Ring.Common.neg_zero))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                    Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (|I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 *
                                        (Int.negOfNat 1).rawCast +
                                      (|I4| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))))
                            (Mathlib.Tactic.Ring.Common.sub_congr
                              (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q + I2 + I3|
                                rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a =>
                                        |I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 *
                                            Nat.rawCast 1 =
                                          |I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl
                                    (|I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 *
                                      Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.add_congr
                                (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q + I2| rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a =>
                                          |I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 *
                                              Nat.rawCast 1 =
                                            |I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl
                                      (|I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 *
                                        Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.atom_pf |I3| rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => |I3| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I3| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                              (Mathlib.Tactic.Ring.Common.sub_pf
                                (Mathlib.Tactic.Ring.Common.neg_add
                                  (Mathlib.Tactic.Ring.Common.neg_mul |I1 - mainTermStd K q + I2|
                                    (Nat.rawCast 1)
                                    (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                      (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                        (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                        (Eq.refl (Int.negOfNat 1)))))
                                  (Mathlib.Tactic.Ring.Common.neg_add
                                    (Mathlib.Tactic.Ring.Common.neg_mul |I3| (Nat.rawCast 1)
                                      (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                        (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                          (Eq.refl (Int.negOfNat 1)))))
                                    Mathlib.Tactic.Ring.Common.neg_zero))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I1 - mainTermStd K q + I2 + I3| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (|I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 *
                                        (Int.negOfNat 1).rawCast +
                                      (|I3| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                              (|I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                Nat.rawCast 1)
                              (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero
                                  |I1 - mainTermStd K q + I2 + I3| (Nat.rawCast 1)
                                  (Mathlib.Meta.NormNum.IsInt.to_isNat
                                    (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                      (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                      (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                      (Eq.refl (Int.ofNat 0)))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I4| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (|I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 *
                                        (Int.negOfNat 1).rawCast +
                                      (|I3| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0)))))))
                          (Mathlib.Tactic.Ring.Common.sub_congr
                            (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q + I2| rfl
                              (Eq.mpr
                                (id
                                  (congrArg
                                    (fun _a =>
                                      |I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                        |I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 * _a)
                                    (Eq.symm rfl)))
                                (Eq.refl
                                  (|I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                            (Mathlib.Tactic.Ring.Common.add_congr
                              (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q| rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a =>
                                        |I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                          |I1 - mainTermStd K q| ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl
                                    (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.atom_pf |I2| rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a => |I2| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I2| ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                  (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                            (Mathlib.Tactic.Ring.Common.sub_pf
                              (Mathlib.Tactic.Ring.Common.neg_add
                                (Mathlib.Tactic.Ring.Common.neg_mul |I1 - mainTermStd K q|
                                  (Nat.rawCast 1)
                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                    (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                      (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                      (Eq.refl (Int.negOfNat 1)))))
                                (Mathlib.Tactic.Ring.Common.neg_add
                                  (Mathlib.Tactic.Ring.Common.neg_mul |I2| (Nat.rawCast 1)
                                    (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                      (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                        (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                        (Eq.refl (Int.negOfNat 1)))))
                                  Mathlib.Tactic.Ring.Common.neg_zero))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                (|I1 - mainTermStd K q + I2| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                  (|I1 - mainTermStd K q| ^ Nat.rawCast 1 *
                                      (Int.negOfNat 1).rawCast +
                                    (|I2| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                            (|I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 * Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.Common.add_pf_add_lt (|I4| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast)
                              (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero
                                  |I1 - mainTermStd K q + I2| (Nat.rawCast 1)
                                  (Mathlib.Meta.NormNum.IsInt.to_isNat
                                    (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                      (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                      (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                      (Eq.refl (Int.ofNat 0)))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I3| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (|I1 - mainTermStd K q| ^ Nat.rawCast 1 *
                                        (Int.negOfNat 1).rawCast +
                                      (|I2| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))))))
                        (Mathlib.Tactic.Ring.Common.sub_congr
                          (Mathlib.Tactic.Ring.Common.add_congr
                            (Mathlib.Tactic.Ring.Common.add_congr
                              (Mathlib.Tactic.Ring.Common.add_congr
                                (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q| rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a =>
                                          |I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                            |I1 - mainTermStd K q| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl
                                      (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.atom_pf |I2| rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => |I2| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I2| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                    (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                              (Mathlib.Tactic.Ring.Common.atom_pf |I3| rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a => |I3| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I3| ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_gt (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                  (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                    (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                            (Mathlib.Tactic.Ring.Common.atom_pf |I4| rfl
                              (Eq.mpr
                                (id
                                  (congrArg (fun _a => |I4| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I4| ^ Nat.rawCast 1 * _a)
                                    (Eq.symm rfl)))
                                (Eq.refl (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_gt (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1)
                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                  (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                    (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))
                          (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q + I2 + I3 + I4|
                            rfl
                            (Eq.mpr
                              (id
                                (congrArg
                                  (fun _a =>
                                    |I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                        Nat.rawCast 1 =
                                      |I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 * _a)
                                  (Eq.symm rfl)))
                              (Eq.refl
                                (|I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                  Nat.rawCast 1))))
                          (Mathlib.Tactic.Ring.Common.sub_pf
                            (Mathlib.Tactic.Ring.Common.neg_add
                              (Mathlib.Tactic.Ring.Common.neg_mul
                                |I1 - mainTermStd K q + I2 + I3 + I4| (Nat.rawCast 1)
                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                  (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                    (Eq.refl (Int.negOfNat 1)))))
                              Mathlib.Tactic.Ring.Common.neg_zero)
                            (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                              (|I1 - mainTermStd K q + I2 + I3 + I4| ^ Nat.rawCast 1 *
                                (Int.negOfNat 1).rawCast)
                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                  (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                    (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1 +
                                      (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                          (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero
                            |I1 - mainTermStd K q + I2 + I3 + I4| (Nat.rawCast 1)
                            (Mathlib.Meta.NormNum.IsInt.to_isNat
                              (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0)))))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                            (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero |I4| (Nat.rawCast 1)
                              (Mathlib.Meta.NormNum.IsInt.to_isNat
                                (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Eq.refl (Int.ofNat 0)))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                              (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero |I3| (Nat.rawCast 1)
                                (Mathlib.Meta.NormNum.IsInt.to_isNat
                                  (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                    (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                    (Eq.refl (Int.ofNat 0)))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero
                                  |I1 - mainTermStd K q| (Nat.rawCast 1)
                                  (Mathlib.Meta.NormNum.IsInt.to_isNat
                                    (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                      (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                      (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                      (Eq.refl (Int.ofNat 0)))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                  (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero |I2| (Nat.rawCast 1)
                                    (Mathlib.Meta.NormNum.IsInt.to_isNat
                                      (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                        (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                        (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                        (Eq.refl (Int.ofNat 0)))))
                                  (Mathlib.Tactic.Ring.Common.add_pf_zero_add 0)))))))
                      (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))))
                  (Mathlib.Tactic.Linarith.add_lt_of_le_of_neg
                    (Mathlib.Tactic.Linarith.add_nonpos
                      (Mathlib.Tactic.Linarith.add_nonpos (Mathlib.Tactic.Linarith.sub_nonpos_of_le h34)
                        (Mathlib.Tactic.Linarith.sub_nonpos_of_le h23))
                      (Mathlib.Tactic.Linarith.sub_nonpos_of_le h12))
                    (Mathlib.Tactic.Linarith.sub_neg_of_lt a)));
          Trans.trans
            (Trans.trans
              (Trans.trans
                (Eq.mpr
                  (id (congrArg (fun _a => |_a| = |I1 - mainTermStd K q + I2 + I3 + I4|) hsub))
                  (Eq.refl |I1 - mainTermStd K q + I2 + I3 + I4|))
                htri)
              (le_of_not_gt fun a =>
                Mathlib.Tactic.Linarith.lt_irrefl
                  (Eq.mp
                    (congrArg (fun _a => _a < 0)
                      (Mathlib.Tactic.Ring.of_eq
                        (Mathlib.Tactic.Ring.Common.add_congr
                          (Mathlib.Tactic.Ring.Common.add_congr
                            (Mathlib.Tactic.Ring.Common.add_congr
                              (Mathlib.Tactic.Ring.Common.add_congr
                                (Mathlib.Tactic.Ring.Common.sub_congr
                                  (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q| rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a =>
                                            |I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                              |I1 - mainTermStd K q| ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl
                                        (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.mul_congr
                                    (Mathlib.Tactic.Ring.Common.atom_pf D.C1 rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a => D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C1 ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a =>
                                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                                Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.add_mul
                                      (Mathlib.Tactic.Ring.Common.mul_add
                                        (Mathlib.Tactic.Ring.Common.mul_pf_left D.C1 (Nat.rawCast 1)
                                          (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                            (Nat.rawCast 1)
                                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                              (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                        (Mathlib.Tactic.Ring.Common.mul_zero (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          (D.C1 ^ Nat.rawCast 1 *
                                              (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                            0)))
                                      (Mathlib.Tactic.Ring.Common.zero_mul
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        (D.C1 ^ Nat.rawCast 1 *
                                            (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                          0))))
                                  (Mathlib.Tactic.Ring.Common.sub_pf
                                    (Mathlib.Tactic.Ring.Common.neg_add
                                      (Mathlib.Tactic.Ring.Common.neg_mul D.C1 (Nat.rawCast 1)
                                        (Mathlib.Tactic.Ring.Common.neg_mul (Real.log ↑(Ideal.absNorm q))
                                          (Nat.rawCast 1)
                                          (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                            (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                              (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                              (Eq.refl (Int.negOfNat 1))))))
                                      Mathlib.Tactic.Ring.Common.neg_zero)
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                      (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                      (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                        (D.C1 ^ Nat.rawCast 1 *
                                            (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast) +
                                          0)))))
                                (Mathlib.Tactic.Ring.Common.sub_congr
                                  (Mathlib.Tactic.Ring.Common.atom_pf |I2| rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a => |I2| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I2| ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.mul_congr
                                    (Mathlib.Tactic.Ring.Common.atom_pf D.C2 rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a => D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C2 ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a =>
                                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                                Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.add_mul
                                      (Mathlib.Tactic.Ring.Common.mul_add
                                        (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                          (Nat.rawCast 1)
                                          (Mathlib.Tactic.Ring.Common.mul_pf_left D.C2 (Nat.rawCast 1)
                                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                              (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                        (Mathlib.Tactic.Ring.Common.mul_zero (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                              (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                            0)))
                                      (Mathlib.Tactic.Ring.Common.zero_mul
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                            (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                          0))))
                                  (Mathlib.Tactic.Ring.Common.sub_pf
                                    (Mathlib.Tactic.Ring.Common.neg_add
                                      (Mathlib.Tactic.Ring.Common.neg_mul (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                                        (Mathlib.Tactic.Ring.Common.neg_mul D.C2 (Nat.rawCast 1)
                                          (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                            (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                              (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                              (Eq.refl (Int.negOfNat 1))))))
                                      Mathlib.Tactic.Ring.Common.neg_zero)
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                        (D.C2 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (D.C1 ^ Nat.rawCast 1 *
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C2 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast) +
                                        (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))
                              (Mathlib.Tactic.Ring.Common.sub_congr
                                (Mathlib.Tactic.Ring.Common.atom_pf |I3| rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => |I3| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I3| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.mul_congr
                                  (Mathlib.Tactic.Ring.Common.atom_pf D.C3 rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a => D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C3 ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a =>
                                            Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.add_mul
                                    (Mathlib.Tactic.Ring.Common.mul_add
                                      (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                        (Nat.rawCast 1)
                                        (Mathlib.Tactic.Ring.Common.mul_pf_left D.C3 (Nat.rawCast 1)
                                          (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                            (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                      (Mathlib.Tactic.Ring.Common.mul_zero (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                            (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                          0)))
                                    (Mathlib.Tactic.Ring.Common.zero_mul
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                        0))))
                                (Mathlib.Tactic.Ring.Common.sub_pf
                                  (Mathlib.Tactic.Ring.Common.neg_add
                                    (Mathlib.Tactic.Ring.Common.neg_mul (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                                      (Mathlib.Tactic.Ring.Common.neg_mul D.C3 (Nat.rawCast 1)
                                        (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                          (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                            (Mathlib.Meta.NormNum.IsNat.to_isInt
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                            (Eq.refl (Int.negOfNat 1))))))
                                    Mathlib.Tactic.Ring.Common.neg_zero)
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                      (D.C3 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                      (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (D.C1 ^ Nat.rawCast 1 *
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                      (D.C2 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                        (D.C3 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                        (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                          (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))))
                            (Mathlib.Tactic.Ring.Common.sub_congr
                              (Mathlib.Tactic.Ring.Common.atom_pf |I4| rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a => |I4| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I4| ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.mul_congr
                                (Mathlib.Tactic.Ring.Common.atom_pf D.C4 rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C4 ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a =>
                                          Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                            Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.add_mul
                                  (Mathlib.Tactic.Ring.Common.mul_add
                                    (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                      (Nat.rawCast 1)
                                      (Mathlib.Tactic.Ring.Common.mul_pf_left D.C4 (Nat.rawCast 1)
                                        (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                          (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                            (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                            (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                    (Mathlib.Tactic.Ring.Common.mul_zero (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                        0)))
                                  (Mathlib.Tactic.Ring.Common.zero_mul
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                        (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                      0))))
                              (Mathlib.Tactic.Ring.Common.sub_pf
                                (Mathlib.Tactic.Ring.Common.neg_add
                                  (Mathlib.Tactic.Ring.Common.neg_mul (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                                    (Mathlib.Tactic.Ring.Common.neg_mul D.C4 (Nat.rawCast 1)
                                      (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                        (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                          (Eq.refl (Int.negOfNat 1))))))
                                  Mathlib.Tactic.Ring.Common.neg_zero)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                  (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                    (D.C4 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                    (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                              (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                (D.C1 ^ Nat.rawCast 1 *
                                  (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                    (D.C2 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                      (D.C3 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                        (D.C4 ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_lt (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                          (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                            (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))))))
                          (Mathlib.Tactic.Ring.Common.sub_congr
                            (Mathlib.Tactic.Ring.Common.add_congr
                              (Mathlib.Tactic.Ring.Common.add_congr
                                (Mathlib.Tactic.Ring.Common.add_congr
                                  (Mathlib.Tactic.Ring.Common.mul_congr
                                    (Mathlib.Tactic.Ring.Common.atom_pf D.C1 rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a => D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C1 ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a =>
                                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                                Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.add_mul
                                      (Mathlib.Tactic.Ring.Common.mul_add
                                        (Mathlib.Tactic.Ring.Common.mul_pf_left D.C1 (Nat.rawCast 1)
                                          (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                            (Nat.rawCast 1)
                                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                              (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                        (Mathlib.Tactic.Ring.Common.mul_zero (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          (D.C1 ^ Nat.rawCast 1 *
                                              (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                            0)))
                                      (Mathlib.Tactic.Ring.Common.zero_mul
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        (D.C1 ^ Nat.rawCast 1 *
                                            (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                          0))))
                                  (Mathlib.Tactic.Ring.Common.mul_congr
                                    (Mathlib.Tactic.Ring.Common.atom_pf D.C2 rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a => D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C2 ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a =>
                                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                                Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.add_mul
                                      (Mathlib.Tactic.Ring.Common.mul_add
                                        (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                          (Nat.rawCast 1)
                                          (Mathlib.Tactic.Ring.Common.mul_pf_left D.C2 (Nat.rawCast 1)
                                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                              (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                        (Mathlib.Tactic.Ring.Common.mul_zero (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                              (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                            0)))
                                      (Mathlib.Tactic.Ring.Common.zero_mul
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                            (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                          0))))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (D.C1 ^ Nat.rawCast 1 *
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                        0))))
                                (Mathlib.Tactic.Ring.Common.mul_congr
                                  (Mathlib.Tactic.Ring.Common.atom_pf D.C3 rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a => D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C3 ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a =>
                                            Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.add_mul
                                    (Mathlib.Tactic.Ring.Common.mul_add
                                      (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                        (Nat.rawCast 1)
                                        (Mathlib.Tactic.Ring.Common.mul_pf_left D.C3 (Nat.rawCast 1)
                                          (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                            (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                      (Mathlib.Tactic.Ring.Common.mul_zero (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                            (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                          0)))
                                    (Mathlib.Tactic.Ring.Common.zero_mul
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                        0))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                      (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                        0)))))
                              (Mathlib.Tactic.Ring.Common.mul_congr
                                (Mathlib.Tactic.Ring.Common.atom_pf D.C4 rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C4 ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a =>
                                          Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                            Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.add_mul
                                  (Mathlib.Tactic.Ring.Common.mul_add
                                    (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q))
                                      (Nat.rawCast 1)
                                      (Mathlib.Tactic.Ring.Common.mul_pf_left D.C4 (Nat.rawCast 1)
                                        (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                          (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                            (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                            (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                                    (Mathlib.Tactic.Ring.Common.mul_zero (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                        0)))
                                  (Mathlib.Tactic.Ring.Common.zero_mul
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                        (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                      0))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                      (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                        0))))))
                            (Mathlib.Tactic.Ring.Common.add_congr
                              (Mathlib.Tactic.Ring.Common.add_congr
                                (Mathlib.Tactic.Ring.Common.add_congr
                                  (Mathlib.Tactic.Ring.Common.atom_pf |I1 - mainTermStd K q| rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a =>
                                            |I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                              |I1 - mainTermStd K q| ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl
                                        (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.atom_pf |I2| rfl
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a => |I2| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I2| ^ Nat.rawCast 1 * _a)
                                          (Eq.symm rfl)))
                                      (Eq.refl (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                      (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                                (Mathlib.Tactic.Ring.Common.atom_pf |I3| rfl
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a => |I3| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I3| ^ Nat.rawCast 1 * _a)
                                        (Eq.symm rfl)))
                                    (Eq.refl (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                      (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                              (Mathlib.Tactic.Ring.Common.atom_pf |I4| rfl
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a => |I4| ^ Nat.rawCast 1 * Nat.rawCast 1 = |I4| ^ Nat.rawCast 1 * _a)
                                      (Eq.symm rfl)))
                                  (Eq.refl (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt (|I2| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt (|I3| ^ Nat.rawCast 1 * Nat.rawCast 1)
                                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                      (|I4| ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))
                            (Mathlib.Tactic.Ring.Common.sub_pf
                              (Mathlib.Tactic.Ring.Common.neg_add
                                (Mathlib.Tactic.Ring.Common.neg_mul |I1 - mainTermStd K q|
                                  (Nat.rawCast 1)
                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                    (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                      (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                      (Eq.refl (Int.negOfNat 1)))))
                                (Mathlib.Tactic.Ring.Common.neg_add
                                  (Mathlib.Tactic.Ring.Common.neg_mul |I2| (Nat.rawCast 1)
                                    (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                      (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                        (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                        (Eq.refl (Int.negOfNat 1)))))
                                  (Mathlib.Tactic.Ring.Common.neg_add
                                    (Mathlib.Tactic.Ring.Common.neg_mul |I3| (Nat.rawCast 1)
                                      (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                        (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                          (Eq.refl (Int.negOfNat 1)))))
                                    (Mathlib.Tactic.Ring.Common.neg_add
                                      (Mathlib.Tactic.Ring.Common.neg_mul |I4| (Nat.rawCast 1)
                                        (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                          (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                            (Mathlib.Meta.NormNum.IsNat.to_isInt
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                            (Eq.refl (Int.negOfNat 1)))))
                                      Mathlib.Tactic.Ring.Common.neg_zero))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                (|I1 - mainTermStd K q| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast)
                                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                  (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                      (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                        (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 *
                                          (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))
                                        (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                          (|I2| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast +
                                            (|I3| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast +
                                              (|I4| ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0)))))))))))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                            (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero |I1 - mainTermStd K q|
                              (Nat.rawCast 1)
                              (Mathlib.Meta.NormNum.IsInt.to_isNat
                                (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0)))))
                            (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                              (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C1 (Nat.rawCast 1)
                                (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero (Real.log ↑(Ideal.absNorm q))
                                  (Nat.rawCast 1)
                                  (Mathlib.Meta.NormNum.IsInt.to_isNat
                                    (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                      (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                      (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                      (Eq.refl (Int.ofNat 0))))))
                              (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero (Real.log ↑(Ideal.absNorm q))
                                  (Nat.rawCast 1)
                                  (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C2 (Nat.rawCast 1)
                                    (Mathlib.Meta.NormNum.IsInt.to_isNat
                                      (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                        (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                        (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                        (Eq.refl (Int.ofNat 0))))))
                                (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                  (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero (Real.log ↑(Ideal.absNorm q))
                                    (Nat.rawCast 1)
                                    (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C3 (Nat.rawCast 1)
                                      (Mathlib.Meta.NormNum.IsInt.to_isNat
                                        (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                          (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                          (Eq.refl (Int.ofNat 0))))))
                                  (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                    (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero (Real.log ↑(Ideal.absNorm q))
                                      (Nat.rawCast 1)
                                      (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero D.C4 (Nat.rawCast 1)
                                        (Mathlib.Meta.NormNum.IsInt.to_isNat
                                          (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                            (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                            (Mathlib.Meta.NormNum.IsNat.to_isInt
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                            (Eq.refl (Int.ofNat 0))))))
                                    (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                      (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero |I2| (Nat.rawCast 1)
                                        (Mathlib.Meta.NormNum.IsInt.to_isNat
                                          (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                            (Mathlib.Meta.NormNum.IsNat.to_isInt
                                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                            (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                            (Eq.refl (Int.ofNat 0)))))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                        (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero |I3| (Nat.rawCast 1)
                                          (Mathlib.Meta.NormNum.IsInt.to_isNat
                                            (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                              (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                              (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                              (Eq.refl (Int.ofNat 0)))))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                          (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero |I4| (Nat.rawCast 1)
                                            (Mathlib.Meta.NormNum.IsInt.to_isNat
                                              (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                                (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                                (Eq.refl (Int.ofNat 0)))))
                                          (Mathlib.Tactic.Ring.Common.add_pf_zero_add 0))))))))))
                        (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))))
                    (Mathlib.Tactic.Linarith.add_lt_of_le_of_neg
                      (Mathlib.Tactic.Linarith.add_nonpos
                        (Mathlib.Tactic.Linarith.add_nonpos
                          (Mathlib.Tactic.Linarith.add_nonpos (Mathlib.Tactic.Linarith.sub_nonpos_of_le h1)
                            (Mathlib.Tactic.Linarith.sub_nonpos_of_le h2))
                          (Mathlib.Tactic.Linarith.sub_nonpos_of_le h3))
                        (Mathlib.Tactic.Linarith.sub_nonpos_of_le h4))
                      (Mathlib.Tactic.Linarith.sub_neg_of_lt a)))))
            (Mathlib.Tactic.Ring.of_eq
              (Mathlib.Tactic.Ring.Common.add_congr
                (Mathlib.Tactic.Ring.Common.add_congr
                  (Mathlib.Tactic.Ring.Common.add_congr
                    (Mathlib.Tactic.Ring.Common.mul_congr
                      (Mathlib.Tactic.Ring.Common.atom_pf D.C1 rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C1 ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                        (Eq.mpr
                          (id
                            (congrArg
                              (fun _a =>
                                Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                  Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.add_mul
                        (Mathlib.Tactic.Ring.Common.mul_add
                          (Mathlib.Tactic.Ring.Common.mul_pf_left D.C1 (Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                  (Eq.refl 1)))))
                          (Mathlib.Tactic.Ring.Common.mul_zero (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                            (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                        (Mathlib.Tactic.Ring.Common.zero_mul
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                          (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1) + 0))))
                    (Mathlib.Tactic.Ring.Common.mul_congr
                      (Mathlib.Tactic.Ring.Common.atom_pf D.C2 rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C2 ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                        (Eq.mpr
                          (id
                            (congrArg
                              (fun _a =>
                                Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                  Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.add_mul
                        (Mathlib.Tactic.Ring.Common.mul_add
                          (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.Common.mul_pf_left D.C2 (Nat.rawCast 1)
                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                  (Eq.refl 1)))))
                          (Mathlib.Tactic.Ring.Common.mul_zero (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                            (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                        (Mathlib.Tactic.Ring.Common.zero_mul
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0))))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                      (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                      (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0))))
                  (Mathlib.Tactic.Ring.Common.mul_congr
                    (Mathlib.Tactic.Ring.Common.atom_pf D.C3 rfl
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C3 ^ Nat.rawCast 1 * _a)
                            (Eq.symm rfl)))
                        (Eq.refl (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                    (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                      (Eq.mpr
                        (id
                          (congrArg
                            (fun _a =>
                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                                Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                            (Eq.symm rfl)))
                        (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                    (Mathlib.Tactic.Ring.Common.add_mul
                      (Mathlib.Tactic.Ring.Common.mul_add
                        (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.mul_pf_left D.C3 (Nat.rawCast 1)
                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                              (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                (Eq.refl 1)))))
                        (Mathlib.Tactic.Ring.Common.mul_zero (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                      (Mathlib.Tactic.Ring.Common.zero_mul
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0))))
                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                    (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                      (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))))
                (Mathlib.Tactic.Ring.Common.mul_congr
                  (Mathlib.Tactic.Ring.Common.atom_pf D.C4 rfl
                    (Eq.mpr
                      (id
                        (congrArg (fun _a => D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C4 ^ Nat.rawCast 1 * _a)
                          (Eq.symm rfl)))
                      (Eq.refl (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                  (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                    (Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                              Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                          (Eq.symm rfl)))
                      (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                  (Mathlib.Tactic.Ring.Common.add_mul
                    (Mathlib.Tactic.Ring.Common.mul_add
                      (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.mul_pf_left D.C4 (Nat.rawCast 1)
                          (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                            (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                      (Mathlib.Tactic.Ring.Common.mul_zero (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                    (Mathlib.Tactic.Ring.Common.zero_mul
                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0))))
                (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                  (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                    (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                      (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0))))))
              (Mathlib.Tactic.Ring.Common.mul_congr
                (Mathlib.Tactic.Ring.Common.add_congr
                  (Mathlib.Tactic.Ring.Common.add_congr
                    (Mathlib.Tactic.Ring.Common.add_congr
                      (Mathlib.Tactic.Ring.Common.atom_pf D.C1 rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C1 ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.atom_pf D.C2 rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C2 ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_zero_add (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                    (Mathlib.Tactic.Ring.Common.atom_pf D.C3 rfl
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C3 ^ Nat.rawCast 1 * _a)
                            (Eq.symm rfl)))
                        (Eq.refl (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_zero_add (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                  (Mathlib.Tactic.Ring.Common.atom_pf D.C4 rfl
                    (Eq.mpr
                      (id
                        (congrArg (fun _a => D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 = D.C4 ^ Nat.rawCast 1 * _a)
                          (Eq.symm rfl)))
                      (Eq.refl (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))))
                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1)
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1)
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.add_pf_zero_add (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))))
                (Mathlib.Tactic.Ring.Common.atom_pf (Real.log ↑(Ideal.absNorm q)) rfl
                  (Eq.mpr
                    (id
                      (congrArg
                        (fun _a =>
                          Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 =
                            Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * _a)
                        (Eq.symm rfl)))
                    (Eq.refl (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))))
                (Mathlib.Tactic.Ring.Common.add_mul
                  (Mathlib.Tactic.Ring.Common.mul_add
                    (Mathlib.Tactic.Ring.Common.mul_pf_left D.C1 (Nat.rawCast 1)
                      (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                        (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                          (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                            (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                    (Mathlib.Tactic.Ring.Common.mul_zero (D.C1 ^ Nat.rawCast 1 * Nat.rawCast 1))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                      (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                  (Mathlib.Tactic.Ring.Common.add_mul
                    (Mathlib.Tactic.Ring.Common.mul_add
                      (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.Common.mul_pf_left D.C2 (Nat.rawCast 1)
                          (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                            (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                              (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Eq.refl 1)))))
                      (Mathlib.Tactic.Ring.Common.mul_zero (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                    (Mathlib.Tactic.Ring.Common.add_mul
                      (Mathlib.Tactic.Ring.Common.mul_add
                        (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.Common.mul_pf_left D.C3 (Nat.rawCast 1)
                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                              (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                (Eq.refl 1)))))
                        (Mathlib.Tactic.Ring.Common.mul_zero (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                      (Mathlib.Tactic.Ring.Common.add_mul
                        (Mathlib.Tactic.Ring.Common.mul_add
                          (Mathlib.Tactic.Ring.Common.mul_pf_right (Real.log ↑(Ideal.absNorm q)) (Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.Common.mul_pf_left D.C4 (Nat.rawCast 1)
                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1) (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1)
                                  (Eq.refl 1)))))
                          (Mathlib.Tactic.Ring.Common.mul_zero (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                            (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                        (Mathlib.Tactic.Ring.Common.zero_mul
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))
                      (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1))
                        (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0))))
                    (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1))
                      (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) + 0)))))
                  (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                    (D.C1 ^ Nat.rawCast 1 * (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * Nat.rawCast 1))
                    (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                      (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C2 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                        (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C3 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                          (Real.log ↑(Ideal.absNorm q) ^ Nat.rawCast 1 * (D.C4 ^ Nat.rawCast 1 * Nat.rawCast 1) +
                            0))))))))⟩⟩

/-- 由第 5 节的数据包推出四项估计的阈值版本。 -/
theorem theorem11StdEstimatesThreshold_of_section5Data : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K] (_D : StdSection5Data K),
  Theorem11StdEstimatesThreshold K :=
fun K [Field K] [NumberField K] D =>
  threshold_of_uniform_error K (theorem11StdConclusion_of_section5Data K D)

/-- 由第 5 节的数据包直接得到定理 1.1。 -/
theorem theorem_1_1_std_of_section5Data : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K] (_D : StdSection5Data K), Theorem11StdStatement K :=
fun K [Field K] [NumberField K] D _x _x_1 => theorem11StdConclusion_of_section5Data K D

noncomputable def StdSection5Data.ofPchi : (K : Type u_1) →
  [_inst : Field K] →
    [_inst_1 : NumberField K] →
      (X Y : ℕ) →
        (C1 C2 C3 C4 Q0 : ℝ) →
          0 < C1 →
            0 ≤ C2 →
              0 ≤ C3 →
                0 ≤ C4 →
                  2 ≤ Q0 →
                    (∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
                        Q0 ≤ ↑(Ideal.absNorm q) →
                          |(∑ χ ∈ nonPrincipalCharsStd K q _hq,
                                    Pchi K (pinnedWStd K q χ) Y *
                                      (starRingEnd ℂ)
                                        (Pchi K (pinnedWStd K q χ) X)).re -
                                mainTermStd K q| ≤
                            C1 * Real.log ↑(Ideal.absNorm q)) →
                      (∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
                          Q0 ≤ ↑(Ideal.absNorm q) →
                            |(∑ χ ∈ nonPrincipalCharsStd K q _hq,
                                    Pchi K (pinnedWStd K q χ) Y *
                                      (starRingEnd ℂ)
                                        (Rchi K (pinnedWStd K q χ) X)).re| ≤
                              C2 * Real.log ↑(Ideal.absNorm q)) →
                        (∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
                            Q0 ≤ ↑(Ideal.absNorm q) →
                              |(∑ χ ∈ nonPrincipalCharsStd K q _hq,
                                      Rchi K (pinnedWStd K q χ) Y *
                                        (starRingEnd ℂ)
                                          (Pchi K (pinnedWStd K q χ) X)).re| ≤
                                C3 * Real.log ↑(Ideal.absNorm q)) →
                          (∀ (q : Ideal (NumberField.RingOfIntegers K)) (_hq : q ≠ ⊥),
                              Q0 ≤ ↑(Ideal.absNorm q) →
                                |(∑ χ ∈ nonPrincipalCharsStd K q _hq,
                                        Rchi K (pinnedWStd K q χ) Y *
                                          (starRingEnd ℂ)
                                            (Rchi K (pinnedWStd K q χ) X)).re| ≤
                                  C4 * Real.log ↑(Ideal.absNorm q)) →
                            StdSection5Data K :=
fun K [Field K] [NumberField K] X Y C1 C2 C3 C4 Q0 hC1 hC2 hC3 hC4 hQ0 hI1 hI2 hI3 hI4 =>
  { X := X, Y := Y, PX := fun q χ => Pchi K (pinnedWStd K q χ) X,
    PY := fun q χ => Pchi K (pinnedWStd K q χ) Y,
    RX := fun q χ => Rchi K (pinnedWStd K q χ) X,
    RY := fun q χ => Rchi K (pinnedWStd K q χ) Y, C1 := C1, C2 := C2, C3 := C3,
    C4 := C4, Q0 := Q0, hC1 := hC1, hC2 := hC2, hC3 := hC3, hC4 := hC4, hQ0 := hQ0,
    hY := fun q hq χ hχ => LK_eq_Pchi_add_Rchi K (pinnedWStd K q χ) Y,
    hXc := fun q hq χ hχ => by
      rw [LK_eq_Pchi_add_Rchi K (pinnedWStd K q χ) X, map_add],
    hI1 := hI1, hI2 := hI2, hI3 := hI3, hI4 := hI4 }

/-- 最终缺口：第 5 节的数据包存在（在虚二次域情形）。 -/
noncomputable def StdFinalGap : (K : Type u_2) → [_inst : Field K] → [NumberField K] → Prop :=
fun K [Field K] [NumberField K] =>
  NumberField.IsTotallyComplex K → Module.finrank ℚ K = 2 → Nonempty (StdSection5Data K)

/-- 由最终缺口 `StdFinalGap` 推出定理 1.1。 -/
theorem theorem_1_1_of_finalGap : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  StdFinalGap K → Theorem11StdStatement K :=
fun K [Field K] [NumberField K] G hTC hfin =>
  let D := Classical.choice (G hTC hfin);
  theorem11StdConclusion_of_section5Data K D

/-- 由最终缺口推出 `Theorem11StdConclusion`。 -/
theorem theorem11StdConclusion_of_finalGap : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K],
  StdFinalGap K →
    NumberField.IsTotallyComplex K → Module.finrank ℚ K = 2 → Theorem11StdConclusion K :=
fun K [Field K] [NumberField K] G hTC hfin =>
  let D := Classical.choice (G hTC hfin);
  theorem11StdConclusion_of_section5Data K D

/-- 模块 E 的缺口：每个非主特征上 `P_χ(T)` 都收敛到 `L_K(1, χ)`。 -/
noncomputable def ModuleEGap : (K : Type u_2) → [_inst : Field K] → [NumberField K] → Prop :=
fun K [Field K] [NumberField K] =>
  ∀ (q : Ideal (NumberField.RingOfIntegers K)),
    q ≠ ⊥ →
      ∀ (χ : RayCharStd K q),
        χ ≠ 1 →
          Filter.Tendsto (fun T => Pchi K (pinnedWStd K q χ) T) Filter.atTop
            (nhds (LK K (pinnedWStd K q χ)))

/-- `ModuleEGap` 等价于「每个 `P_χ(T)` 都有极限」。 -/
theorem moduleEGap_iff_exists : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  ModuleEGap K ↔
    ∀ (q : Ideal (NumberField.RingOfIntegers K)),
      q ≠ ⊥ →
        ∀ (χ : RayCharStd K q),
          χ ≠ 1 →
            ∃ L,
              Filter.Tendsto (fun T => Pchi K (pinnedWStd K q χ) T) Filter.atTop
                (nhds L) :=
fun K [Field K] [NumberField K] =>
  {
    mp := fun h q hq χ hχ =>
      Exists.intro (LK K (pinnedWStd K q χ)) (h q hq χ hχ),
    mpr := fun h q hq χ hχ =>
      Exists.casesOn (h q hq χ hχ) fun L hL =>
        have hLK := LK_spec K (pinnedWStd K q χ) (Exists.intro L hL);
        Eq.symm (tendsto_nhds_unique hLK hL) ▸ hL }

/-- 模块 E 的缺口成立时，误差项 `R_χ(T)` 也收敛（到 0）。 -/
theorem tendsto_Rchi_of_moduleEGap : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K],
  ModuleEGap K →
    ∀ (q : Ideal (NumberField.RingOfIntegers K)),
      q ≠ ⊥ →
        ∀ (χ : RayCharStd K q),
          χ ≠ 1 →
            Filter.Tendsto (fun T => Rchi K (pinnedWStd K q χ) T) Filter.atTop
              (nhds 0) :=
fun K [Field K] [NumberField K] h q hq χ hχ =>
  have hconv := h q hq χ hχ;
  have hsub := Filter.Tendsto.sub tendsto_const_nhds hconv;
  id
    (Eq.mp
      (congrArg
        (Filter.Tendsto
          (fun T =>
            LK K (pinnedWStd K q χ) -
              Pchi K (pinnedWStd K q χ) T)
          Filter.atTop)
        (congrArg nhds (sub_self (LK K (pinnedWStd K q χ)))))
      hsub)

/-- 模块 G 的缺口：互素欧拉乘积的尾项一致有界。 -/
noncomputable def ModuleGGap : (K : Type u_2) → [_inst : Field K] → [NumberField K] → Prop :=
fun K [Field K] [NumberField K] =>
  ∀ (q : Ideal (NumberField.RingOfIntegers K)),
    q ≠ ⊥ →
      Filter.Tendsto (fun T => HqCoprimeSq K q T) Filter.atTop
        (nhds (zetaTwo K * eulerFactor K q))

/-- 由模块 G 的缺口得到 `ModuleGOn`。 -/
theorem moduleGOn_of_moduleGGap : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  ModuleGGap K → ModuleGOn K :=
fun K [Field K] [NumberField K] h => { eulerProduct := h }

/-- 模块 G 的缺口无条件成立。 -/
theorem moduleGGap_uncond : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  ModuleGGap K :=
fun K [Field K] [NumberField K] => (moduleGOn K).eulerProduct

/-- `ModuleGOn` 无条件成立。 -/
theorem moduleGOn_uncond : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  ModuleGOn K :=
fun K [Field K] [NumberField K] => moduleGOn K

/-- 由模块 G 的缺口得到尾项的一致界。 -/
theorem exists_tail_bound_of_moduleGGap : ∀ (K : Type u_1) [_inst : Field K]
  [_inst_1 : NumberField K],
  ModuleGGap K →
    ∃ C,
      0 < C ∧
        ∀ (q : Ideal (NumberField.RingOfIntegers K)),
          q ≠ ⊥ →
            ∀ (X : ℝ),
              1 ≤ X →
                |HqCoprimeSqR K q X -
                      zetaTwo K * eulerFactor K q| ≤
                  C / X :=
fun K [Field K] [NumberField K] h =>
  ModuleGOn.tail_bound K (moduleGOn_of_moduleGGap K h)

/-- 尾项一致界的无条件版本。 -/
theorem exists_tail_bound_uncond : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  ∃ C,
    0 < C ∧
      ∀ (q : Ideal (NumberField.RingOfIntegers K)),
        q ≠ ⊥ →
          ∀ (X : ℝ),
            1 ≤ X →
              |HqCoprimeSqR K q X -
                    zetaTwo K * eulerFactor K q| ≤
                C / X :=
fun K [Field K] [NumberField K] => tail_bound_uncond K

/-- 在模块 E 的缺口下，`L_K(1, χ)` 等于逐射线类的加权和。

思路：`P_χ(T)` 是逐类 `u_C(T)` 的加权和（`Pchi_eq_sum_uStd`）；
把 `c·log T` 的贡献用特征正交性「消掉」（`sum_char_eq_zero_of_ne_one`），
于是 `P_χ(T)` 与「逐类 `u_C(T) − c·log T`」的加权和相等。
取 `T → ∞`：左边按 `ModuleEGap` 收敛到 `L_K(1, χ)`，右边按 `hconv` 收敛到 `Σ C, κ(C)·χ(C)`。
极限唯一，两边相等。 -/
theorem LK_eq_sum_classKappa : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  ModuleEGap K →
    ∀ (q : Ideal (NumberField.RingOfIntegers K)) (hq : q ≠ ⊥) (c : ℝ)
      (κ : rayClassGroupStd K q → ℝ),
      (∀ (C : rayClassGroupStd K q),
          Filter.Tendsto (fun T => uStd K q T C - c * Real.log ↑T) Filter.atTop (nhds (κ C))) →
        ∀ (χ : RayCharStd K q),
          χ ≠ 1 →
            LK K (pinnedWStd K q χ) =
              (∑ C ∈ classesStd K q hq, (↑(κ C) * ↑(χ C) : ℂ)) := by
  intro K _ _ hE q hq c κ hconv χ hχ
  classical
  haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI hfin : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  haveI hchar : Fintype (RayCharStd K q) := Fintype.ofFinite _
  haveI : Fintype (rayClassGroupStd K q →* ℂˣ) := Fintype.ofFinite _
  have hsum0 : ∑ C ∈ classesStd K q hq, ((χ C : ℂˣ) : ℂ) = 0 := by
    have hcs : classesStd K q hq = Finset.univ := by
      ext C
      simp [mem_classesStd]
    rw [hcs]
    exact sum_char_eq_zero_of_ne_one χ hχ
  have hPchi_eq : ∀ T, Pchi K (pinnedWStd K q χ) T
      = ∑ C ∈ classesStd K q hq, (↑(χ C) * ↑(uStd K q T C - c * Real.log ↑T) : ℂ) := by
    intro T
    rw [Pchi_eq_sum_uStd]
    have hstep : ∀ C, (↑(χ C) * ↑(uStd K q T C) : ℂ)
        = (↑(χ C) * ↑(uStd K q T C - c * Real.log ↑T) : ℂ) + (↑(χ C) * ↑(c * Real.log ↑T) : ℂ) := by
      intro C
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun C _ => hstep C), Finset.sum_add_distrib,
      show (∑ C ∈ classesStd K q hq, (↑(χ C) * ↑(c * Real.log ↑T) : ℂ))
          = (∑ C ∈ classesStd K q hq, ((χ C : ℂˣ) : ℂ)) * ↑(c * Real.log ↑T) from
        (Finset.sum_mul _ _ _).symm,
      hsum0, zero_mul, add_zero]
  have hlimχ : Filter.Tendsto
      (fun T => ∑ C ∈ classesStd K q hq, (↑(χ C) * ↑(uStd K q T C - c * Real.log ↑T) : ℂ))
      Filter.atTop (nhds (∑ C ∈ classesStd K q hq, (↑(χ C) * ↑(κ C) : ℂ))) := by
    have h := tendsto_finsetSum (s := classesStd K q hq)
      (f := fun (C : rayClassGroupStd K q) (T : ℕ) =>
        (↑(χ C) * ↑(uStd K q T C - c * Real.log ↑T) : ℂ))
      (x := Filter.atTop)
      (a := fun C => (↑(χ C) * ↑(κ C) : ℂ))
      (fun C _ => ?_)
    · simpa using h
    · have hcast : Filter.Tendsto (fun T => (↑(uStd K q T C - c * Real.log ↑T) : ℂ))
          Filter.atTop (nhds (↑(κ C))) :=
        Filter.Tendsto.comp (Continuous.tendsto Complex.continuous_ofReal (κ C)) (hconv C)
      exact Filter.Tendsto.mul tendsto_const_nhds hcast
  have hPchi_tendstoχ : Filter.Tendsto (fun T => Pchi K (pinnedWStd K q χ) T) Filter.atTop
      (nhds (∑ C ∈ classesStd K q hq, (↑(χ C) * ↑(κ C) : ℂ))) :=
    Filter.Tendsto.congr' (Filter.Eventually.of_forall fun T => (hPchi_eq T).symm) hlimχ
  have hLK := tendsto_nhds_unique (hE q hq χ hχ) hPchi_tendstoχ
  rw [hLK]
  exact Finset.sum_congr rfl (fun C _ => mul_comm _ _)

/-- 在模块 E 的缺口下，`S_K` 的谱范数形式等于「逐类加权和的平方和」，
并用特征正交性化简为 `h_𝔮 · Σ κ² − (Σ κ)²`。

思路：`S_K = Σ_{χ≠1} ‖L_K(1,χ)‖²`（`SKStd_eq_sum`），
再用 `LK_eq_sum_classKappa` 把每个 `L_K(1,χ)` 换成逐类加权和，
最后套用泛型对角化引理 `SK_diagonalization_abstract`。 -/
theorem SKStd_eq_classKappa : ∀ (K : Type u_1) [_inst : Field K] [_inst_1 : NumberField K],
  ModuleEGap K →
    ∀ (q : Ideal (NumberField.RingOfIntegers K)) (hq : q ≠ ⊥) (c : ℝ)
      (κ : rayClassGroupStd K q → ℝ),
      (∀ (C : rayClassGroupStd K q),
          Filter.Tendsto (fun T => uStd K q T C - c * Real.log ↑T) Filter.atTop (nhds (κ C))) →
        SKStd K q =
          ↑(rayClassNumberStd K q) * ∑ C ∈ classesStd K q hq, κ C ^ 2 -
            (∑ C ∈ classesStd K q hq, κ C) ^ 2 := by
  intro K _ _ hE q hq c κ hconv
  classical
  haveI hfin0 : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI hfin : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  haveI hchar : Fintype (RayCharStd K q) := Fintype.ofFinite _
  haveI : Fintype (rayClassGroupStd K q →* ℂˣ) := Fintype.ofFinite _
  have hcs : classesStd K q hq = Finset.univ := by
    ext C
    simp only [Finset.mem_univ, iff_true]
    exact mem_classesStd K q hq C
  have hs : nonPrincipalCharsStd K q hq = Finset.univ.erase (1 : RayCharStd K q) := by
    ext χ
    rw [mem_nonPrincipalCharsStd, Finset.mem_erase]
    simp
  have hdiag := @SK_diagonalization_abstract
      (rayClassGroupStd K q) inferInstance hfin (Classical.decEq _)
      this (Classical.decEq _)
      (nonPrincipalCharsStd K q hq) hs (classesStd K q hq) hcs
      (fun χ => ∑ C ∈ classesStd K q hq, (↑(κ C) * ↑(χ C) : ℂ)) (fun C => (↑(κ C) : ℂ))
      (fun χ => rfl)
  have hLHS : SKStd K q
      = ∑ χ ∈ nonPrincipalCharsStd K q hq,
          ‖(∑ C ∈ classesStd K q hq, (↑(κ C) * ↑(χ C) : ℂ))‖ ^ 2 := by
    rw [SKStd_eq_sum K q hq]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [show LK K (pinnedWStd K q χ)
        = (∑ C ∈ classesStd K q hq, (↑(κ C) * ↑(χ C) : ℂ)) from
      LK_eq_sum_classKappa K hE q hq c κ hconv χ ((mem_nonPrincipalCharsStd K q hq).mp hχ)]
  have hnorm : ∀ C, ‖(↑(κ C) : ℂ)‖ ^ 2 = κ C ^ 2 := by
    intro C
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_norm : ‖(∑ C ∈ classesStd K q hq, ↑(κ C) : ℂ)‖ ^ 2
      = (∑ C ∈ classesStd K q hq, κ C) ^ 2 := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcard : Nat.card (rayClassGroupStd K q) = rayClassNumberStd K q := rfl
  calc SKStd K q
      = ∑ χ ∈ nonPrincipalCharsStd K q hq,
          ‖(∑ C ∈ classesStd K q hq, (↑(κ C) * ↑(χ C) : ℂ))‖ ^ 2 := hLHS
    _ = ↑(Nat.card (rayClassGroupStd K q)) * ∑ C ∈ classesStd K q hq, ‖(↑(κ C) : ℂ)‖ ^ 2 -
          ‖(∑ C ∈ classesStd K q hq, ↑(κ C) : ℂ)‖ ^ 2 := hdiag
    _ = ↑(rayClassNumberStd K q) * ∑ C ∈ classesStd K q hq, κ C ^ 2 -
          (∑ C ∈ classesStd K q hq, κ C) ^ 2 := by
        rw [hcard, Finset.sum_congr rfl (fun C _ => hnorm C), hsum_norm]

end RayClassHeckeMoment
