import RayClassHeckeMoment.FinalGap
import RayClassHeckeMoment.Rebuild
import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.DivisorBasic

/-!
# `PrimeMoment`：素理想模二次矩推论（论文第 460–481 行）

对范数足够大的素理想 `𝔭`，由定理 1.1 得

```
S_K(𝔭) = (h_K / w_K) · ζ_K(2) · N𝔭 − λ_K² (log N𝔭)² + O_K(log N𝔭)。
```

本文件把该推论从定理 1.1 化简出来。关键输入：

* `eulerPhi_prime`：`φ_K(𝔭) = N𝔭 − 1`；
* `eulerFactor_prime`、`sigmaQ_prime`：素理想处的主项展开；
* `wq_eq_one_of_prime`：`N𝔭 > 4` 时 `w_𝔭 = 1`（论文中用单位根范数
  `|u − 1|² ≤ 4` 的论证）；
* `rayClassNumberStd_mul_torsionOrder`：`h_𝔭 · w_K = h_K φ_K(𝔭) w_𝔭`。
-/

open NumberField Filter Topology
open scoped BigOperators

noncomputable section

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 素理想的素因子集合就是它本身。 -/
theorem primeDivs_prime {p : Ideal (𝓞 K)} (hP : p.IsPrime) (hp0 : p ≠ ⊥) :
    primeDivs K p = {p} := by
  have hprime : Prime p := (Ideal.prime_iff_isPrime hp0).mpr hP
  have hfac : UniqueFactorizationMonoid.factors p = {p} := by
    have h := idealFactors_prime_pow K hprime 1
    simpa using h
  unfold primeDivs
  rw [hfac]
  simp

/-- 素理想处的 Euler 因子。 -/
theorem eulerFactor_prime {p : Ideal (𝓞 K)} (hP : p.IsPrime) (hp0 : p ≠ ⊥) :
    eulerFactor K p = 1 - 1 / (Ideal.absNorm p : ℝ) ^ 2 := by
  unfold eulerFactor
  rw [primeDivs_prime K hP hp0]
  simp

/-- 素理想处的 `Σ_𝔭`。 -/
theorem sigmaQ_prime {p : Ideal (𝓞 K)} (hP : p.IsPrime) (hp0 : p ≠ ⊥) :
    sigmaQ K p = Real.log (Ideal.absNorm p : ℝ) / ((Ideal.absNorm p : ℝ) - 1) := by
  unfold sigmaQ
  rw [primeDivs_prime K hP hp0]
  simp

/-- 虚二次域中 `w_K = |𝒪_K^×|` 等于 `Units.torsionOrder K`。 -/
theorem wK_eq_torsionOrder [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    wK K = NumberField.Units.torsionOrder K := by
  haveI hU : Finite (𝓞 K)ˣ := finite_units_imaginaryQuadratic (K := K) hfin
  have h1 : Nat.card ↥(unitsInK K) = Nat.card (𝓞 K)ˣ := by
    rw [unitsInK_eq_range, MonoidHom.range_eq_map]
    calc Nat.card ↥(Subgroup.map (unitsInKHom (K := K)) ⊤)
        = Nat.card ↥(⊤ : Subgroup (𝓞 K)ˣ) :=
          (Nat.card_congr (Subgroup.equivMapOfInjective ⊤ (unitsInKHom (K := K))
            unitsInKHom_injective)).symm
      _ = Nat.card (𝓞 K)ˣ := Nat.card_congr (Subgroup.topEquiv (G := (𝓞 K)ˣ))
  rw [wK, ← h1, natCard_unitsInK_eq_torsionOrder K hfin]

/-- 射线类数与单位群阶的乘积公式：`h_𝔮 · w_K = h_K · φ_K(𝔮) · w_𝔮`。 -/
theorem rayClassNumberStd_mul_torsionOrder [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    rayClassNumberStd K q * NumberField.Units.torsionOrder K
      = classNumber K * eulerPhi K q * wq K q := by
  classical
  have hcard := natCard_ks_quot_mul_card_inf K q
  rw [card_KS_quot_UqSub_eq_eulerPhi K q hq, natCard_UqSub_inf_ESub, natCard_ESub,
    natCard_unitsInK_eq_torsionOrder K hfin] at hcard
  have key : Nat.card (rayClassGroupStd K q) * NumberField.Units.torsionOrder K
      = classNumber K * eulerPhi K q * wq K q := by
    rw [natCard_rayClassGroupStd_eq_classNumber_mul_ker K q (toClassGroupStd_surjective K q hq),
      natCard_ker_eq, mul_assoc, hcard.symm, ← mul_assoc]
  simpa [rayClassNumberStd] using key

/-- `N𝔭 > 4` 时，`u ≡ 1 (mod 𝔭)` 的整体单位只能是 `1`（论文第 468 行的论证）。 -/
private theorem units_isOneMod_eq_one_of_prime [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) {p : Ideal (𝓞 K)} (hP : p.IsPrime) (hp0 : p ≠ ⊥)
    (hN : (4 : ℝ) < (Ideal.absNorm p : ℝ)) (u : (𝓞 K)ˣ)
    (hu : IsOneMod K p (algebraMap (𝓞 K) K (u : 𝓞 K))) : u = 1 := by
  classical
  -- 构造素位，赋值条件给出 `u - 1 ∈ 𝔭`
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    IsDedekindDomain.HeightOneSpectrum.mk p hP (by simpa [Ideal.zero_eq_bot] using hp0)
  have hPideal : P.asIdeal = p := rfl
  let z : 𝓞 K := (u : 𝓞 K) - 1
  have hprime : Prime p := (Ideal.prime_iff_isPrime hp0).mpr hP
  have hfac : UniqueFactorizationMonoid.factors p = {p} := by
    have h := idealFactors_prime_pow K hprime 1
    simpa using h
  have hmult : multIn K p P.asIdeal = 1 := by
    rw [hPideal]
    unfold multIn
    rw [hfac]
    simp
  have hval := (hu P (by rw [hPideal])).2
  have hval1 : P.valuation K (algebraMap (𝓞 K) K (u : 𝓞 K) - 1)
      ≤ WithZero.exp (-(1 : ℤ)) := by
    simpa [hmult] using hval
  have hzmemP : z ∈ P.asIdeal := by
    rw [← pow_one P.asIdeal]
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P z 1]
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K) P z]
    simpa [z, map_sub] using hval1
  have hzmem : z ∈ p := by simpa [hPideal] using hzmemP
  by_contra hune
  have hz0 : z ≠ 0 := by
    intro hz
    apply hune
    apply Units.ext
    exact sub_eq_zero.mp hz
  -- `𝔭 ∣ (z)`，故 `N𝔭 ≤ |N(z)|`
  have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := by
    intro h
    apply hz0
    exact IsFractionRing.injective (𝓞 K) K (by simpa [z] using h)
  have hNZK : (Algebra.norm ℚ) ((z : 𝓞 K) : K) ≠ 0 := by
    intro h0
    exact hzK0 (Algebra.norm_eq_zero_iff.mp h0)
  have hNZ : Algebra.norm ℤ z ≠ 0 := by
    intro h0
    apply hNZK
    have h := Algebra.norm_localization (R := ℤ) (S := 𝓞 K) (Rₘ := ℚ) (Sₘ := K)
      (nonZeroDivisors ℤ) z
    rw [h, h0]
    simp
  have hdvd : ((Ideal.absNorm p : ℤ)) ∣ Algebra.norm ℤ z :=
    Ideal.absNorm_dvd_norm_of_mem (S := 𝓞 K) hzmem
  have hnat : Ideal.absNorm p ∣ (Algebra.norm ℤ z).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h
  have hle_nat : Ideal.absNorm p ≤ (Algebra.norm ℤ z).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hNZ) hnat
  -- 单位根范数：`|N(u - 1)| ≤ (|u| + 1)^2 = 4`
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hunit : ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))‖ = 1 :=
    norm_mixedEmbedding_unit h1 h2 u
  have hone : ‖mixedEmbedding K (1 : K)‖ = 1 := by
    simpa using norm_mixedEmbedding_unit h1 h2 (1 : (𝓞 K)ˣ)
  have hnormle : ‖mixedEmbedding K (algebraMap (𝓞 K) K z)‖ ≤ 2 := by
    calc ‖mixedEmbedding K (algebraMap (𝓞 K) K z)‖
        = ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K)) - mixedEmbedding K (1 : K)‖ := by
          congr 1
          simp [z, map_sub]
      _ ≤ ‖mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))‖ +
            ‖mixedEmbedding K (1 : K)‖ := norm_sub_le _ _
      _ = 2 := by rw [hunit, hone]; norm_num
  have hnorm_eq : ‖mixedEmbedding K (algebraMap (𝓞 K) K z)‖ ^ 2
      = (|Algebra.norm ℚ (algebraMap (𝓞 K) K z)| : ℝ) := by
    rw [← mixedEmbedding_norm_eq_norm_sq h1 h2 (algebraMap (𝓞 K) K z),
      mixedEmbedding.norm_eq_norm]
    rw [Rat.cast_abs]
  have hAbound : (|Algebra.norm ℚ (algebraMap (𝓞 K) K z)| : ℝ) ≤ 4 := by
    rw [← hnorm_eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnormle 2).trans (by norm_num)
  -- 整数范数与有理范数一致
  have hnormZ : (Algebra.norm ℚ) (algebraMap (𝓞 K) K z)
      = ((Algebra.norm ℤ z : ℤ) : ℚ) := by
    have h := Algebra.norm_localization (R := ℤ) (S := 𝓞 K) (Rₘ := ℚ) (Sₘ := K)
      (nonZeroDivisors ℤ) z
    simpa using h
  have hnatAbs_eq_R : ∀ a : ℤ, ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    intro a
    obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg a
    · rw [h]
      simp
    · rw [h]
      simp
  have hnatAbs_eq : ((Algebra.norm ℤ z).natAbs : ℝ)
      = (|Algebra.norm ℚ (algebraMap (𝓞 K) K z)| : ℝ) := by
    have hcast : (Algebra.norm ℚ (algebraMap (𝓞 K) K z) : ℝ)
        = ((Algebra.norm ℤ z : ℤ) : ℝ) := by
      exact_mod_cast hnormZ
    rw [hcast]
    exact hnatAbs_eq_R (Algebra.norm ℤ z)
  have hle_R : (Ideal.absNorm p : ℝ) ≤
      (|Algebra.norm ℚ (algebraMap (𝓞 K) K z)| : ℝ) := by
    calc (Ideal.absNorm p : ℝ)
        ≤ ((Algebra.norm ℤ z).natAbs : ℝ) := by exact_mod_cast hle_nat
      _ = _ := hnatAbs_eq
  linarith

/-- `N𝔭 > 4` 时 `w_𝔭 = 1`。 -/
theorem wq_eq_one_of_prime [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {p : Ideal (𝓞 K)} (hP : p.IsPrime) (hp0 : p ≠ ⊥)
    (hN : (4 : ℝ) < (Ideal.absNorm p : ℝ)) : wq K p = 1 := by
  classical
  haveI hU : Finite (𝓞 K)ˣ := finite_units_imaginaryQuadratic (K := K) hfin
  haveI hW : Finite ↥(wqUnits p) :=
    Finite.of_injective (fun x : ↥(wqUnits p) => (x : (𝓞 K)ˣ)) (by
      intro a b h
      exact Subtype.ext h)
  have hsub : Subsingleton ↥(wqUnits p) := by
    refine ⟨fun a b => ?_⟩
    have ha1 : (a : (𝓞 K)ˣ) = 1 :=
      units_isOneMod_eq_one_of_prime K hfin hP hp0 hN a a.2
    have hb1 : (b : (𝓞 K)ˣ) = 1 :=
      units_isOneMod_eq_one_of_prime K hfin hP hp0 hN b b.2
    exact Subtype.ext (ha1.trans hb1.symm)
  have hcard_le : Nat.card ↥(wqUnits p) ≤ 1 :=
    (Finite.card_le_one_iff_subsingleton).mpr hsub
  have hcard_pos : 0 < Nat.card ↥(wqUnits p) := by
    haveI : Nonempty ↥(wqUnits p) := ⟨1, (wqUnits p).one_mem⟩
    exact Nat.card_pos
  have hcard_eq : Nat.card ↥(wqUnits p) = 1 :=
    le_antisymm hcard_le (Nat.succ_le_of_lt hcard_pos)
  rw [← card_wqUnits (K := K) p]
  exact hcard_eq

/-- 素理想处的射线类数（用 `w_𝔭 = 1` 与 `φ_K(𝔭) = N𝔭 - 1`）。 -/
theorem rayClassNumberStd_prime [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {p : Ideal (𝓞 K)} (hP : p.IsPrime) (hp0 : p ≠ ⊥)
    (hN : (4 : ℝ) < (Ideal.absNorm p : ℝ)) :
    (rayClassNumberStd K p : ℝ)
      = (classNumber K : ℝ) * ((Ideal.absNorm p : ℝ) - 1) /
          (NumberField.Units.torsionOrder K : ℝ) := by
  have hprod := rayClassNumberStd_mul_torsionOrder K hfin p hp0
  have hwq := wq_eq_one_of_prime K hfin hP hp0 hN
  have hphi := eulerPhi_prime hP hp0
  have hNP : 1 ≤ Ideal.absNorm p :=
    Nat.succ_le_of_lt (absNorm_pos_of_ne_bot (K := K) hp0)
  have hsub : ((Ideal.absNorm p - 1 : ℕ) : ℝ) = (Ideal.absNorm p : ℝ) - 1 := by
    rw [Nat.cast_sub hNP]
    norm_num
  have htau_pos : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  have hprodR : (rayClassNumberStd K p : ℝ) * (NumberField.Units.torsionOrder K : ℝ)
      = (classNumber K : ℝ) * ((Ideal.absNorm p : ℝ) - 1) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hprod
    push_cast at h
    rw [hphi, hwq] at h
    rw [hsub] at h
    simpa [mul_assoc] using h
  rw [eq_div_iff htau_pos.ne']
  exact hprodR

/-- 素理想处 `mainTermStd` 的化简：除去一个 `O_K(1)` 项，主项变成
`(h_K/w_K) ζ_K(2) N𝔭 − λ_K² (log N𝔭)²`。 -/
private theorem mainTermStd_prime_diff [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) {p : Ideal (𝓞 K)} (hP : p.IsPrime) (hp0 : p ≠ ⊥)
    (hN : (4 : ℝ) < (Ideal.absNorm p : ℝ)) :
    mainTermStd K p
        - ((classNumber K : ℝ) / (NumberField.Units.torsionOrder K : ℝ) * zetaTwo K *
              (Ideal.absNorm p : ℝ)
            - (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)
      = ((classNumber K : ℝ) / (NumberField.Units.torsionOrder K : ℝ) * zetaTwo K) *
          (((Ideal.absNorm p : ℝ) - 1) * (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2) -
            (Ideal.absNorm p : ℝ)) := by
  have hray := rayClassNumberStd_prime K hfin hP hp0 hN
  have hE := eulerFactor_prime K hP hp0
  have hSig := sigmaQ_prime K hP hp0
  have hphi := eulerPhi_prime hP hp0
  have hNP : 1 ≤ Ideal.absNorm p :=
    Nat.succ_le_of_lt (absNorm_pos_of_ne_bot (K := K) hp0)
  have hsub : ((Ideal.absNorm p - 1 : ℕ) : ℝ) = (Ideal.absNorm p : ℝ) - 1 := by
    rw [Nat.cast_sub hNP]
    norm_num
  have hn : (Ideal.absNorm p : ℝ) ≠ 0 := by
    have h := absNorm_pos_of_ne_bot (K := K) hp0
    exact_mod_cast (ne_of_gt h)
  have hn1 : (Ideal.absNorm p : ℝ) - 1 ≠ 0 := by linarith
  have htau_ne : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 := by
    have h := NumberField.Units.torsionOrder_pos K
    exact_mod_cast (ne_of_gt h)
  unfold mainTermStd
  rw [hray, hE, hphi, hSig, hsub]
  field_simp [hn, hn1, htau_ne]
  ring

/-- **素理想模二次矩推论**（论文第 460–481 行）：由定理 1.1 化简得到 -/
theorem prime_second_moment [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (p : Ideal (𝓞 K)), p.IsPrime → p ≠ ⊥ →
        Q0 ≤ (Ideal.absNorm p : ℝ) →
        |SKStd K p -
            ((classNumber K : ℝ) / (NumberField.Units.torsionOrder K : ℝ) *
                zetaTwo K * (Ideal.absNorm p : ℝ)
              - (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)|
          ≤ C * Real.log (Ideal.absNorm p : ℝ) := by
  classical
  obtain ⟨C11, hC11, Q11, hQ11, hbound⟩ := theorem_1_1_complete K hfin
  let coeff : ℝ := (classNumber K : ℝ) / (NumberField.Units.torsionOrder K : ℝ) * zetaTwo K
  let C : ℝ := C11 + 2 * |coeff|
  let Q0 : ℝ := max Q11 5
  refine ⟨C, ?_, Q0, ?_, ?_⟩
  · have hnn : 0 ≤ 2 * |coeff| := by positivity
    dsimp [C]
    linarith
  · dsimp [Q0]
    exact le_trans hQ11 (le_max_left _ _)
  intro p hP hp0 hQ
  have hQ5 : (5 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
    have hle : (5 : ℝ) ≤ Q0 := by
      dsimp [Q0]
      exact le_max_right _ _
    linarith
  have hN : (4 : ℝ) < (Ideal.absNorm p : ℝ) := by linarith
  have hQ11p : Q11 ≤ (Ideal.absNorm p : ℝ) := by
    have hle : Q11 ≤ Q0 := by
      dsimp [Q0]
      exact le_max_left _ _
    linarith
  have h11p := hbound p hp0 hQ11p
  have hlog5 : (1 : ℝ) ≤ Real.log 5 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5)]
    exact le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))
  have hlog1 : (1 : ℝ) ≤ Real.log (Ideal.absNorm p : ℝ) :=
    le_trans hlog5 (Real.log_le_log (by norm_num) hQ5)
  have hmain_diff := mainTermStd_prime_diff K hfin hP hp0 hN
  have hbr : |((Ideal.absNorm p : ℝ) - 1) *
        (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2) - (Ideal.absNorm p : ℝ)| ≤ 2 := by
    have hn : (Ideal.absNorm p : ℝ) ≠ 0 := by
      have h := absNorm_pos_of_ne_bot (K := K) hp0
      exact_mod_cast (ne_of_gt h)
    have ht0 : 0 ≤ 1 / (Ideal.absNorm p : ℝ) := by positivity
    have ht1 : 1 / (Ideal.absNorm p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hsq : 1 / (Ideal.absNorm p : ℝ) ^ 2 = (1 / (Ideal.absNorm p : ℝ)) ^ 2 := by
      field_simp [hn]
    have hformula : ((Ideal.absNorm p : ℝ) - 1) *
          (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2) - (Ideal.absNorm p : ℝ)
        = -1 - (1 / (Ideal.absNorm p : ℝ)) + (1 / (Ideal.absNorm p : ℝ)) ^ 2 := by
      rw [hsq]
      field_simp [hn]
      ring
    rw [hformula]
    have ht2le : (1 / (Ideal.absNorm p : ℝ)) ^ 2 ≤ 1 / (Ideal.absNorm p : ℝ) := by
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hmain_bound : |mainTermStd K p -
        (coeff * (Ideal.absNorm p : ℝ) -
          (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)| ≤ 2 * |coeff| := by
    rw [hmain_diff]
    calc |coeff * (((Ideal.absNorm p : ℝ) - 1) *
            (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2) - (Ideal.absNorm p : ℝ))|
        = |coeff| * |((Ideal.absNorm p : ℝ) - 1) *
            (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2) - (Ideal.absNorm p : ℝ)| := abs_mul _ _
      _ ≤ |coeff| * 2 := mul_le_mul_of_nonneg_left hbr (abs_nonneg _)
      _ = 2 * |coeff| := by ring
  have hcombine : |SKStd K p -
        (coeff * (Ideal.absNorm p : ℝ) -
          (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)|
      ≤ C11 * Real.log (Ideal.absNorm p : ℝ) + 2 * |coeff| := by
    calc |SKStd K p -
          (coeff * (Ideal.absNorm p : ℝ) -
            (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)|
        = |(SKStd K p - mainTermStd K p) +
            (mainTermStd K p -
              (coeff * (Ideal.absNorm p : ℝ) -
                (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2))| := by ring_nf
      _ ≤ |SKStd K p - mainTermStd K p| +
            |mainTermStd K p -
              (coeff * (Ideal.absNorm p : ℝ) -
                (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)| := abs_add_le _ _
      _ ≤ C11 * Real.log (Ideal.absNorm p : ℝ) + 2 * |coeff| := by linarith
  calc |SKStd K p -
        (coeff * (Ideal.absNorm p : ℝ) -
          (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)|
      ≤ C11 * Real.log (Ideal.absNorm p : ℝ) + 2 * |coeff| := hcombine
    _ ≤ C11 * Real.log (Ideal.absNorm p : ℝ) +
          (2 * |coeff|) * Real.log (Ideal.absNorm p : ℝ) := by
        have hcoefnn : 0 ≤ 2 * |coeff| := by positivity
        nlinarith
    _ = C * Real.log (Ideal.absNorm p : ℝ) := by
        dsimp [C]
        ring

/-- 与论文记号逐字对应的版本（系数写 `h_K / w_K`）。 -/
theorem prime_second_moment_wK [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (p : Ideal (𝓞 K)), p.IsPrime → p ≠ ⊥ →
        Q0 ≤ (Ideal.absNorm p : ℝ) →
        |SKStd K p -
            ((classNumber K : ℝ) / (wK K : ℝ) *
                zetaTwo K * (Ideal.absNorm p : ℝ)
              - (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)|
          ≤ C * Real.log (Ideal.absNorm p : ℝ) := by
  obtain ⟨C, hC, Q0, hQ0, h⟩ := prime_second_moment K hfin
  refine ⟨C, hC, Q0, hQ0, ?_⟩
  intro p hP hp0 hQ
  simpa [wK_eq_torsionOrder K hfin] using h p hP hp0 hQ

/-- `prime_moment` 作为论文记号的别名。 -/
theorem prime_moment [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
      ∀ (p : Ideal (𝓞 K)), p.IsPrime → p ≠ ⊥ →
        Q0 ≤ (Ideal.absNorm p : ℝ) →
        |SKStd K p -
            ((classNumber K : ℝ) / (wK K : ℝ) *
                zetaTwo K * (Ideal.absNorm p : ℝ)
              - (lambdaK K) ^ 2 * (Real.log (Ideal.absNorm p : ℝ)) ^ 2)|
          ≤ C * Real.log (Ideal.absNorm p : ℝ) :=
  prime_second_moment_wK K hfin

end RayClassHeckeMoment
