import Mathlib.Tactic
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.ClassCountBridge
import RayClassHeckeMoment.FinalEstimates
import RayClassHeckeMoment.Lemma21Gp
import RayClassHeckeMoment.ModuleEUncond
import RayClassHeckeMoment.Rebuild

/-! # `ModuleE`：模块 E 的最后一跳（逐类计数误差 ⟹ `P_χ` 收敛） -/
open Filter Ideal NumberField
open NumberField.mixedEmbedding
open scoped Classical BigOperators Topology nonZeroDivisors


/-
# 模块 E 的最后一跳

本文件不含 `sorry` / `admit` / 自定义公理。

论文第 381–429 行（模块 E）要证：非主射线类特征 `χ` 的部分和
`P_χ(T) = Σ_{N𝔞≤T} χ(𝔞)/N𝔞` 收敛。工程里已有的
`ModuleEUncond.tendsto_Pchi_std_of_classCount_bound` 把它归结为**逐射线类计数误差**

```
∀ C, ∀ N ≥ 1,  ‖M_C(N) − c·N‖ ≤ K₀·(√(N/Q) + 1)     （c 与类 C 无关）
```

本文件把「这个前提从哪里来」完整接完，**模块 E 到此无条件**：

```
每类有非零、与 𝔮 互素的整理想代表（ClassRepGap，本文件已证）
        │
        ▼
classCountStd = MC（每类）        几何：MCAlphaSet 基数 = 平移圆盘格点数 ± 1
        │                                        （本文件已证）
        └──────┬─────────────────────────────────┘
               ▼
      逐类计数误差（c = λ_K·φ_K(𝔮)/(h_𝔮·N𝔮)，与类无关）
               ▼
   tendsto_Pchi_std_of_classCount_bound
               ▼
   tendsto_Pchi_std_uncond（无条件）  →  FinalEstimates.ModuleEGap K
```

## 主要出口

1. `pointwise_std_of_geom_count`：**论文引理 2.1 的逐类误差（标准群版）**。
   由「生成元集合的圆盘计数误差」推出

   ```
   |M_C(x) − λ_K·φ_K(𝔮)/(h_𝔮·N𝔮)·x| ≤ C·(√(x/N𝔮) + 1)，
   ```

   主项系数用 `mainTermCoeffStd_eq`（不是 `J/P_𝔮` 那个无穷群的
   `rayClassNumberCorrect` 空洞版本），
   `h_𝔮 = rayClassNumberStd K q = |I(𝔮)/P_𝔮|`。
2. `MCAlphaSetDiscGap_holds`：**生成元集合与平移圆盘格点数的基数差 ≤ 1**。
   例外点 `α = 0 ↔ y = −1` 只在 `−1 ∈ 𝔮𝔟⁻¹`（即 `𝔮 = ⊤`）时出现，所以是 ≤ 1
   而不是等式；下游把它吸收进常数。
3. `ClassRepGap_holds`：**每个射线类都有非零、与 `𝔮` 互素的整理想代表**。
   证明：取分式理想代表 `J`，写成 `J = (a)⁻¹·A`；用一般 CRT
   （`IsDedekindDomain.exists_forall_sub_mem_ideal`）取 `x ∈ 𝓞_K`，使其
   `≡ 1 (mod 𝔮)`、且在 `𝔭 ∤ 𝔮` 处赋值不小于 `max(v_𝔭(a) − v_𝔭(A), 0)`；
   于是 `x·J` 各处的 `count` 非负、`𝔭 ∣ 𝔮` 处为 `0`，由
   `ClassRep.le_one_of_count_nonneg` 与 `classOfIdealStd_eq_some`
   得到非零、与 `𝔮` 互素的整理想 `b`，最后用
   `rayClassOfIdealStd_eq_mk_of_isOneMod`（`b = (x)·J`、`x ≡ 1 (mod 𝔮)` ⟹ 同类）
   得到 `classOfIdealStd K q b = some C`。`𝔮 = ⊤` 分支直接取 `b = A`。
4. `tendsto_Pchi_std_uncond`：**模块 E 无条件版**（非主特征 `P_χ` 收敛）。
5. `moduleEGap`：无条件的 `FinalEstimates.ModuleEGap K`。

本文件依赖 `ClassRep.le_one_of_count_nonneg`（「`count` 非负 ⟹ 整理想」）。
-/




set_option maxHeartbeats 1600000



namespace RayClassHeckeMoment

variable {K : Type*} [Field K] [NumberField K]

/-! ## 一、缺口陈述（几何与代表，均已在本文证掉） -/

/-- **代表存在性（本文件已证，见 `ClassRepGap_holds`）：每个射线类都有非零、
与 `𝔮` 互素的整理想代表。**

陈述里互素性用 `IsCoprimeTo K q`（逐素位赋值 `= 0`）表达，这正是
`classOfIdealStd` / `classCountStd_eq_MC` 需要的形状；它与整理想的
`IsCoprime b q` 等价。

证明见 `ClassRepGap_holds`：取分式理想代表 `J = (a)⁻¹·A`，用一般 CRT 找
`x ≡ 1 (mod 𝔮)` 且清干净分母，最后 `b := (x)·J`。 -/
def ClassRepGap (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ C : rayClassGroupStd K q,
    ∃ b : Ideal (𝓞 K), b ≠ ⊥ ∧
      IsCoprimeTo K q ((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ∧
      classOfIdealStd K q b = some C

/-- **几何桥（已证，见 `MCAlphaSetDiscGap_holds`）：`MCAlphaSet` 的基数与
平移圆盘格点数相差不超过 1。**

`α ↦ y := mixedEmbedding(α) − 1` 给出 `MCAlphaSet q 𝔟 x` 到
「`y ∈ idealLatticeComplex(𝔮𝔟⁻¹)` 且 `‖1+y‖ ≤ √(x/N𝔟)`」的单射
（`(α − 1) ∈ 𝔮𝔟⁻¹` 来自 `MCDict.mem_rayLattice_iff` 的反方向）。

反方向：给定圆盘里的格点 `y`，取 `a ∈ 𝔮𝔟⁻¹` 使 `mixedEmbedding a = y`，
令 `α := 1 + a`；则当 `α ≠ 0` 时 `mem_rayLattice_iff` 的正方向给出
`IsOneMod K q α` 与 `(α)·𝔟 ≤ 1`，范数条件也自动满足。
唯一的例外点是 `α = 0`，它对应 `y = −1`；`−1 ∈ 𝔮𝔟⁻¹` 等价于 `𝔟 ⊆ 𝔮`，
与 `(𝔟,𝔮)=1` 合起来只能发生在 `𝔮 = ⊤`。

所以这里**不是等式而是 ≤ 1**：`𝔮 = ⊤` 时确实差 1。下游把它吸收进常数
（`classCountStd_bound` 里每个类取 `C_C + 1`，再有限求和）。
证明见 `MCAlphaSetDiscGap_holds`。 -/
def MCAlphaSetDiscGap (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) : Prop :=
  ∀ (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥), IsCoprime b q →
    ∀ x : ℝ, 1 ≤ x →
      |(Nat.card (MCAlphaSet q b hb x) : ℝ) -
        ({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q b hq hb) ∧
            ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ))}.ncard : ℝ)| ≤ 1

/-! ## 二、主项系数：共同主项（标准射线类群版）

`c = λ_K·φ_K(𝔮)/(h_𝔮·N𝔮)`，其中 `h_𝔮 = |Cl_𝔮| = Nat.card (rayClassGroupStd K q)`
（不是 `J/P_𝔮` 那个无穷群的 `rayClassNumberCorrect`）。 -/

/-- 模块 E 逐类误差里的**共同主项系数**。 -/
noncomputable def moduleEMainCoeff (q : Ideal (𝓞 K)) : ℝ :=
  lambdaK K * (eulerPhi K q : ℝ) /
    ((rayClassNumberStd K q : ℝ) * (Ideal.absNorm q : ℝ))

/-- 实数的复数范数：`‖n − c·x‖_ℂ = |n − c·x|_ℝ`（`n` 为自然数、`c x` 为实数）。

把 `classCountStd`（自然数）的复范数误差换成实数绝对值误差时用。 -/
theorem norm_ofRealNatCast_sub_mul (n : ℕ) (c x : ℝ) :
    ‖(((n : ℝ) : ℂ)) - (c : ℂ) * (x : ℂ)‖ = |(n : ℝ) - c * x| := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-! ## 三、论文引理 2.1 的逐类误差（标准群版，主项是真的）

`Lemma21Final.pointwise_of_count_bound` 的 `hclass` 前提用的是
`rayClassNumberCorrect`（`J/P_𝔮`，无限，基数 `0`），所以该前提**不可满足**、定理空洞。
下面用 `mainTermCoeffStd_eq`（无条件）把同一条推理在标准群上重做一遍。

与 `Lemma21Final.pointwise_of_count_bound` 的唯一区别：主项系数换成
`moduleEMainCoeff`（分母是 `rayClassNumberStd`），所以 `mainTermCoeffStd_eq`
直接可用，不再需要任何类数公式前提。 -/
theorem pointwise_std_of_geom_count [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥)
    (C : ℝ)
    (hcount : ∀ x : ℝ, 1 ≤ x →
      |(Nat.card (MCAlphaSet q b hb x) : ℝ) -
        2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| ≤
        C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1)) :
    ∀ x : ℝ, 1 ≤ x →
      |(MC q (rayClassOfIdeal K q b) x : ℝ) - moduleEMainCoeff (K := K) q * x| ≤
        C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
  intro x hx
  -- 基本正性
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hD : 0 < Real.sqrt |(discr K : ℝ)| := sqrt_abs_discr_pos (K := K)
  have hQ : (0 : ℝ) < (Ideal.absNorm q : ℝ) := by
    have hne : Ideal.absNorm q ≠ 0 := fun h0 => hq (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hNb : (0 : ℝ) < (Ideal.absNorm b : ℝ) := by
    have hne : Ideal.absNorm b ≠ 0 := fun h0 => hb (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hphiN : (eulerPhi K q : ℝ) ≠ 0 := by
    exact_mod_cast (eulerPhi_pos K q hq).ne'
  have hwqpos : 0 < wq K q := wq_pos_imaginaryQuadratic (K := K) hfin q
  have hwqR : (0 : ℝ) < (wq K q : ℝ) := by exact_mod_cast hwqpos
  haveI : Finite ↥(wqUnits q) := finite_wqUnits_imaginaryQuadratic (K := K) hfin q
  -- 两块零件：`M_C = #α / w_𝔮`、主项 `(面积/w_𝔮) = c·x`
  have hMC : (MC q (rayClassOfIdeal K q b) x : ℝ) =
      (Nat.card (MCAlphaSet q b hb x) : ℝ) / (wq K q : ℝ) :=
    MC_eq_latticeCount (K := K) h1 h2 q b hb x
  have hmain := mainTermCoeffStd_eq (K := K) hfin q b hq hb x hQ hNb hphiN hwqR.ne' hD
  -- 记号
  set area : ℝ := 2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))
    with harea
  set w : ℝ := (wq K q : ℝ) with hw
  have hwpos : 0 < w := by rw [hw]; exact hwqR
  have hw1 : (1 : ℝ) ≤ w := by
    rw [hw]
    exact_mod_cast hwqpos
  -- 论文主项：`πR²/covol` 的显式化简（`mainTermCoeffStd_eq` 的左边）
  have hkey : area = Real.pi * (x / (Ideal.absNorm b : ℝ)) /
      (Real.sqrt |(discr K : ℝ)| / 2 *
        ((Ideal.absNorm q : ℝ) / (Ideal.absNorm b : ℝ))) := by
    rw [harea]
    field_simp
  have hcx : moduleEMainCoeff (K := K) q * x = area / w := by
    show lambdaK K * (eulerPhi K q : ℝ) /
        ((rayClassNumberStd K q : ℝ) * (Ideal.absNorm q : ℝ)) * x = area / w
    rw [hkey]
    exact hmain.symm
  -- 差写成「一个因子 × 计数误差」
  have hdiff : (MC q (rayClassOfIdeal K q b) x : ℝ) - moduleEMainCoeff (K := K) q * x =
      (1 / w) * ((Nat.card (MCAlphaSet q b hb x) : ℝ) - area) := by
    rw [hMC, hcx]
    ring
  rw [hdiff, abs_mul]
  have hwabs : |(1 : ℝ) / w| = 1 / w := abs_of_pos (by positivity)
  rw [hwabs]
  have hle1 : 1 / w ≤ 1 := by
    rw [div_le_one hwpos]
    exact hw1
  calc (1 / w) * |(Nat.card (MCAlphaSet q b hb x) : ℝ) - area|
      ≤ 1 * |(Nat.card (MCAlphaSet q b hb x) : ℝ) - area| :=
        mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    _ = |(Nat.card (MCAlphaSet q b hb x) : ℝ) - area| := one_mul _
    _ ≤ C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := hcount x hx

/-! ## 四、几何桥：`MCAlphaSet` 的基数 = 平移圆盘格点数（差 ≤ 1）

这一节证明几何桥 `MCAlphaSetDiscGap`。

思路：令 `Λ = 𝔮𝔟⁻¹`。把问题搬到 `mixedSpace K`，再用等距同构
`mixedSpace ≃ ℂ` 搬到 `ℂ`。

* 集合 `T = {w ∈ Λ : ‖mixedEmbedding 1 + w‖ ≤ √(x/N𝔟)}`；它在 `mixedSpace`
  里就是「以 `−mixedEmbedding 1` 为心的圆盘里的格点」，与 `ℂ` 里
  `S = {y ∈ Λ_ℂ : ‖1+y‖ ≤ √(x/N𝔟)}` 通过等距 `e` 一一对应，故基数相等。
* `T` 有限：它是「离散格 ∩ 有界集」（`ZSpan.setFinite_inter`）。
* `MCAlphaSet → T` 的映射 `Φ : α ↦ mixedEmbedding(α − 1)` 是单射，像是
  `T \ {−mixedEmbedding 1}`（例外点正是 `α = 0`）。
* 于是 `#MCAlphaSet = T.ncard − [−s ∈ T]`，与 `S.ncard` 差不超过 1。
-/

/-- **几何桥（已证）**：`MCAlphaSet` 与平移圆盘格点数的基数差 ≤ 1。

证明见本节说明；关键中间量是 `T`（`mixedSpace K` 里的格点圆盘）与
`Φ : α ↦ mixedEmbedding(α − 1)`。 -/
theorem MCAlphaSetDiscGap_holds [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    MCAlphaSetDiscGap K hfin := by
  intro q b hq hb hcop x hx
  classical
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one (K := K) hfin
  have hNb : (0 : ℝ) < (Ideal.absNorm b : ℝ) := by
    have hne : Ideal.absNorm b ≠ 0 := fun h0 => hb (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hxnn : (0 : ℝ) ≤ x / (Ideal.absNorm b : ℝ) := by positivity
  set I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := rayLattice q b hq hb with hI
  set R : ℝ := Real.sqrt (x / (Ideal.absNorm b : ℝ)) with hRdef
  have hRsq : R ^ 2 = x / (Ideal.absNorm b : ℝ) := by
    rw [hRdef]; exact Real.sq_sqrt hxnn
  set e : mixedSpace K ≃ₗᵢ[ℝ] ℂ := mixedSpaceIsometryEquivComplex h1 h2 with hedef
  set s : mixedSpace K := mixedEmbedding K (1 : K) with hsdef
  have hes : e s = (1 : ℂ) := by
    rw [hedef, hsdef]
    have h := mixedSpaceEquivComplex_apply_mixedEmbedding (K := K) h1 h2 (1 : 𝓞 K)
    simpa using h
  have hneg : (-s : mixedSpace K) = mixedEmbedding K (-1 : K) := by
    rw [hsdef]
    simp
  -- 格在 `ℂ` 里的成员判定
  have hmap : idealLatticeComplex (K := K) hfin I = Submodule.map
      (LinearMap.restrictScalars ℤ e.toLinearMap) (mixedEmbedding.idealLattice K I) :=
    complexLattice_eq_map (K := K) h1 h2 _
  have hmem_iff : ∀ y : ℂ, y ∈ idealLatticeComplex (K := K) hfin I ↔
      e.symm y ∈ mixedEmbedding.idealLattice K I := by
    intro y
    rw [hmap]
    constructor
    · intro hy
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hy
      rw [← hwe]
      simpa using hw
    · intro hy
      exact Submodule.mem_map.mpr ⟨e.symm y, hy, LinearIsometryEquiv.apply_symm_apply e y⟩
  -- 两个集合
  set S : Set ℂ := {y : ℂ | y ∈ idealLatticeComplex (K := K) hfin I ∧ ‖(1 : ℂ) + y‖ ≤ R}
    with hSdef
  set T : Set (mixedSpace K) :=
    {w : mixedSpace K | w ∈ mixedEmbedding.idealLattice K I ∧ ‖s + w‖ ≤ R} with hTdef
  -- `S = e '' T`
  have himage : e '' T = S := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hmap]
        exact Submodule.mem_map.mpr ⟨w, hw.1, rfl⟩
      · have hsum : (1 : ℂ) + e w = e (s + w) := by rw [map_add, hes]
        rw [hsum, LinearIsometryEquiv.norm_map]
        exact hw.2
    · rintro ⟨hyL, hyR⟩
      exact ⟨e.symm y, ⟨(hmem_iff y).mp hyL, by
        have hsum : e (s + e.symm y) = (1 : ℂ) + y := by
          rw [map_add, LinearIsometryEquiv.apply_symm_apply, hes]
        calc ‖s + e.symm y‖ = ‖e (s + e.symm y)‖ := (LinearIsometryEquiv.norm_map e _).symm
          _ = ‖(1 : ℂ) + y‖ := by rw [hsum]
          _ ≤ R := hyR⟩, LinearIsometryEquiv.apply_symm_apply e y⟩
  have hST : S.ncard = T.ncard := by
    rw [← himage, Set.ncard_image_of_injective T e.injective]
  -- `T` 有限
  have hfinT : T.Finite := by
    have hbounded : Bornology.IsBounded {w : mixedSpace K | ‖w‖ ≤ R + ‖s‖} := by
      simpa only [Metric.closedBall, dist_zero_right] using
        (Metric.isBounded_closedBall (x := (0 : mixedSpace K)) (r := R + ‖s‖))
    have h := ZSpan.setFinite_inter
      (b := NumberField.mixedEmbedding.fractionalIdealLatticeBasis K I)
      (s := {w : mixedSpace K | ‖w‖ ≤ R + ‖s‖}) hbounded
    rw [NumberField.mixedEmbedding.span_idealLatticeBasis] at h
    refine h.subset ?_
    intro w hw
    refine ⟨?_, hw.1⟩
    calc ‖w‖ = ‖(s + w) - s‖ := by ring_nf
      _ ≤ ‖s + w‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ R + ‖s‖ := by linarith [hw.2]
  -- `Φ : MCAlphaSet → T`，`Φ '' univ = T \ {-s}`
  let Φ : MCAlphaSet q b hb x → mixedSpace K := fun α => mixedEmbedding K (α.1 - 1)
  have hΦinj : Function.Injective Φ := by
    intro α β hab
    have h2' : α.1 - 1 = β.1 - 1 := NumberField.mixedEmbedding_injective K hab
    exact Subtype.ext (by linear_combination h2')
  have hΦimg : Φ '' Set.univ = T \ {(-s : mixedSpace K)} := by
    ext w
    constructor
    · rintro ⟨α, -, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [NumberField.mixedEmbedding.mem_idealLattice K I]
        exact ⟨α.1 - 1,
          (mem_rayLattice_iff q b hq hb hcop α.1 α.2.1).mpr ⟨α.2.2.1, α.2.2.2.1⟩, rfl⟩
      · have hsadd : s + Φ α = mixedEmbedding K α.1 := by
          simp only [Φ, hsdef, map_sub]
          abel
        rw [hsadd]
        calc ‖mixedEmbedding K α.1‖ = Real.sqrt (‖mixedEmbedding K α.1‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (x / (Ideal.absNorm b : ℝ)) := Real.sqrt_le_sqrt α.2.2.2.2
          _ = R := hRdef.symm
      · intro hw
        rw [hneg] at hw
        have h1' : α.1 - 1 = -1 := NumberField.mixedEmbedding_injective K hw
        have h0 : α.1 = 0 := by linear_combination h1'
        exact α.2.1 h0
    · rintro ⟨⟨hwL, hwR⟩, hwne⟩
      obtain ⟨a, haI, haeq⟩ :=
        (NumberField.mixedEmbedding.mem_idealLattice K I).mp hwL
      have hane : a ≠ -1 := by
        intro had
        apply hwne
        rw [← haeq, had, hneg]
        exact Set.mem_singleton _
      have hα0 : (1 + a : K) ≠ 0 := by
        intro h0
        exact hane (by linear_combination h0)
      have hmemval : (1 + a) - 1 ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
        convert haI using 2
        ring
      have hone := (mem_rayLattice_iff q b hq hb hcop (1 + a) hα0).mp hmemval
      refine ⟨⟨1 + a, hα0, hone.1, hone.2, ?_⟩, Set.mem_univ _, ?_⟩
      · have hsadd : s + w = mixedEmbedding K (1 + a) := by
          rw [← haeq, hsdef, map_add]
        have hnorm : ‖mixedEmbedding K (1 + a)‖ ≤ R := by
          rw [← hsadd]; exact hwR
        calc ‖mixedEmbedding K (1 + a)‖ ^ 2 ≤ R ^ 2 := by
              exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = x / (Ideal.absNorm b : ℝ) := hRsq
      · show mixedEmbedding K ((1 + a) - 1) = w
        rw [show (1 + a) - 1 = a by ring, haeq]
  have hMC : Nat.card (MCAlphaSet q b hb x) = (T \ {(-s : mixedSpace K)}).ncard := by
    rw [← hΦimg, Set.ncard_image_of_injective Set.univ hΦinj, Set.ncard_univ]
  -- 分情况：`-s` 是否在 `T` 里（`-s ∈ T ↔ α = 0` 那个例外点）
  by_cases hmem : (-s : mixedSpace K) ∈ T
  · have hdiff := Set.ncard_diff_singleton_add_one hmem hfinT
    have hSval : S.ncard = (T \ {(-s : mixedSpace K)}).ncard + 1 := by
      rw [hST, ← hdiff]
    rw [hMC, hSval]
    have hcast : ((T \ {(-s : mixedSpace K)}).ncard : ℝ) -
        (((T \ {(-s : mixedSpace K)}).ncard + 1 : ℕ) : ℝ) = -1 := by
      push_cast
      ring
    rw [hcast]
    norm_num
  · have hTeq : T \ {(-s : mixedSpace K)} = T := by
      ext w
      simp only [Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, -⟩; exact h
      · intro h; exact ⟨h, fun h' => hmem (h' ▸ h)⟩
    rw [hMC, hTeq, hST]
    simp

/-! ## 五、每个射线类都有与 `𝔮` 互素的整理想代表（`ClassRepGap`，已证）

给定 `C : rayClassGroupStd K q`，先取 `J ∈ I(𝔮)` 使 `QuotientGroup.mk J = C`，
用 `FractionalIdeal.exists_eq_spanSingleton_mul` 写成 `J = (a)⁻¹·A`
（`a ∈ 𝓞 K` 非零、`A` 非零整理想）。

要的整理想是 `b := (x)·J = x·A/(a)`，其中 `x : 𝓞 K` 满足

* `x ≡ 1 (mod 𝔮)`（于是 `(x) ∈ P_𝔮`，且 `b` 与 `𝔮` 互素）；
* 对 `𝔭 ∤ 𝔮`，`v_𝔭(x) ≥ max(v_𝔭(a) − v_𝔭(A), 0)`（于是 `b` 在 `𝔭 ∤ 𝔮` 处仍整）。

这样的 `x` 由一般 CRT `IsDedekindDomain.exists_forall_sub_mem_ideal` 给出：
指标集取 `{𝔭 : HeightOneSpectrum // 𝔭.asIdeal ∣ q * span{a}}`
（`Fintype` 由 `Ideal.finite_factors` 给出），`𝔭 ∣ 𝔮` 处目标 `1`、指数
`multIn K q 𝔭.asIdeal`；其余处目标 `c_𝔭 ∈ 𝔭^m \\ 𝔭^{m+1}`、指数 `m + 1`。

然后由 `count` 记账得 `x·J` 各处的 `count` 非负、`𝔭 ∣ 𝔮` 处为 `0`，
用 `ClassRep.le_one_of_count_nonneg` 与 `idealOfLeOne` 取出整理想 `b`，
最后用 `rayClassOfIdealStd_eq_mk_of_isOneMod` 把 `b = (x)·J`、`x ≡ 1 (mod 𝔮)`
翻成同类。`𝔮 = ⊤` 分支直接取 `b = A`。
-/

/-- **主理想扰动引理**：若 `(b) = (α)·J`、`α ≠ 0`、`α ≡ 1 (mod 𝔮)`，则
`b` 的射线类与 `J` 的类相同（`b` 与 `𝔮` 互素是 `rayClassOfIdealStd` 的前提）。 -/

theorem rayClassOfIdealStd_eq_mk_of_isOneMod
    (q : Ideal (𝓞 K)) (b : Ideal (𝓞 K)) (hb : b ≠ 0)
    (hc : IsCoprimeTo K q (unitToFrac b hb))
    (J : ↥(Ifrac K q)) (α : K) (hα0 : α ≠ 0) (hα : IsOneMod K q α)
    (heq : ((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassOfIdealStd K q b hb hc = QuotientGroup.mk J := by
  classical
  set u : Kˣ := Units.mk0 α hα0 with hu
  set tb : (FractionalIdeal (𝓞 K)⁰ K)ˣ := toFractionalIdealUnit K b hb with htb
  have htbval : (tb : FractionalIdeal (𝓞 K)⁰ K) = ((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    coe_fracUnit b hb
  have hpu : ((principalUnit K u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α := rfl
  have hunit : tb = principalUnit K u * (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
    apply Units.ext
    show (tb : FractionalIdeal (𝓞 K)⁰ K) = _
    rw [htbval, Units.val_mul, hpu]
    exact heq
  have huinv : u⁻¹ ∈ Uq K q := by
    show IsOneMod K q ((u⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val]
    exact isOneMod_inv K q hα0 hα
  have hxin : tb⁻¹ * (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = principalUnit K (u⁻¹) := by
    rw [hunit, mul_inv_rev, ← map_inv]
    rw [mul_comm ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹) (principalUnit K (u⁻¹))]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  show QuotientGroup.mk (⟨tb, hc⟩ : ↥(Ifrac K q)) = QuotientGroup.mk J
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf]
  show (tb⁻¹ * (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) ∈ Pq K q
  rw [hxin]
  exact Subgroup.mem_map.mpr ⟨u⁻¹, huinv, rfl⟩

/-- 逐素位「与 `𝔮` 互素」（各 `𝔭 ∣ 𝔮` 处 `count = 0`）⟹ 整理想意义下的
`IsCoprime b q`（即 `b ⊔ q = ⊤`）。

证明：若 `b ⊔ q ≠ ⊤`，取整除它的素理想 `𝔭`，则 `𝔭` 同时整除 `b` 与 `q`；
`𝔭 ∣ b` 给出 `count 𝔭 b ≠ 0`，与互素性矛盾。 -/
theorem isCoprime_of_isCoprimeTo (q b : Ideal (𝓞 K)) (hb : b ≠ ⊥)
    (h : IsCoprimeTo K q ((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    IsCoprime b q := by
  classical
  have hb0 : b ≠ 0 := by simpa [Ideal.zero_eq_bot] using hb
  have hsup : b ⊔ q = ⊤ := by
    by_contra hne
    have hnebot : b ⊔ q ≠ ⊥ := by
      intro hbot
      exact hb (le_bot_iff.mp (hbot ▸ le_sup_left))
    obtain ⟨p, hp⟩ := exists_prime_dvd_of_ne_bot_ne_top K (b ⊔ q) hnebot hne
    have hle : b ⊔ q ≤ p.asIdeal := Ideal.dvd_iff_le.mp hp
    have hpb : p.asIdeal ∣ b := Ideal.dvd_iff_le.mpr (le_trans le_sup_left hle)
    have hpq : p.asIdeal ∣ q := Ideal.dvd_iff_le.mpr (le_trans le_sup_right hle)
    have hcount0 : FractionalIdeal.count K p
        (((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) = 0 := h p hpq
    have hmult0 : (Associates.mk p.asIdeal).count (Associates.mk b).factors = 0 := by
      have h' := hcount0
      rw [FractionalIdeal.count_coe K p hb0] at h'
      exact_mod_cast h'
    exact ((Associates.count_ne_zero_iff_dvd hb0 p.irreducible).mpr hpb) hmult0
  refine ⟨⊤, ⊤, ?_⟩
  simpa [Ideal.mul_top, Ideal.add_eq_sup] using hsup

theorem ClassRepGap_holds : ClassRepGap K := by
  intro q hq C
  classical
  -- 取分式理想代表
  obtain ⟨J, hJ⟩ := QuotientGroup.mk_surjective (s := (Pq K q).subgroupOf (Ifrac K q)) C
  have hJmem : (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ Ifrac K q := J.2
  have hJne : ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    units_val_ne_zero K J
  -- 写成 `(a)⁻¹ · A`
  obtain ⟨a, A, ha0, hAJ⟩ :=
    FractionalIdeal.exists_eq_spanSingleton_mul (K := K) (((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
  have hA0 : A ≠ 0 := by
    intro hA
    apply hJne
    rw [hAJ, hA]
    simp
  have hAbot : A ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using hA0
  have hda0 : (algebraMap (𝓞 K) K a) ≠ 0 := by
    intro h
    exact ha0 (IsFractionRing.injective (𝓞 K) K (by rw [h, map_zero]))
  have hspan0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hda0
  -- `q = ⊤` 的分支：直接取 `b = A`
  by_cases hqt : q = ⊤
  · subst hqt
    have hcopq : IsCoprimeTo K ⊤ (unitToFrac A hA0) := by
      intro p hp
      rw [unitToFrac_eq]
      exact absurd hp (fun h => (IsPrime.ne_top p.isPrime) (top_le_iff.mp (Ideal.dvd_iff_le.mp h)))
    have hone : IsOneMod K ⊤ (algebraMap (𝓞 K) K a) := by
      intro p hp
      exact absurd hp (fun h => (IsPrime.ne_top p.isPrime) (top_le_iff.mp (Ideal.dvd_iff_le.mp h)))
    have heqA : ((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) *
          ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [hAJ, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ hda0, FractionalIdeal.spanSingleton_one, one_mul]
    refine ⟨A, hAbot, ?_, ?_⟩
    · simpa [unitToFrac_eq] using hcopq
    · rw [classOfIdealStd_eq_some ⊤ A hA0 hcopq]
      rw [rayClassOfIdealStd_eq_mk_of_isOneMod ⊤ A hA0 hcopq J _ hda0 hone heqA, hJ]
  -- `q ≠ ⊤` 的分支
  obtain ⟨p₀, hp₀⟩ := exists_prime_dvd_of_ne_bot_ne_top K q hq hqt
  have ha_span0 : Ideal.span ({a} : Set (𝓞 K)) ≠ 0 := by
    have h : Ideal.span ({a} : Set (𝓞 K)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    simpa [Ideal.zero_eq_bot] using h
  have hQ0 : q * Ideal.span ({a} : Set (𝓞 K)) ≠ 0 :=
    mul_ne_zero (by simpa [Ideal.zero_eq_bot] using hq) ha_span0
  let Sp := {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q * Ideal.span ({a} : Set (𝓞 K))}
  haveI : Fintype Sp := (Ideal.finite_factors (R := 𝓞 K) (I := q * Ideal.span ({a} : Set (𝓞 K))) hQ0).fintype
  -- 逐素理想的指数与目标
  let efun : Sp → ℕ := fun i =>
    if i.1.asIdeal ∣ q then multIn K q i.1.asIdeal
    else (FractionalIdeal.count K i.1 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a))
      - FractionalIdeal.count K i.1 (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat + 1
  let tfun : Sp → 𝓞 K := fun i =>
    if i.1.asIdeal ∣ q then 1
    else Classical.choose (Ideal.exists_mem_pow_notMem_pow_succ i.1.asIdeal i.1.ne_bot i.1.isPrime.ne_top
      (FractionalIdeal.count K i.1 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a))
        - FractionalIdeal.count K i.1 (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat)
  -- 一般 CRT
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (Finset.univ : Finset Sp)) (P := fun i : Sp => i.1.asIdeal) (e := efun)
    (by intro i _; exact i.1.prime)
    (by
      intro i _ j _ hij h
      exact hij (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
    (fun i => tfun i.1)
  -- `y ≠ 0`
  have hy0 : y ≠ 0 := by
    intro hyz
    let i₀ : Sp := ⟨p₀, dvd_mul_of_dvd_left hp₀ _⟩
    have hmem := hy i₀ (Finset.mem_univ i₀)
    have hE : efun i₀ = multIn K q p₀.asIdeal := by
      show (if h : p₀.asIdeal ∣ q then multIn K q p₀.asIdeal else _) = _
      rw [dif_pos hp₀]
    have hT : tfun i₀ = 1 := by
      show (if h : p₀.asIdeal ∣ q then 1 else _) = 1
      rw [dif_pos hp₀]
    subst hyz
    rw [hE, hT] at hmem
    have hn : multIn K q p₀.asIdeal ≠ 0 := multIn_ne_zero_of_dvd K q hq p₀ hp₀
    have hle : p₀.asIdeal ^ multIn K q p₀.asIdeal ≤ p₀.asIdeal := pow_le_self (I := p₀.asIdeal) hn
    have hmem' : ((0 : 𝓞 K) - 1) ∈ p₀.asIdeal := hle hmem
    have hmem_neg_one : (-(1 : 𝓞 K)) ∈ p₀.asIdeal := by simpa using hmem'
    have h1p : (1 : 𝓞 K) ∈ p₀.asIdeal := by
      have := (Ideal.neg_mem_iff p₀.asIdeal).mp hmem_neg_one
      simpa using this
    exact (IsPrime.ne_top p₀.isPrime) (Ideal.eq_top_iff_one p₀.asIdeal |>.mpr h1p)
  -- `α := algebraMap y`，`IsOneMod`
  let α : K := algebraMap (𝓞 K) K y
  have hα0 : α ≠ 0 := by
    intro h
    exact hy0 (IsFractionRing.injective (𝓞 K) K (by simpa [α] using h))
  have hIsOne : IsOneMod K q α := by
    intro p hp
    let i : Sp := ⟨p, dvd_mul_of_dvd_left hp _⟩
    have hmem := hy i (Finset.mem_univ i)
    have hE : efun i = multIn K q p.asIdeal := by
      show (if h : p.asIdeal ∣ q then multIn K q p.asIdeal else _) = _
      rw [dif_pos hp]
    have hT : tfun i = 1 := by
      show (if h : p.asIdeal ∣ q then 1 else _) = 1
      rw [dif_pos hp]
    rw [hE, hT] at hmem
    refine ⟨?_, ?_⟩
    · -- `v_𝔭 α = 1`
      rw [show α = algebraMap (𝓞 K) K y from rfl,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      refine le_antisymm (p.intValuation_le_one y) (not_lt.mp ?_)
      intro hlt
      rw [p.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton] at hlt
      have hn : multIn K q p.asIdeal ≠ 0 := multIn_ne_zero_of_dvd K q hq p hp
      have hle : p.asIdeal ^ multIn K q p.asIdeal ≤ p.asIdeal := pow_le_self (I := p.asIdeal) hn
      have hy1 : y - 1 ∈ p.asIdeal := hle hmem
      have h1p : (1 : 𝓞 K) ∈ p.asIdeal := by
        have := Ideal.sub_mem p.asIdeal hlt hy1
        simpa using this
      exact (IsPrime.ne_top p.isPrime) (Ideal.eq_top_iff_one p.asIdeal |>.mpr h1p)
    · -- 同余
      have hdvd : p.asIdeal ^ multIn K q p.asIdeal ∣ Ideal.span ({y - 1} : Set (𝓞 K)) :=
        Ideal.dvd_span_singleton.mpr hmem
      have hint : p.intValuation (y - 1) ≤ WithZero.exp (-(multIn K q p.asIdeal : ℤ)) :=
        (p.intValuation_le_pow_iff_dvd (y - 1) (multIn K q p.asIdeal)).mpr hdvd
      rw [show α - 1 = algebraMap (𝓞 K) K (y - 1) by simp [α],
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact hint
  -- `J` 的 count 分解
  have hcountJ : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K p ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) -
          FractionalIdeal.count K p
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) := by
    intro p
    rw [hAJ,
      FractionalIdeal.count_mul K p (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hda0))
        (FractionalIdeal.coeIdeal_ne_zero.mpr hAbot)]
    rw [show FractionalIdeal.count K p
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) a)⁻¹) =
        -(FractionalIdeal.count K p
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a))) from by
      rw [← FractionalIdeal.spanSingleton_inv]
      exact FractionalIdeal.count_inv K p _]
    ring
  -- 整性
  have hprod0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
      ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    refine mul_ne_zero ?_ hJne
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα0
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
      ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    refine le_one_of_count_nonneg K hprod0 (fun p => ?_)
    rw [FractionalIdeal.count_mul K p (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα0) hJne]
    by_cases hpq : p.asIdeal ∣ q
    · rw [count_spanSingleton_eq_zero_of_isOneMod q hα0 hIsOne p hpq, hJmem p hpq, add_zero]
    · by_cases hpa : p.asIdeal ∣ Ideal.span ({a} : Set (𝓞 K))
      · -- p in S
        have hpQ : p.asIdeal ∣ q * Ideal.span ({a} : Set (𝓞 K)) := dvd_mul_of_dvd_right hpa q
        have hmem := hy ⟨p, hpQ⟩ (Finset.mem_univ _)
        have hE : efun ⟨p, hpQ⟩ = (FractionalIdeal.count K p
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
            FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat + 1 := by
          show (if h : p.asIdeal ∣ q then _ else _) = _
          rw [dif_neg hpq]
        have hT : tfun ⟨p, hpQ⟩ = Classical.choose
            (Ideal.exists_mem_pow_notMem_pow_succ p.asIdeal p.ne_bot p.isPrime.ne_top
              (FractionalIdeal.count K p
                (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
              FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat) := by
          show (if h : p.asIdeal ∣ q then 1 else _) = _
          rw [dif_neg hpq]
        rw [hE] at hmem
        have hcspec : tfun ⟨p, hpQ⟩ ∈ p.asIdeal ^ (FractionalIdeal.count K p
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
            FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat ∧
            tfun ⟨p, hpQ⟩ ∉ p.asIdeal ^ ((FractionalIdeal.count K p
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
            FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat + 1) := by
          rw [hT]
          exact Classical.choose_spec (Ideal.exists_mem_pow_notMem_pow_succ p.asIdeal p.ne_bot p.isPrime.ne_top _)
        have hymem : y ∈ p.asIdeal ^ (FractionalIdeal.count K p
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
            FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat := by
          have hle' : p.asIdeal ^ ((FractionalIdeal.count K p
                (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
              FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat + 1) ≤
              p.asIdeal ^ (FractionalIdeal.count K p
                (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
              FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat :=
            pow_le_pow_right (Nat.le_succ _)
          have := Ideal.add_mem _ hcspec.1 (hle' hmem)
          simpa [add_sub_cancel] using this
        have hynot : y ∉ p.asIdeal ^ ((FractionalIdeal.count K p
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
            FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat + 1) := by
          intro hmem2
          exact hcspec.2 (by
            have : tfun ⟨p, hpQ⟩ = y - (y - tfun ⟨p, hpQ⟩) := by ring
            rw [this]
            exact Ideal.sub_mem _ hmem2 hmem)
        have hcountα : FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) =
            ((FractionalIdeal.count K p
                (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
              FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat : ℤ) := by
          have h := count_principalUnit_eq_of_mem_pow_notMem_pow_succ K p y (Units.mk0 α hα0)
            (by simp [α, Units.mk0]) _ hymem hynot
          simpa [α] using h
        rw [hcountα, hcountJ p]
        have htoNat : ((FractionalIdeal.count K p
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
            FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).toNat : ℤ) ≥
            (FractionalIdeal.count K p
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) -
            FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))) :=
          Int.self_le_toNat _
        ring_nf
        linarith
      · -- p not in S
        have hda : FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) = 0 := by
          rw [← FractionalIdeal.coeIdeal_span_singleton (S := nonZeroDivisors (𝓞 K)) (P := K) a]
          rw [FractionalIdeal.count_coe K p ha_span0]
          have hz : (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span ({a} : Set (𝓞 K)))).factors = 0 := by
            by_contra hne
            exact hpa ((Associates.count_ne_zero_iff_dvd ha_span0 p.irreducible).mp hne)
          rw [hz]
          simp
        have hαnn : 0 ≤ FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) := by
          rw [← FractionalIdeal.coeIdeal_span_singleton (S := nonZeroDivisors (𝓞 K)) (P := K) y]
          exact FractionalIdeal.count_coe_nonneg K p _
        have hAnn : 0 ≤ FractionalIdeal.count K p (((A : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :=
          FractionalIdeal.count_coe_nonneg K p A
        rw [hcountJ p, hda, sub_zero]
        linarith
  -- 取整理想 `b`
  let b : Ideal (𝓞 K) := idealOfLeOne hle
  have hbcoe : ((b : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :=
    coe_idealOfLeOne hle
  have hb0 : b ≠ 0 := by
    intro hb
    apply hprod0
    rw [← hbcoe, hb]
    rfl
  have hbbot : b ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using hb0
  have hcopb : IsCoprimeTo K q (unitToFrac b hb0) := by
    intro p hp
    rw [unitToFrac_eq, hbcoe,
      FractionalIdeal.count_mul K p (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα0) hJne,
      count_spanSingleton_eq_zero_of_isOneMod q hα0 hIsOne p hp, hJmem p hp, add_zero]
  refine ⟨b, hbbot, ?_, ?_⟩
  · simpa [unitToFrac_eq] using hcopb
  · rw [classOfIdealStd_eq_some q b hb0 hcopb]
    rw [rayClassOfIdealStd_eq_mk_of_isOneMod q b hb0 hcopb J α hα0 hIsOne hbcoe, hJ]


/-! ## 六、`ClassRepGap` 已证 ⟹ 逐类计数误差（共同主项）

逐类代表 `𝔟` 的常数各不同，但射线类群**有限**，取有限和再 `+1` 就得到统一常数
`K₀`。几何那一块已由 `MCAlphaSetDiscGap_holds` 补上，所以只剩 `ClassRepGap`。 -/

/-- **两缺口 ⟹ 逐类计数误差**。

结论里的 `c = moduleEMainCoeff q` 与类 `C` **无关**，这是
`tendsto_Pchi_std_of_classCount_bound` 的关键前提。 -/
theorem classCountStd_bound [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (C : rayClassGroupStd K q) (N : ℕ), 1 ≤ N →
      ‖(classCountStd K q C N : ℂ) - (moduleEMainCoeff (K := K) q : ℂ) * (N : ℂ)‖
        ≤ K₀ * (Real.sqrt ((N : ℝ) / (Ideal.absNorm q : ℝ)) + 1) := by
  classical
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  -- 每个类的非零互素整理想代表
  let rep : rayClassGroupStd K q → Ideal (𝓞 K) := fun C => (ClassRepGap_holds q hq C).choose
  have hrep_spec : ∀ C : rayClassGroupStd K q,
      rep C ≠ ⊥ ∧ IsCoprimeTo K q ((rep C : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ∧ classOfIdealStd K q (rep C) = some C :=
    fun C => (ClassRepGap_holds q hq C).choose_spec
  -- 每类的几何常数（来自平移圆盘计数的论文形状，常数只依赖 K 但这里无妨逐类取）
  let Cf : rayClassGroupStd K q → ℝ := fun C =>
    (shifted_rayLattice_count_paper_shape (K := K) hfin q (rep C) hq
      (hrep_spec C).1).choose
  have hCfpos : ∀ C : rayClassGroupStd K q, 0 < Cf C := fun C =>
    (shifted_rayLattice_count_paper_shape (K := K) hfin q (rep C) hq
      (hrep_spec C).1).choose_spec.1
  have hCfbound : ∀ (C : rayClassGroupStd K q) (x : ℝ), 1 ≤ x →
      |({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q (rep C) hq
            (hrep_spec C).1) ∧
          ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm (rep C) : ℝ))}.ncard : ℝ) -
        2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| ≤
        Cf C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := fun C =>
    (shifted_rayLattice_count_paper_shape (K := K) hfin q (rep C) hq
      (hrep_spec C).1).choose_spec.2
  -- 统一常数
  refine ⟨(∑ C : rayClassGroupStd K q, Cf C) + 1, ?_, ?_⟩
  · have hnn : 0 ≤ ∑ C : rayClassGroupStd K q, Cf C :=
      Finset.sum_nonneg (fun C _ => (hCfpos C).le)
    linarith
  intro C N hN
  -- `MCAlphaSet` 的圆盘计数误差：`|#α − 面积/协体积| ≤ (Cf+1)·(√+1)`
  have hgeom : ∀ x : ℝ, 1 ≤ x →
      |(Nat.card (MCAlphaSet q (rep C) (hrep_spec C).1 x) : ℝ) -
        2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| ≤
        (Cf C + 1) * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
    intro x hx
    have hdiscC := MCAlphaSetDiscGap_holds (K := K) hfin q (rep C) hq (hrep_spec C).1
      (isCoprime_of_isCoprimeTo q (rep C) (hrep_spec C).1 (hrep_spec C).2.1) x hx
    have hlatC := hCfbound C x hx
    have ht : (1 : ℝ) ≤ Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1 := by
      have := Real.sqrt_nonneg (x / (Ideal.absNorm q : ℝ))
      linarith
    calc |(Nat.card (MCAlphaSet q (rep C) (hrep_spec C).1 x) : ℝ) -
          2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))|
        = |((Nat.card (MCAlphaSet q (rep C) (hrep_spec C).1 x) : ℝ) -
            ({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q (rep C) hq
                (hrep_spec C).1) ∧
              ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm (rep C) : ℝ))}.ncard : ℝ)) +
            (({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q (rep C) hq
                (hrep_spec C).1) ∧
              ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm (rep C) : ℝ))}.ncard : ℝ) -
              2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ)))| := by
          ring_nf
      _ ≤ |(Nat.card (MCAlphaSet q (rep C) (hrep_spec C).1 x) : ℝ) -
            ({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q (rep C) hq
                (hrep_spec C).1) ∧
              ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm (rep C) : ℝ))}.ncard : ℝ)| +
            |({y : ℂ | y ∈ idealLatticeComplex (K := K) hfin (rayLattice q (rep C) hq
                (hrep_spec C).1) ∧
              ‖(1 : ℂ) + y‖ ≤ Real.sqrt (x / (Ideal.absNorm (rep C) : ℝ))}.ncard : ℝ) -
              2 * Real.pi * x / (Real.sqrt |(discr K : ℝ)| * (Ideal.absNorm q : ℝ))| :=
           abs_add_le _ _
      _ ≤ 1 + Cf C * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) :=
          add_le_add hdiscC hlatC
      _ ≤ (Cf C + 1) * (Real.sqrt (x / (Ideal.absNorm q : ℝ)) + 1) := by
          nlinarith [ht]
  -- 引理 2.1 的逐类误差
  have hpw := pointwise_std_of_geom_count (K := K) hfin q (rep C) hq (hrep_spec C).1
    (Cf C + 1) hgeom (N : ℝ) (by exact_mod_cast hN)
  -- `classCountStd = MC`
  have hcopT : IsCoprimeTo K q (unitToFrac (rep C) (hrep_spec C).1) := by
    rw [unitToFrac_eq]
    exact (hrep_spec C).2.1
  have hEq := classCountStd_eq_MC_of_classOfIdealStd_eq_some q (rep C) (hrep_spec C).1
    hcopT (hrep_spec C).2.2 N
  -- 把复数范数换成实绝对值
  rw [hEq, ← Complex.ofReal_natCast (MC q (rayClassOfIdeal K q (rep C)) (N : ℝ)),
    ← Complex.ofReal_natCast N, norm_ofRealNatCast_sub_mul]
  -- 统一常数控制逐类常数
  have hsingle : Cf C ≤ ∑ D : rayClassGroupStd K q, Cf D :=
    Finset.single_le_sum (f := Cf) (fun D _ => (hCfpos D).le) (Finset.mem_univ C)
  have hKmono : Cf C + 1 ≤ (∑ D : rayClassGroupStd K q, Cf D) + 1 := by linarith
  calc |(MC q (rayClassOfIdeal K q (rep C)) (N : ℝ) : ℝ) -
        moduleEMainCoeff (K := K) q * (N : ℝ)|
      ≤ (Cf C + 1) * (Real.sqrt ((N : ℝ) / (Ideal.absNorm q : ℝ)) + 1) := hpw
    _ ≤ ((∑ D : rayClassGroupStd K q, Cf D) + 1) *
          (Real.sqrt ((N : ℝ) / (Ideal.absNorm q : ℝ)) + 1) := by
        apply mul_le_mul_of_nonneg_right hKmono
        have := Real.sqrt_nonneg ((N : ℝ) / (Ideal.absNorm q : ℝ))
        linarith

/-! ## 七、模块 E（无条件）

拼接：`ClassRepGap_holds` + `MCAlphaSetDiscGap_holds` ⟹ 逐类计数误差 ⟹ `tendsto_Pchi_std_of_classCount_bound`。 -/


/-- **模块 E（无条件）**：非主射线类特征的 `P_χ` 收敛。 -/
theorem tendsto_Pchi_std_uncond [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (χ : RayCharStd K q) (hχ : χ ≠ 1) :
    ∃ L : ℂ, Tendsto (fun T : ℕ => Pchi K (pinnedWStd K q χ) T) atTop (nhds L) := by
  obtain ⟨K₀, hK₀, hcount⟩ := classCountStd_bound (K := K) hfin q hq
  have hQ : (0 : ℝ) < (Ideal.absNorm q : ℝ) := by
    have hne : Ideal.absNorm q ≠ 0 := fun h0 => hq (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero hne
  exact tendsto_Pchi_std_of_classCount_bound K q hq χ hχ
    (moduleEMainCoeff (K := K) q) K₀ (Ideal.absNorm q : ℝ) hK₀ hQ hcount

/-- **模块 E 的缺口关闭**：`FinalEstimates.ModuleEGap K` 无条件成立。 -/
theorem moduleEGap [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) : ModuleEGap K :=
  (moduleEGap_iff_exists (K := K)).mpr
    (fun q hq χ hχ => tendsto_Pchi_std_uncond (K := K) hfin q hq χ hχ)

/-! ## 八、公理检查 -/

#print axioms RayClassHeckeMoment.norm_ofRealNatCast_sub_mul
#print axioms RayClassHeckeMoment.pointwise_std_of_geom_count
#print axioms RayClassHeckeMoment.MCAlphaSetDiscGap_holds
#print axioms RayClassHeckeMoment.rayClassOfIdealStd_eq_mk_of_isOneMod
#print axioms RayClassHeckeMoment.isCoprime_of_isCoprimeTo
#print axioms RayClassHeckeMoment.ClassRepGap_holds
#print axioms RayClassHeckeMoment.classCountStd_bound
#print axioms RayClassHeckeMoment.tendsto_Pchi_std_uncond
#print axioms RayClassHeckeMoment.moduleEGap

/-!
## 九、模块 E 的无条件性

本文件的出口全部只依赖标准公理 `propext` / `Classical.choice` /
`Quot.sound`（见上）。

模块 E 的两块上游输入都已证完：

* 几何：`MCAlphaSetDiscGap_holds`（`#MCAlphaSet` 与平移圆盘格点数差 ≤ 1）；
* 代表：`ClassRepGap_holds`（每类有非零、与 `𝔮` 互素的整理想代表）。

于是 `tendsto_Pchi_std_uncond` 与 `FinalEstimates.ModuleEGap K` 都无条件成立。
-/

end RayClassHeckeMoment
