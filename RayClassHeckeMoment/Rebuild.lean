import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic
import RayClassHeckeMoment.ACharIBounds
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.CardDual
import RayClassHeckeMoment.FinalAssembly
import RayClassHeckeMoment.Geometry
import RayClassHeckeMoment.Hest
import RayClassHeckeMoment.IBound
import RayClassHeckeMoment.Integral
import RayClassHeckeMoment.Lemma21Gp
import RayClassHeckeMoment.Measure
import RayClassHeckeMoment.MixedSpaceComplex
import RayClassHeckeMoment.RayClassCorrect
import RayClassHeckeMoment.Truncation

/-! # `Rebuild`：射线类数公式、特征群的标准定义与定理 1.1 的组装 -/

open Ideal NumberField
open scoped BigOperators ComplexConjugate


/-
# 射线类数公式 `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`

论文第 107–112 行的射线类数公式：

```
h_𝔮 = h_K · φ_K(𝔮) · w_𝔮 / w_K
```

本文件把它做成 Lean 定理 `card_rayClassGroupStd_of_hyp`（在两条显式代数前提下，见下）。

## 记号与路线

* `K^S = KS K q`：在 `𝔭 ∣ q` 处赋值为 `1` 的 `α ∈ K^×`；
* `U_𝔮 = Uq K q`：满足 `α ≡ 1 (mod q)` 的 `α ∈ K^×`（`IsOneMod`）；
* `E = unitsInK K`：整体单位 `𝒪_K^×` 在 `K^×` 里的像；
* `I(𝔮) = Ifrac K q`：与 `q` 互素的分式理想；`P_𝔮 = Pq K q`；
* `Cl_𝔮 = rayClassGroupStd K q = I(𝔮)/P_𝔮`。

整体图景是一条正合列

```
0 → K^S/(U_𝔮·E) → I(𝔮)/P_𝔮 → Cl_K → 0
```

中间的核是「主理想部分」，右边是普通理想类群。于是

```
h_𝔮 = h_K · |K^S/(U_𝔮·E)|
    = h_K · |K^S/U_𝔮| / |E/(U_𝔮 ∩ E)|
    = h_K · φ_K(𝔮) · w_𝔮 / w_K
```

最后一步用 `|K^S/U_𝔮| = φ_K(𝔮)`（约化映射 `K^S → (𝒪_K/q)^×` 是同构）、
`|U_𝔮 ∩ E| = w_𝔮`（`wq` 的定义）与 `|E| = w_K = NumberField.Units.torsionOrder`（虚二次域）。

## 本文件证明了什么

没有 `sorry`、没有 `admit`、没有自定义公理（见文末 `#print axioms`）。

| 名字 | 内容 |
|---|---|
| `principalUnit_eq_iff_div_mem_unitsInK` | `(α) = (β) ↔ α/β ∈ 𝒪_K^×` |
| `KSToIfrac_mem_Pq_iff` | `(α) ∈ P_𝔮 ↔ α ∈ U_𝔮 ⊔ 𝒪_K^×` |
| `KSToStd_ker` | `KSToStd α = 1 ↔ α ∈ U_𝔮 ⊔ 𝒪_K^×`（在 `K^S` 内） |
| `kerEquivStd` | `K^S/(U_𝔮·𝒪_K^×) ≃* ker(Cl_𝔮 → Cl_K)`（**缺口第一步 / 第二同构定理**） |
| `natCard_ks_quot_mul_card_inf` | `‖K^S/U_𝔮‖·‖U_𝔮∩𝒪_K^×‖ = ‖ker(Cl_𝔮→Cl_K)‖·‖𝒪_K^×‖` |
| `natCard_unitsInK_eq_torsionOrder` | 虚二次域：`‖𝒪_K^×‖ = NumberField.Units.torsionOrder K` |
| `natCard_rayClassGroupStd_eq_classNumber_mul_ker` | `‖Cl_𝔮‖ = h_K · ‖ker(Cl_𝔮→Cl_K)‖`（要满射） |
| `card_rayClassGroupStd_of_hyp` | **在两条显式前提下证明完整的基数公式** |

这两条前提连同完整的基数公式，在下面的「射线类数公式两条前提的证明」一节中给出证明。
-/



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
/-- `unitsInKHom` 就是 `algebraMap` 在单位群上的诱导映射（按定义）。 -/
theorem unitsInKHom_apply (z : (𝓞 K)ˣ) :
    unitsInKHom (K := K) z = Units.map (algebraMap (𝓞 K) K).toMonoidHom z := rfl

omit [NumberField K] in
/-- `unitsInKHom z` 作为 `K` 的元素就是 `algebraMap z`。 -/
@[simp]
theorem unitsInKHom_coe (z : (𝓞 K)ˣ) :
    ((unitsInKHom (K := K) z : Kˣ) : K) = algebraMap (𝓞 K) K (z : 𝓞 K) := rfl

omit [NumberField K] in
/-- `unitsInKHom` 把逆送到逆。 -/
theorem unitsInKHom_inv (z : (𝓞 K)ˣ) :
    unitsInKHom (K := K) z⁻¹ = (unitsInKHom (K := K) z)⁻¹ :=
  map_inv (unitsInKHom (K := K)) z

omit [NumberField K] in
/-- `unitsInKHom z` 作为 `K` 的元素就是 `algebraMap z`。 -/
theorem unitsInKHom_inv_coe (z : (𝓞 K)ˣ) :
    ((unitsInKHom (K := K) z⁻¹ : Kˣ) : K) = ((unitsInKHom (K := K) z : Kˣ) : K)⁻¹ := by
  rw [unitsInKHom_inv, Units.val_inv_eq_inv_val]

/-! ## 一、主理想相等等价于相差一个整体单位 -/

/-- 分式理想的 span 与主分式理想单位的关系：`(α) = (β)` 当且仅当 `α/β` 是整体单位。

证明用 `FractionalIdeal.spanSingleton_eq_spanSingleton`：两个单生成分式理想相等
当且仅当生成元相差一个 `𝒪_K` 的单位。 -/
theorem principalUnit_eq_iff_div_mem_unitsInK (α β : Kˣ) :
    principalUnit K α = principalUnit K β ↔ α / β ∈ unitsInK K := by
  constructor
  · intro h
    -- 先转成分式理想的等式
    have hval : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (α : K)
        = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (β : K) := by
      have h2 : ((principalUnit K α : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
          = ((principalUnit K β : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by rw [h]
      simpa [principalUnit] using h2
    rw [FractionalIdeal.spanSingleton_eq_spanSingleton] at hval
    obtain ⟨z, hz⟩ := hval
    -- `z • α = β`，于是 `α/β = z⁻¹`
    refine Subgroup.mem_map.mpr ⟨z⁻¹, Subgroup.mem_top z⁻¹, ?_⟩
    have key : (β : K) = ((unitsInKHom (K := K) z : Kˣ) : K) * (α : K) := by
      simpa only [Units.smul_def, Algebra.smul_def, unitsInKHom_coe] using hz.symm
    have ha0 : algebraMap (𝓞 K) K (z : 𝓞 K) ≠ 0 := by
      rw [← unitsInKHom_coe]
      exact Units.ne_zero _
    apply Units.ext
    change ((unitsInKHom (K := K) z⁻¹ : Kˣ) : K) = ((α / β : Kˣ) : K)
    rw [unitsInKHom_inv_coe, Units.val_div_eq_div_val, eq_div_iff β.ne_zero]
    rw [key, unitsInKHom_coe]
    -- 目标：`(algebraMap z)⁻¹ * (algebraMap z * ↑α) = ↑α`
    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  · intro h
    obtain ⟨z, -, hz⟩ := Subgroup.mem_map.mp h
    -- `α = z • β`
    have key : (α : K) = ((unitsInKHom (K := K) z : Kˣ) : K) * (β : K) := by
      have h2 : ((unitsInKHom (K := K) z : Kˣ) : K) = (α : K) / (β : K) := by
        have := congrArg Units.val hz
        simpa only [Units.val_div_eq_div_val] using this
      rw [h2]
      exact (div_mul_cancel₀ (α : K) β.ne_zero).symm
    apply Units.ext
    show FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (α : K)
        = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (β : K)
    rw [key, unitsInKHom_coe, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      spanSingleton_algebraMap_unit, one_mul]

/-! ## 二、`KSToStd` 的核 -/

/-- `α ∈ K^S` 的主理想 `(α)` 落在 `P_𝔮` 里，当且仅当 `α ∈ U_𝔮 · 𝒪_K^×`。

左端是「`α` 在 `Cl_𝔮` 中的类平凡」，右端是「`α` 与某个 `≡ 1 (mod 𝔮)` 的元素只差
一个整体单位」。这正是第二同构定理里核的那一步。 -/
theorem KSToIfrac_mem_Pq_iff (q : Ideal (𝓞 K)) (α : Kˣ) :
    principalUnit K α ∈ Pq K q ↔ α ∈ Uq K q ⊔ unitsInK K := by
  constructor
  · intro h
    obtain ⟨β, hβ, hβα⟩ := Subgroup.mem_map.mp h
    -- `principalUnit β = principalUnit α`，故 `α/β` 是整体单位
    have hdiv : α / β ∈ unitsInK K := (principalUnit_eq_iff_div_mem_unitsInK K α β).mp hβα.symm
    obtain ⟨z, -, hz⟩ := Subgroup.mem_map.mp hdiv
    -- `α = β * z`
    have hzmem : unitsInKHom (K := K) z ∈ unitsInK K := by
      rw [unitsInK_eq_range]
      exact MonoidHom.mem_range.mpr ⟨z, rfl⟩
    refine Subgroup.mem_sup.mpr ⟨β, hβ, unitsInKHom (K := K) z, hzmem, ?_⟩
    have key : (α : K) = (β : K) * ((unitsInKHom (K := K) z : Kˣ) : K) := by
      have h2 : ((unitsInKHom (K := K) z : Kˣ) : K) = (α : K) / (β : K) := by
        have := congrArg Units.val hz
        simpa only [Units.val_div_eq_div_val] using this
      rw [h2]
      field_simp
    apply Units.ext
    rw [Units.val_mul, key]
  · intro h
    obtain ⟨β, hβ, z, hzmem, hz⟩ := Subgroup.mem_sup.mp h
    -- `α = β * z`，于是 `(α) = (β)`，而 `(β) ∈ P_𝔮`
    have hpz : principalUnit K z = 1 := by
      apply Units.ext
      show FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) ((z : Kˣ) : K) = 1
      obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp (unitsInK_eq_range (K := K) ▸ hzmem)
      rw [← hw, unitsInKHom_coe]
      exact spanSingleton_algebraMap_unit w
    have hmem : principalUnit K α = principalUnit K β :=
      calc principalUnit K α = principalUnit K (β * z) := by rw [hz]
        _ = principalUnit K β * principalUnit K z := map_mul _ _ _
        _ = principalUnit K β * 1 := by rw [hpz]
        _ = principalUnit K β := mul_one _
    rw [hmem]
    exact Subgroup.mem_map.mpr ⟨β, hβ, rfl⟩

/-! ## 三、`K^S` 一侧的三个子群与 `KSToStd` 的核 -/

/-- `U_𝔮` 截到 `K^S` 里。 -/
noncomputable abbrev UqSub (q : Ideal (𝓞 K)) : Subgroup ↥(KS K q) :=
  (Uq K q).subgroupOf (KS K q)

/-- 整体单位 `𝒪_K^×` 截到 `K^S` 里。 -/
noncomputable abbrev ESub (q : Ideal (𝓞 K)) : Subgroup ↥(KS K q) :=
  (unitsInK K).subgroupOf (KS K q)

/-- `U_𝔮 · 𝒪_K^×` 截到 `K^S` 里：这就是 `KSToStd` 的核。 -/
noncomputable abbrev TPq (q : Ideal (𝓞 K)) : Subgroup ↥(KS K q) :=
  (Uq K q ⊔ unitsInK K).subgroupOf (KS K q)

/-- `KSToStd` 的核是 `U_𝔮 · 𝒪_K^×`（在 `K^S` 内）。 -/
theorem KSToStd_ker (q : Ideal (𝓞 K)) (α : ↥(KS K q)) :
    KSToStd K q α = 1 ↔ (α : Kˣ) ∈ Uq K q ⊔ unitsInK K := by
  have h := QuotientGroup.eq_one_iff (N := (Pq K q).subgroupOf (Ifrac K q)) (KSToIfrac K q α)
  rw [Subgroup.mem_subgroupOf] at h
  exact h.trans (KSToIfrac_mem_Pq_iff K q (α : Kˣ))

/-- `TPq` 等于 `UqSub ⊔ ESub`。 -/
theorem TPq_eq_sup (q : Ideal (𝓞 K)) :
    TPq K q = UqSub K q ⊔ ESub K q := by
  unfold TPq UqSub ESub
  exact Subgroup.subgroupOf_sup (Uq_le_KS K q) (unitsInK_le_KS K q)

/-- `UqSub ⊓ ESub` 就是 `U_𝔮 ∩ 𝒪_K^×` 截到 `K^S` 里。 -/
theorem UqSub_inf_ESub (q : Ideal (𝓞 K)) :
    UqSub K q ⊓ ESub K q
      = (Uq K q ⊓ unitsInK K).subgroupOf (KS K q) := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, UqSub, ESub]

/-- `UqSub ≤ TPq`。 -/
theorem UqSub_le_TPq (q : Ideal (𝓞 K)) : UqSub K q ≤ TPq K q := by
  rw [TPq_eq_sup]
  exact le_sup_left

/-! ## 四、核与 `K^S/(U_𝔮·𝒪_K^×)` 同构（缺口第一步） -/

/-- `KSToKer` 的核正是 `TPq = U_𝔮·𝒪_K^×`。 -/
theorem KSToKer_ker (q : Ideal (𝓞 K)) : (KSToKer K q).ker = TPq K q := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have h3 : ((KSToKer K q x : ↥(toClassGroupStd K q).ker) : rayClassGroupStd K q) = 1 := by
      rw [hx]
      rfl
    have h2 : KSToStd K q x = 1 := by
      simpa [KSToKer, MonoidHom.codRestrict_apply] using h3
    exact (KSToStd_ker K q x).mp h2
  · intro hx
    apply Subtype.ext
    show KSToStd K q x = 1
    exact (KSToStd_ker K q x).mpr hx

/-- `KSToKer : K^S →* ker(Cl_𝔮 → Cl_K)` 是满射。 -/
theorem KSToKer_surjective (q : Ideal (𝓞 K)) :
    Function.Surjective (KSToKer K q) := by
  intro y
  obtain ⟨z, hz⟩ := KSQuotToKer_surjective K q y
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨w, ?_⟩
  rw [← hz, KSQuotToKer, QuotientGroup.lift_mk]

/-- **缺口第一步**：`K^S/(U_𝔮·𝒪_K^×) ≃* ker(Cl_𝔮 → Cl_K)`。

这是整体正合列中间的核：`Cl_𝔮` 的「主理想部分」。 -/
noncomputable def kerEquivStd (q : Ideal (𝓞 K)) :
    (↥(KS K q) ⧸ TPq K q) ≃* ↥(toClassGroupStd K q).ker :=
  (QuotientGroup.quotientMulEquivOfEq (KSToKer_ker K q).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (KSToKer K q) (KSToKer_surjective K q))

/-! ## 五、基数分解 -/

/-- `ESub` 的基数等于 `|𝒪_K^×|`。 -/
theorem natCard_ESub (q : Ideal (𝓞 K)) :
    Nat.card ↥(ESub K q) = Nat.card ↥(unitsInK K) :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe (unitsInK_le_KS K q))

/-- `|UqSub ⊓ ESub| = w_𝔮`。 -/
theorem natCard_UqSub_inf_ESub (q : Ideal (𝓞 K)) :
    Nat.card ↥(UqSub K q ⊓ ESub K q) = wq K q := by
  have hle : Uq K q ⊓ unitsInK K ≤ KS K q :=
    le_trans inf_le_left (Uq_le_KS K q)
  show Nat.card ↥(UqSub K q ⊓ ESub K q) = Nat.card ↥(Uq K q ⊓ unitsInK K)
  rw [UqSub_inf_ESub]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle)

/-- `(UqSub ⊓ ESub)` 截到 `ESub` 里，基数不变。 -/
theorem natCard_UqSub_inf_ESub_subgroupOf (q : Ideal (𝓞 K)) :
    Nat.card ↥((UqSub K q ⊓ ESub K q).subgroupOf (ESub K q))
      = Nat.card ↥(UqSub K q ⊓ ESub K q) :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (H := UqSub K q ⊓ ESub K q) (K := ESub K q) inf_le_right)

/-- **基数分解**：`|K^S/U_𝔮| · |U_𝔮 ∩ 𝒪_K^×| = |ker(Cl_𝔮 → Cl_K)| · |𝒪_K^×|`。

推导：`K^S/U_𝔮 ≃ K^S/(U_𝔮·E) × (U_𝔮·E)/U_𝔮`，
而第二同构定理给出 `(U_𝔮·E)/U_𝔮 ≃ E/(U_𝔮 ∩ E)`，
再用 `|E| = |E/(U_𝔮∩E)| · |U_𝔮∩E|` 消去。 -/
theorem natCard_ks_quot_mul_card_inf (q : Ideal (𝓞 K)) :
    Nat.card (↥(KS K q) ⧸ UqSub K q) * Nat.card ↥(UqSub K q ⊓ ESub K q)
      = Nat.card (↥(KS K q) ⧸ TPq K q) * Nat.card ↥(ESub K q) := by
  -- (1) `K^S/UqSub ≃ (K^S/TPq) × (TPq/UqSub)`
  have h1 : Nat.card (↥(KS K q) ⧸ UqSub K q)
      = Nat.card (↥(KS K q) ⧸ TPq K q)
        * Nat.card (TPq K q ⧸ (UqSub K q).subgroupOf (TPq K q)) := by
    rw [Nat.card_congr (Subgroup.quotientEquivProdOfLE (UqSub_le_TPq K q)), Nat.card_prod]
  -- (2) 第二同构定理：`TPq/UqSub ≃ ESub/(UqSub ∩ ESub)`
  have h2 : Nat.card (TPq K q ⧸ (UqSub K q).subgroupOf (TPq K q))
      = Nat.card (ESub K q ⧸ (UqSub K q).subgroupOf (ESub K q)) := by
    have h2a : Nat.card (TPq K q ⧸ (UqSub K q).subgroupOf (TPq K q))
        = Nat.card (↥(ESub K q ⊔ UqSub K q)
            ⧸ (UqSub K q).subgroupOf (ESub K q ⊔ UqSub K q)) :=
      Nat.card_congr (QuotientGroup.equivQuotientSubgroupOfOfEq
        (A := TPq K q) (A' := UqSub K q)
        (B := ESub K q ⊔ UqSub K q) (B' := UqSub K q) rfl
        ((TPq_eq_sup K q).trans (sup_comm (a := UqSub K q) (b := ESub K q))))
    have h2b : Nat.card (↥(ESub K q ⊔ UqSub K q)
          ⧸ (UqSub K q).subgroupOf (ESub K q ⊔ UqSub K q))
        = Nat.card (ESub K q ⧸ (UqSub K q).subgroupOf (ESub K q)) :=
      (Nat.card_congr
        (QuotientGroup.quotientInfEquivProdNormalQuotient (ESub K q) (UqSub K q))).symm
    rw [h2a, h2b]
  -- (3) `|ESub| = |ESub/(UqSub∩ESub)| · |UqSub∩ESub|`
  have h3 : Nat.card ↥(ESub K q)
      = Nat.card (ESub K q ⧸ (UqSub K q).subgroupOf (ESub K q))
        * Nat.card ↥((UqSub K q).subgroupOf (ESub K q)) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  -- (4) `(UqSub).subgroupOf ESub = (UqSub ⊓ ESub).subgroupOf ESub`
  have h4 : Nat.card ↥((UqSub K q).subgroupOf (ESub K q))
      = Nat.card ↥(UqSub K q ⊓ ESub K q) := by
    have heq : (UqSub K q).subgroupOf (ESub K q)
        = (UqSub K q ⊓ ESub K q).subgroupOf (ESub K q) := by
      ext x
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    rw [heq]
    exact natCard_UqSub_inf_ESub_subgroupOf K q
  calc Nat.card (↥(KS K q) ⧸ UqSub K q) * Nat.card ↥(UqSub K q ⊓ ESub K q)
      = (Nat.card (↥(KS K q) ⧸ TPq K q)
          * Nat.card (TPq K q ⧸ (UqSub K q).subgroupOf (TPq K q)))
            * Nat.card ↥(UqSub K q ⊓ ESub K q) := by rw [h1]
    _ = (Nat.card (↥(KS K q) ⧸ TPq K q)
          * Nat.card (ESub K q ⧸ (UqSub K q).subgroupOf (ESub K q)))
            * Nat.card ↥(UqSub K q ⊓ ESub K q) := by rw [h2]
    _ = Nat.card (↥(KS K q) ⧸ TPq K q)
          * (Nat.card (ESub K q ⧸ (UqSub K q).subgroupOf (ESub K q))
              * Nat.card ↥(UqSub K q ⊓ ESub K q)) := by rw [mul_assoc]
    _ = Nat.card (↥(KS K q) ⧸ TPq K q) * Nat.card ↥(ESub K q) := by
        rw [← h4, ← h3]

/-! ## 六、虚二次域：`|𝒪_K^×| = w_K = NumberField.Units.torsionOrder` -/

/-- **虚二次域的整体单位都是单位根**：于是 `|𝒪_K^×| = NumberField.Units.torsionOrder K`。

这里用的两个现成结果（`MCAssembly`/`Lemma21Final`）：
`finite_units_imaginaryQuadratic`（单位群有限）与
`units_mem_torsion_imaginaryQuadratic`（每个单位都是单位根）。 -/
theorem natCard_unitsInK_eq_torsionOrder [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) :
    Nat.card ↥(unitsInK K) = NumberField.Units.torsionOrder K := by
  classical
  haveI hU : Finite (𝓞 K)ˣ := finite_units_imaginaryQuadratic (K := K) hfin
  -- `unitsInK ≅ 𝒪_K^×`
  have h1 : Nat.card ↥(unitsInK K) = Nat.card (𝓞 K)ˣ := by
    rw [unitsInK_eq_range, MonoidHom.range_eq_map]
    calc Nat.card ↥(Subgroup.map (unitsInKHom (K := K)) ⊤)
        = Nat.card ↥(⊤ : Subgroup (𝓞 K)ˣ) :=
          (Nat.card_congr (Subgroup.equivMapOfInjective ⊤ (unitsInKHom (K := K))
            unitsInKHom_injective)).symm
      _ = Nat.card (𝓞 K)ˣ := Nat.card_congr (Subgroup.topEquiv (G := (𝓞 K)ˣ))
  -- 单位群 = 单位根群
  have htors : NumberField.Units.torsion K = ⊤ := by
    ext u
    exact ⟨fun _ => Subgroup.mem_top u, fun _ =>
      units_mem_torsion_imaginaryQuadratic (K := K) hfin u⟩
  have h2 : Nat.card (𝓞 K)ˣ = NumberField.Units.torsionOrder K := by
    have hEq : Nat.card (𝓞 K)ˣ = Nat.card ↥(NumberField.Units.torsion K) := by
      rw [htors]
      exact (Nat.card_congr (Subgroup.topEquiv (G := (𝓞 K)ˣ))).symm
    rw [hEq, Nat.card_eq_fintype_card]
    rfl
  rw [h1, h2]

/-! ## 七、最终组装：射线类数公式 -/

/-- **`|Cl_𝔮| = h_K · |ker(Cl_𝔮 → Cl_K)|`**（需要 `Cl_𝔮 → Cl_K` 满射）。 -/
theorem natCard_rayClassGroupStd_eq_classNumber_mul_ker
    (q : Ideal (𝓞 K)) (hsurj : Function.Surjective (toClassGroupStd K q)) :
    Nat.card (rayClassGroupStd K q)
      = classNumber K * Nat.card ↥(toClassGroupStd K q).ker := by
  classical
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (s := (toClassGroupStd K q).ker)
  rw [show Nat.card (rayClassGroupStd K q ⧸ (toClassGroupStd K q).ker)
      = Nat.card ↥(toClassGroupStd K q).range from
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (toClassGroupStd K q))] at h
  rw [MonoidHom.range_eq_top.mpr hsurj] at h
  rw [show Nat.card ↥(⊤ : Subgroup (ClassGroup (𝓞 K))) = Nat.card (ClassGroup (𝓞 K)) from
    Nat.card_congr (Subgroup.topEquiv (G := ClassGroup (𝓞 K)))] at h
  rw [h]
  congr 1
  rw [Nat.card_eq_fintype_card]
  rfl

/-- 核的基数：`|ker(Cl_𝔮 → Cl_K)| = |K^S/(U_𝔮·𝒪_K^×)|`。 -/
theorem natCard_ker_eq (q : Ideal (𝓞 K)) :
    Nat.card ↥(toClassGroupStd K q).ker
      = Nat.card (↥(KS K q) ⧸ TPq K q) :=
  (Nat.card_congr (kerEquivStd K q).toEquiv).symm

/-- **射线类数公式** `h_𝔮 = h_K·φ_K(𝔮)·w_𝔮/w_K`（论文第 107–112 行）。

两条显式前提：
* `hphi : |K^S/U_𝔮| = φ_K(𝔮)`：约化映射 `K^S → (𝒪_K/𝔮)^×` 是同构；
* `hsurj : Cl_𝔮 → Cl_K` 满射：每个理想类都有与 `𝔮` 互素的代表。

在虚二次域（`IsTotallyComplex`、`finrank = 2`）下还用了 `|𝒪_K^×| = w_K`。 -/
theorem card_rayClassGroupStd_of_hyp [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥)
    (hphi : Nat.card (↥(KS K q) ⧸ UqSub K q) = eulerPhi K q)
    (hsurj : Function.Surjective (toClassGroupStd K q)) :
    Nat.card (rayClassGroupStd K q)
      = classNumber K * eulerPhi K q * wq K q / NumberField.Units.torsionOrder K := by
  classical
  -- 核心基数等式：`φ_K(𝔮)·w_𝔮 = |K^S/(U_𝔮·O_K^×)| · w_K`
  have hcard := natCard_ks_quot_mul_card_inf K q
  rw [hphi, natCard_UqSub_inf_ESub, natCard_ESub,
    natCard_unitsInK_eq_torsionOrder K hfin] at hcard
  -- 于是 `|Cl_𝔮|·w_K = h_K·φ_K·w_𝔮`
  have key : Nat.card (rayClassGroupStd K q) * NumberField.Units.torsionOrder K
      = classNumber K * eulerPhi K q * wq K q := by
    rw [natCard_rayClassGroupStd_eq_classNumber_mul_ker K q hsurj, natCard_ker_eq,
      mul_assoc, hcard.symm, ← mul_assoc]
  -- 约去 `w_K`
  have hτ : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos K
  calc Nat.card (rayClassGroupStd K q)
      = Nat.card (rayClassGroupStd K q) * NumberField.Units.torsionOrder K
          / NumberField.Units.torsionOrder K := by
        rw [Nat.mul_comm (Nat.card (rayClassGroupStd K q)),
          Nat.mul_div_right (Nat.card (rayClassGroupStd K q)) hτ]
    _ = classNumber K * eulerPhi K q * wq K q / NumberField.Units.torsionOrder K := by
        rw [key]

end RayClassHeckeMoment

/-! ## 公理检查 -/

#print axioms RayClassHeckeMoment.principalUnit_eq_iff_div_mem_unitsInK
#print axioms RayClassHeckeMoment.KSToStd_ker
#print axioms RayClassHeckeMoment.kerEquivStd
#print axioms RayClassHeckeMoment.natCard_ks_quot_mul_card_inf
#print axioms RayClassHeckeMoment.natCard_unitsInK_eq_torsionOrder
#print axioms RayClassHeckeMoment.card_rayClassGroupStd_of_hyp

/-
# 射线类数公式两条前提的证明

`card_rayClassGroupStd_of_hyp` 把两条代数事实作为显式前提：

* `hphi : Nat.card (↥(KS K q) ⧸ UqSub K q) = eulerPhi K q`，
* `hsurj : Function.Surjective (toClassGroupStd K q)`。

下面把这两条前提分别证成独立的定理：

* `toClassGroupStd_surjective`：`q ≠ 0` 时 `Cl_𝔮 → Cl_K` 是满射，
  即每个理想类都有与 `𝔮` 互素的代表；
* `card_KS_quot_UqSub_eq_eulerPhi`：`|K^S/U_𝔮| = φ_K(𝔮)`，
  即约化映射给出同构 `K^S/U_𝔮 ≅ (𝒪_K/𝔮)^×`。

两个定理的结论分别与 `hsurj`、`hphi` 的定义完全一致
（`UqSub` 是 `(Uq K q).subgroupOf (KS K q)` 的缩写），可直接代入。

## 证明梗概

**前提 2（`hsurj`）**：给定理想类 `x`，取非零整理想 `I` 使 `ClassGroup.mk0 I = x`，
记 `n_𝔭 = v_𝔭(I)`。用 Dedekind 域的中国剩余定理
（`IsDedekindDomain.exists_forall_sub_mem_ideal`）造 `0 ≠ a ∈ 𝓞_K`，使
`a ∈ 𝔭^{n_𝔭} \ 𝔭^{n_𝔭+1}` 对每个 `𝔭 ∣ 𝔮` 成立；于是主理想 `(a)`
在这每个 `𝔭` 处的赋值恰为 `n_𝔭`。取 `α = a⁻¹`，则 `(α)·I` 与 `𝔮` 互素，
而它与 `I` 只差一个主理想，故类群部分仍是 `x`。

**前提 1（`hphi`）**：对每个 `𝔭 ∣ 𝔮`，把 `α ∈ K^S` 写成 `n/d`（`d ∉ 𝔭`），
取 `mk n · (mk d)⁻¹ ∈ (𝒪_K/𝔭^{n_𝔭})^×`。这一步与表示的选取无关
（`redUnitAt_eq_of_repr`）。全体 `𝔭` 合起来得到同态
`K^S → ∏_{𝔭∣𝔮} (𝒪_K/𝔭^{n_𝔭})^×`，其核恰是 `U_𝔮`（`redProd_ker`），
且满射（`redProd_surjective`，用中国剩余定理提升），故
`K^S/U_𝔮 ≃* ∏_{𝔭∣𝔮} (𝒪_K/𝔭^{n_𝔭})^×`。再用 CRT 环同构
`𝒪_K/𝔮 ≅ ∏_{𝔭∣𝔮} 𝒪_K/𝔭^{n_𝔭}`（`IsDedekindDomain.quotientEquivPiFactors`）
比较单位群基数即得。

没有 `sorry`、没有 `admit`、没有自定义公理（见文末 `#print axioms`）。
-/



namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]


variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、主理想在单个素理想处的赋值指数 -/

/-- **主分式理想 `(a)` 在 `𝔭` 处的赋值就是 `a` 的 `𝔭`-进指数**。

若 `a ∈ 𝔭ⁿ` 但 `a ∉ 𝔭ⁿ⁺¹`，则 `(a)` 在 `𝔭` 处的 `FractionalIdeal.count` 恰为 `n`。

证明分两步：`count` 对整理想的强制转换等于 `Associates` 因子计数
（`FractionalIdeal.count_coe`），而后者由正规因子计数给出
（`Ideal.count_associates_factors_eq` + `Ideal.count_normalizedFactors_eq`），
再对齐 `span {a}` 与 `𝔭` 的幂的包含关系即可。 -/
theorem count_principalUnit_eq_of_mem_pow_notMem_pow_succ
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (u : Kˣ)
    (hu : (u : K) = algebraMap (𝓞 K) K a) (n : ℕ)
    (hmem : a ∈ p.asIdeal ^ n) (hnot : a ∉ p.asIdeal ^ (n + 1)) :
    FractionalIdeal.count K p
      ((principalUnit K u : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = (n : ℤ) := by
  classical
  have ha0 : a ≠ 0 := by
    intro h
    exact hnot (h ▸ Submodule.zero_mem (p.asIdeal ^ (n + 1)))
  have hspan : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact ha0
  -- 主分式理想的强制转换就是 `(a)` 的强制转换
  have hcoe : ((principalUnit K u : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
      = ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    show FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (u : K) = _
    rw [hu]
  rw [hcoe, FractionalIdeal.count_coe K p hspan]
  -- `Associates` 因子计数 = 正规因子计数
  rw [Ideal.count_associates_factors_eq hspan p.isPrime p.ne_bot]
  -- 正规因子计数由 `a ∈ 𝔭ⁿ \ 𝔭ⁿ⁺¹` 决定
  haveI : p.asIdeal.IsPrime := p.isPrime
  rw [Ideal.count_normalizedFactors_eq
    ((Ideal.span_singleton_le_iff_mem (p.asIdeal ^ n)).mpr hmem)
    (fun h => hnot ((Ideal.span_singleton_le_iff_mem (p.asIdeal ^ (n + 1))).mp h))]

/-! ## 二、用中国剩余定理一次调好所有 `𝔭 ∣ 𝔮` 处的赋值 -/

/-- **赋值可调引理**：给定非零理想 `q` 与任意指数函数 `n`，存在 `0 ≠ a ∈ 𝓞_K`，
使其在每个 `𝔭 ∣ q` 处的指数恰为 `n 𝔭`（即 `a ∈ 𝔭^{n 𝔭} \ 𝔭^{n 𝔭 + 1}`）。

做法：对每个 `𝔭 ∣ q` 取 `c_𝔭 ∈ 𝔭^{n 𝔭} \ 𝔭^{n 𝔭 + 1}`，再用 Dedekind 域的
中国剩余定理（`IsDedekindDomain.exists_forall_sub_mem_ideal`）找 `a` 满足
`a - c_𝔭 ∈ 𝔭^{n 𝔭 + 1}`。 -/
theorem exists_element_pow_notMem (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (n : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      p.asIdeal ∣ q → a ∈ p.asIdeal ^ n p ∧ a ∉ p.asIdeal ^ (n p + 1) := by
  classical
  by_cases hS : ∃ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p.asIdeal ∣ q
  · -- 有素因子：用中国剩余定理
    obtain ⟨p₀, hp₀⟩ := hS
    have hq0 : q ≠ 0 := by simpa [Ideal.zero_eq_bot] using hq
    haveI hfin : Fintype {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q} :=
      (Ideal.finite_factors (R := 𝓞 K) (I := q) hq0).fintype
    -- 每个素理想处的标定元
    have hc : ∀ i : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q},
        ∃ x : 𝓞 K, x ∈ i.1.asIdeal ^ n i.1 ∧ x ∉ i.1.asIdeal ^ (n i.1 + 1) :=
      fun i => Ideal.exists_mem_pow_notMem_pow_succ i.1.asIdeal i.1.ne_bot
        i.1.isPrime.ne_top (n i.1)
    let c : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q} → 𝓞 K :=
      fun i => Classical.choose (hc i)
    have hc_mem : ∀ i, c i ∈ i.1.asIdeal ^ n i.1 :=
      fun i => (Classical.choose_spec (hc i)).1
    have hc_not : ∀ i, c i ∉ i.1.asIdeal ^ (n i.1 + 1) :=
      fun i => (Classical.choose_spec (hc i)).2
    -- 中国剩余定理
    obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
      (s := (Finset.univ : Finset {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q}))
      (fun i => i.1.asIdeal) (fun i => n i.1 + 1)
      (by intro i _; exact i.1.prime)
      (by
        intro i _ j _ hij h
        exact hij (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
      (fun i => c i.1)
    have ha_prop : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p.asIdeal ∣ q →
        a ∈ p.asIdeal ^ n p ∧ a ∉ p.asIdeal ^ (n p + 1) := by
      intro p hp
      let i : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p.asIdeal ∣ q} := ⟨p, hp⟩
      have hsub : a - c i ∈ p.asIdeal ^ (n p + 1) := ha i (Finset.mem_univ i)
      constructor
      · -- `a = c i + (a - c i)`，两项都在 `𝔭^{n p}` 中
        have hle : p.asIdeal ^ (n p + 1) ≤ p.asIdeal ^ n p :=
          pow_le_pow_right (Nat.le_succ (n p))
        have h1 : c i ∈ p.asIdeal ^ n p := hc_mem i
        have h2 : a - c i ∈ p.asIdeal ^ n p := hle hsub
        have hkey : a = c i + (a - c i) := by ring
        rw [hkey]
        exact Ideal.add_mem _ h1 h2
      · -- 若 `a ∈ 𝔭^{n p + 1}`，则 `c i = a - (a - c i)` 也在其中，矛盾
        intro hmem
        apply hc_not i
        have hkey : c i = a - (a - c i) := by ring
        rw [hkey]
        exact Ideal.sub_mem _ hmem hsub
    refine ⟨a, ?_, ?_⟩
    · intro ha0
      obtain ⟨-, hnot⟩ := ha_prop p₀ hp₀
      exact hnot (ha0 ▸ Submodule.zero_mem (p₀.asIdeal ^ (n p₀ + 1)))
    · intro p hp
      exact ha_prop p hp
  · -- 没有素因子（`q` 的素因子集为空）：约束为空，取 `a = 1`
    exact ⟨1, one_ne_zero, fun p hp => absurd ⟨p, hp⟩ hS⟩

/-! ## 三、前提 2：`Cl_𝔮 → Cl_K` 满射 -/

/-- **前提 2**：`𝔮 ≠ 0` 时，`toClassGroupStd : Cl_𝔮 → Cl_K` 满射。

即「每个理想类都有与 `𝔮` 互素的代表」。 -/
theorem toClassGroupStd_surjective (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Function.Surjective (toClassGroupStd K q) := by
  classical
  intro x
  -- 取非零整理想代表 `I`
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective x
  let J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := FractionalIdeal.mk0 K I
  -- 指数函数 `n 𝔭 = v_𝔭(I)`（自然数）
  set n : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ := fun p =>
    (FractionalIdeal.count K p (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)).toNat with hn_def
  have hn_cast : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (n p : ℤ) = FractionalIdeal.count K p (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    intro p
    refine Int.toNat_of_nonneg ?_
    rw [show (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        = ((I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        from FractionalIdeal.coe_mk0 K I]
    exact FractionalIdeal.count_coe_nonneg K p (I : Ideal (𝓞 K))
  -- 用中国剩余定理造 `a`
  obtain ⟨a, ha_ne, ha_prop⟩ := exists_element_pow_notMem K q hq n
  have haK : algebraMap (𝓞 K) K a ≠ 0 := by
    intro h
    exact ha_ne (IsFractionRing.injective (𝓞 K) K (by rw [h, map_zero]))
  let u : Kˣ := Units.mk0 (algebraMap (𝓞 K) K a) haK
  let P : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := principalUnit K u
  let J' : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := P⁻¹ * J
  -- `(a)` 在 `p ∣ q` 处的 count 恰为 `n p`
  have hPcount : ∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), p.asIdeal ∣ q →
      FractionalIdeal.count K p (P : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = (n p : ℤ) := by
    intro p hp
    obtain ⟨hmem, hnot⟩ := ha_prop p hp
    exact count_principalUnit_eq_of_mem_pow_notMem_pow_succ K p a u rfl (n p) hmem hnot
  -- `(α)·I` 与 `q` 互素
  have hJ'mem : J' ∈ Ifrac K q := by
    intro p hp
    show FractionalIdeal.count K p
      ((P⁻¹ * J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    rw [FractionalIdeal.count_mul K p (inv_ne_zero (units_val_ne_zero K P))
      (units_val_ne_zero K J)]
    rw [FractionalIdeal.count_inv, hPcount p hp, hn_cast p]
    ring
  -- 类群部分是 `x`
  refine ⟨QuotientGroup.mk (⟨J', hJ'mem⟩ : ↥(Ifrac K q)), ?_⟩
  have hmkP : (ClassGroup.mk K) P = 1 :=
    MonoidHom.mem_ker.mp (principalUnit_mem_ker K u)
  have hmkJ : (ClassGroup.mk K) J = x := by
    change (ClassGroup.mk K) (FractionalIdeal.mk0 K I) = x
    rw [ClassGroup.mk_mk0, hI]
  have hgoal : (ClassGroup.mk K) J' = x := by
    have hJ'def : J' = P⁻¹ * J := rfl
    rw [hJ'def]
    simp only [map_mul, map_inv, hmkP, hmkJ, inv_one, one_mul]
  simpa only [toClassGroupStd, QuotientGroup.lift_mk, Subgroup.coe_subtype] using hgoal







/-- `q` 的素因子集合（按 `UniqueFactorizationMonoid.factors`）。 -/
private noncomputable def facSet (q : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.factors q).toFinset

private theorem prime_of_mem_facSet {q : Ideal (𝓞 K)} {P : Ideal (𝓞 K)}
    (hP : P ∈ facSet K q) : Prime P :=
  UniqueFactorizationMonoid.prime_of_factor P (Multiset.mem_toFinset.mp hP)

private theorem dvd_of_mem_facSet {q : Ideal (𝓞 K)} {P : Ideal (𝓞 K)}
    (hP : P ∈ facSet K q) : P ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hP)

omit [NumberField K] in
/-- 理想乘法幺半群的单位群是平凡的（只有 `⊤`）。 -/
private theorem subsingleton_idealUnits : Subsingleton ((Ideal (𝓞 K))ˣ) :=
  ⟨fun a b => by
    apply Units.ext
    have ha : (a : Ideal (𝓞 K)) = ⊤ := by
      apply top_le_iff.mp
      have h1 : (a : Ideal (𝓞 K)) * ((a⁻¹ : (Ideal (𝓞 K))ˣ) : Ideal (𝓞 K)) = ⊤ := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Ideal.one_eq_top]
      rw [← h1]
      exact Ideal.mul_le_right
    have hb : (b : Ideal (𝓞 K)) = ⊤ := by
      apply top_le_iff.mp
      have h1 : (b : Ideal (𝓞 K)) * ((b⁻¹ : (Ideal (𝓞 K))ˣ) : Ideal (𝓞 K)) = ⊤ := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Ideal.one_eq_top]
      rw [← h1]
      exact Ideal.mul_le_right
    rw [ha, hb]⟩

/-- `𝔭` 在 `q` 中的重数。 -/
private noncomputable def expAt (q : Ideal (𝓞 K)) (P : ↥(facSet K q)) : ℕ :=
  multIn K q P.1

/-- 素理想对应的 `HeightOneSpectrum`。 -/
private noncomputable def hsAt (q : Ideal (𝓞 K)) (P : ↥(facSet K q)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨P.1, isPrime_of_prime (prime_of_mem_facSet K P.2), (prime_of_mem_facSet K P.2).ne_zero⟩

private theorem expAt_ne_zero {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    (P : ↥(facSet K q)) : expAt K q P ≠ 0 :=
  multIn_ne_zero_of_dvd K q hq (hsAt K q P) (dvd_of_mem_facSet K P.2)

/-- `α ∈ K^S` 在 `𝔭` 处的赋值是 1。 -/
private theorem valAt {q : Ideal (𝓞 K)} (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    (hsAt K q P).valuation K ((α : Kˣ) : K) = 1 :=
  α.2 _ (dvd_of_mem_facSet K P.2)

/-- 表示存在性：`α` 在 `𝔭` 处是单位，故可写成 `n / d`，`d ∉ 𝔭`。 -/
private theorem exists_repr {q : Ideal (𝓞 K)} (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    ∃ n : 𝓞 K, ∃ d : 𝓞 K, d ∉ P.1 ∧
      ((α : Kˣ) : K) * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K n := by
  obtain ⟨n, d, hd⟩ := (hsAt K q P).exists_primeCompl_mul_eq_of_integer
    ((α : Kˣ) : K) (le_of_eq (valAt K α P))
  haveI : P.1.IsPrime := (hsAt K q P).isPrime
  exact ⟨n, (d : 𝓞 K), Ideal.mem_primeCompl_iff.mp d.2, hd⟩

private noncomputable def repN (q : Ideal (𝓞 K)) (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    𝓞 K :=
  Classical.choose (exists_repr K α P)

private noncomputable def repD (q : Ideal (𝓞 K)) (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    𝓞 K :=
  Classical.choose (Classical.choose_spec (exists_repr K α P))

private theorem repD_notMem {q : Ideal (𝓞 K)} (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    repD K q α P ∉ P.1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_repr K α P))).1

private theorem rep_spec {q : Ideal (𝓞 K)} (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    ((α : Kˣ) : K) * algebraMap (𝓞 K) K (repD K q α P)
      = algebraMap (𝓞 K) K (repN K q α P) :=
  (Classical.choose_spec (Classical.choose_spec (exists_repr K α P))).2

private theorem repN_notMem {q : Ideal (𝓞 K)} (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    repN K q α P ∉ P.1 := by
  have hval : (hsAt K q P).valuation K (algebraMap (𝓞 K) K (repN K q α P)) = 1 := by
    rw [← rep_spec K α P, Valuation.map_mul, valAt K α P,
      (hsAt K q P).valuation_eq_one_iff_notMem.mpr (repD_notMem K α P), mul_one]
  exact (hsAt K q P).valuation_eq_one_iff_notMem.mp hval

/-- 把一个不在 `𝔭` 中的元素送到 `(𝒪_K/𝔭^{n_𝔭})ˣ` 的单位。 -/
private noncomputable def unitAt (q : Ideal (𝓞 K)) (P : ↥(facSet K q)) (a : 𝓞 K)
    (ha : a ∉ P.1) : ((𝓞 K) ⧸ (P.1 ^ expAt K q P))ˣ := by
  haveI : P.1.IsMaximal := IsPrime.isMaximal (hsAt K q P).isPrime (hsAt K q P).ne_bot
  exact (Ideal.Quotient.isUnit_mk_pow_of_notMem (n := expAt K q P) P.1 ha).unit

private theorem unitAt_val {q : Ideal (𝓞 K)} (P : ↥(facSet K q)) (a : 𝓞 K) (ha : a ∉ P.1) :
    ((unitAt K q P a ha : ((𝓞 K) ⧸ (P.1 ^ expAt K q P))ˣ) :
        (𝓞 K) ⧸ (P.1 ^ expAt K q P))
      = Ideal.Quotient.mk (P.1 ^ expAt K q P) a :=
  IsUnit.unit_spec _

/-- `α ∈ K^S` 在 `𝔭` 处的约化：`n/d ↦ mk n · (mk d)⁻¹`。 -/
private noncomputable def redUnitAt (q : Ideal (𝓞 K)) (α : ↥(KS K q)) (P : ↥(facSet K q)) :
    ((𝓞 K) ⧸ (P.1 ^ expAt K q P))ˣ :=
  unitAt K q P (repN K q α P) (repN_notMem K α P) *
    (unitAt K q P (repD K q α P) (repD_notMem K α P))⁻¹

/-- 商环中的核心代数：若 `a * e = c * b`（`b, e ∉ 𝔭`），则
`mk a · (mk b)⁻¹ = mk c · (mk e)⁻¹`。 -/
private theorem unitAt_mul_inv_cancel {q : Ideal (𝓞 K)} (P : ↥(facSet K q))
    {a b c e : 𝓞 K} (ha : a ∉ P.1) (hb : b ∉ P.1) (hc : c ∉ P.1) (he : e ∉ P.1)
    (h : a * e = c * b) :
    unitAt K q P a ha * (unitAt K q P b hb)⁻¹
      = unitAt K q P c hc * (unitAt K q P e he)⁻¹ := by
  have huv : unitAt K q P a ha * unitAt K q P e he
      = unitAt K q P c hc * unitAt K q P b hb := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, unitAt_val, unitAt_val, unitAt_val, unitAt_val,
      ← map_mul, ← map_mul, h]
  change unitAt K q P a ha * (unitAt K q P b hb)⁻¹
      = unitAt K q P c hc * (unitAt K q P e he)⁻¹
  rw [mul_inv_eq_iff_eq_mul]
  have hA : unitAt K q P a ha
      = unitAt K q P c hc * unitAt K q P b hb * (unitAt K q P e he)⁻¹ := by
    rw [← huv]
    simp [mul_assoc]
  rw [hA]
  ac_rfl

/-- **独立性**：`n/d ↦ mk n · (mk d)⁻¹` 与表示的选取无关。 -/
private theorem redUnitAt_eq_of_repr {q : Ideal (𝓞 K)} (α : ↥(KS K q)) (P : ↥(facSet K q))
    {n d : 𝓞 K} (hn : n ∉ P.1) (hd : d ∉ P.1)
    (hnd : ((α : Kˣ) : K) * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K n) :
    redUnitAt K q α P = unitAt K q P n hn * (unitAt K q P d hd)⁻¹ := by
  have h1 : ((α : Kˣ) : K) * algebraMap (𝓞 K) K (repD K q α P)
      = algebraMap (𝓞 K) K (repN K q α P) := rep_spec K α P
  have hkey : repN K q α P * d = n * repD K q α P := by
    apply IsFractionRing.injective (𝓞 K) K
    push_cast
    calc algebraMap (𝓞 K) K (repN K q α P) * algebraMap (𝓞 K) K d
        = ((α : Kˣ) : K) * algebraMap (𝓞 K) K (repD K q α P)
            * algebraMap (𝓞 K) K d := by rw [h1]
      _ = ((α : Kˣ) : K) * algebraMap (𝓞 K) K d
            * algebraMap (𝓞 K) K (repD K q α P) := by ring
      _ = algebraMap (𝓞 K) K n * algebraMap (𝓞 K) K (repD K q α P) := by rw [hnd]
  exact unitAt_mul_inv_cancel K P (repN_notMem K α P) (repD_notMem K α P) hn hd hkey

/-! ## 五、每个素理想处约化的核与乘法 -/

/-- 赋值与理想幂次的换算。 -/
private theorem valuation_le_exp_iff_mem {q : Ideal (𝓞 K)} (P : ↥(facSet K q))
    (r : 𝓞 K) (n : ℕ) :
    (hsAt K q P).valuation K (algebraMap (𝓞 K) K r) ≤ WithZero.exp (-(n : ℤ))
      ↔ r ∈ P.1 ^ n := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
  rfl

/-- 两个都不在 `𝔭` 中的元素之积也不在 `𝔭` 中。 -/
private theorem mul_notMem {q : Ideal (𝓞 K)} (P : ↥(facSet K q)) {a b : 𝓞 K}
    (ha : a ∉ P.1) (hb : b ∉ P.1) : a * b ∉ P.1 :=
  fun h => ((hsAt K q P).isPrime.mem_or_mem h).elim ha hb

/-- **约化的核**：`redUnitAt P α = 1 ↔ α ≡ 1 (mod 𝔭^{n_𝔭})`。 -/
private theorem redUnitAt_eq_one_iff {q : Ideal (𝓞 K)} (α : ↥(KS K q))
    (P : ↥(facSet K q)) :
    redUnitAt K q α P = 1 ↔
      (hsAt K q P).valuation K (((α : Kˣ) : K) - 1)
        ≤ WithZero.exp (-(expAt K q P : ℤ)) := by
  have hd0 : repD K q α P ≠ 0 := fun h => repD_notMem K α P (h ▸ P.1.zero_mem)
  have hde : algebraMap (𝓞 K) K (repD K q α P) ≠ 0 := by
    intro h
    exact hd0 (IsFractionRing.injective (𝓞 K) K (by rw [h, map_zero]))
  have hα : ((α : Kˣ) : K)
      = algebraMap (𝓞 K) K (repN K q α P) / algebraMap (𝓞 K) K (repD K q α P) := by
    rw [eq_div_iff hde]
    exact rep_spec K α P
  have hsub : ((α : Kˣ) : K) - 1
      = algebraMap (𝓞 K) K (repN K q α P - repD K q α P)
          / algebraMap (𝓞 K) K (repD K q α P) := by
    rw [hα, map_sub]
    field_simp
  have h1 : redUnitAt K q α P = 1
      ↔ unitAt K q P (repN K q α P) (repN_notMem K α P)
          = unitAt K q P (repD K q α P) (repD_notMem K α P) := by
    rw [redUnitAt, mul_inv_eq_one]
  rw [h1, Units.ext_iff, unitAt_val, unitAt_val, Ideal.Quotient.eq,
    ← valuation_le_exp_iff_mem K P (repN K q α P - repD K q α P) (expAt K q P), hsub,
    Valuation.map_div,
    (hsAt K q P).valuation_eq_one_iff_notMem.mpr (repD_notMem K α P), div_one]

/-- `unitAt` 把乘法送到乘法。 -/
private theorem unitAt_mul_eq {q : Ideal (𝓞 K)} (P : ↥(facSet K q)) {a b : 𝓞 K}
    (ha : a ∉ P.1) (hb : b ∉ P.1) (hab : a * b ∉ P.1) :
    unitAt K q P a ha * unitAt K q P b hb = unitAt K q P (a * b) hab := by
  apply Units.ext
  rw [Units.val_mul, unitAt_val, unitAt_val, unitAt_val, map_mul]

/-- **约化是乘法同态**（在每个素理想处）。 -/
private theorem redUnitAt_mul_eq {q : Ideal (𝓞 K)} (α β : ↥(KS K q))
    (P : ↥(facSet K q)) :
    redUnitAt K q (α * β) P = redUnitAt K q α P * redUnitAt K q β P := by
  have hnα : repN K q α P ∉ P.1 := repN_notMem K α P
  have hnβ : repN K q β P ∉ P.1 := repN_notMem K β P
  have hdα : repD K q α P ∉ P.1 := repD_notMem K α P
  have hdβ : repD K q β P ∉ P.1 := repD_notMem K β P
  have hnd : (((α * β : ↥(KS K q)) : Kˣ) : K)
        * algebraMap (𝓞 K) K (repD K q α P * repD K q β P)
      = algebraMap (𝓞 K) K (repN K q α P * repN K q β P) := by
    have hcoe : (((α * β : ↥(KS K q)) : Kˣ) : K)
        = ((α : Kˣ) : K) * ((β : Kˣ) : K) := by
      rw [Subgroup.coe_mul, Units.val_mul]
    rw [hcoe, map_mul, map_mul]
    calc ((α : Kˣ) : K) * ((β : Kˣ) : K)
          * (algebraMap (𝓞 K) K (repD K q α P) * algebraMap (𝓞 K) K (repD K q β P))
        = (((α : Kˣ) : K) * algebraMap (𝓞 K) K (repD K q α P))
            * (((β : Kˣ) : K) * algebraMap (𝓞 K) K (repD K q β P)) := by ring
      _ = algebraMap (𝓞 K) K (repN K q α P) * algebraMap (𝓞 K) K (repN K q β P) := by
            rw [rep_spec K α P, rep_spec K β P]
  rw [redUnitAt_eq_of_repr K (α * β) P (mul_notMem K P hnα hnβ)
      (mul_notMem K P hdα hdβ) hnd,
    redUnitAt_eq_of_repr K α P hnα hdα (rep_spec K α P),
    redUnitAt_eq_of_repr K β P hnβ hdβ (rep_spec K β P),
    ← unitAt_mul_eq K P hnα hnβ (mul_notMem K P hnα hnβ),
    ← unitAt_mul_eq K P hdα hdβ (mul_notMem K P hdα hdβ)]
  rw [mul_inv_rev]
  ac_rfl

/-- 全体素理想处的约化，作为 `K^S` 到单位群乘积的同态。 -/
private noncomputable def redProd (q : Ideal (𝓞 K)) :
    ↥(KS K q) →* (∀ P : ↥(facSet K q), ((𝓞 K) ⧸ (P.1 ^ expAt K q P))ˣ) where
  toFun α := fun P => redUnitAt K q α P
  map_one' := by
    funext P
    change redUnitAt K q 1 P = 1
    rw [redUnitAt_eq_one_iff]
    simp
  map_mul' α β := by
    funext P
    exact redUnitAt_mul_eq K α β P

/-- **`redProd` 的核恰是 `U_𝔮`**。 -/
private theorem redProd_ker {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) :
    (redProd K q).ker = (Uq K q).subgroupOf (KS K q) := by
  ext α
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  have hfun : redProd K q α = 1 ↔ ∀ P : ↥(facSet K q), redUnitAt K q α P = 1 := by
    constructor
    · intro h P
      exact congrFun h P
    · intro h
      funext P
      exact h P
  rw [hfun]
  constructor
  · intro h p hp
    -- `p.asIdeal ∈ facSet q`
    have hmem : p.asIdeal ∈ facSet K q := by
      haveI : Subsingleton ((Ideal (𝓞 K))ˣ) := subsingleton_idealUnits K

      rw [facSet, Multiset.mem_toFinset,
        UniqueFactorizationMonoid.factors_eq_normalizedFactors q,
        Ideal.mem_normalizedFactors_iff hq]
      exact ⟨p.isPrime, (Ideal.dvd_iff_le.mp hp)⟩
    let P : ↥(facSet K q) := ⟨p.asIdeal, hmem⟩
    have hPeq : hsAt K q P = p :=
      IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr rfl
    have hk : p.valuation K (((α : Kˣ) : K) - 1)
        ≤ WithZero.exp (-(expAt K q P : ℤ)) := by
      rw [← hPeq]
      exact (redUnitAt_eq_one_iff K α P).mp (h P)
    exact ⟨by rw [← hPeq]; exact valAt K α P, hk⟩
  · intro h P
    exact (redUnitAt_eq_one_iff K α P).mpr
      (h (hsAt K q P) (dvd_of_mem_facSet K P.2)).2

/-- **`redProd` 满射**。 -/
private theorem redProd_surjective {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) :
    Function.Surjective (redProd K q) := by
  classical
  intro g
  by_cases hS : (facSet K q).Nonempty
  · obtain ⟨P₀, hP₀⟩ := hS
    -- 每个单位取整代表
    have hrep : ∀ P : ↥(facSet K q),
        ∃ a : 𝓞 K, Ideal.Quotient.mk (P.1 ^ expAt K q P) a
          = (g P : (𝓞 K) ⧸ (P.1 ^ expAt K q P)) :=
      fun P => Ideal.Quotient.mk_surjective _
    let aP : ↥(facSet K q) → 𝓞 K := fun P => Classical.choose (hrep P)
    have haP : ∀ P, Ideal.Quotient.mk (P.1 ^ expAt K q P) (aP P)
        = (g P : (𝓞 K) ⧸ (P.1 ^ expAt K q P)) :=
      fun P => Classical.choose_spec (hrep P)
    have haP_notMem : ∀ P : ↥(facSet K q), aP P ∉ P.1 := by
      intro P
      haveI : P.1.IsMaximal := IsPrime.isMaximal (hsAt K q P).isPrime (hsAt K q P).ne_bot
      have hunit : IsUnit ((g P : ((𝓞 K) ⧸ (P.1 ^ expAt K q P)))) := (g P).isUnit
      rw [← haP P] at hunit
      exact (Ideal.Quotient.isUnit_mk_pow_iff_notMem P.1 (expAt_ne_zero K hq P)).mp hunit
    -- 中国剩余定理
    obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
      (s := (Finset.univ : Finset ↥(facSet K q)))
      (fun P => P.1) (fun P => expAt K q P)
      (by intro P _; exact prime_of_mem_facSet K P.2)
      (by
        intro P _ Q _ hPQ h
        exact hPQ (Subtype.ext h))
      (fun P => aP P.1)
    have ha_notMem : ∀ P : ↥(facSet K q), a ∉ P.1 := by
      intro P
      have hmem : a - aP P ∈ P.1 ^ expAt K q P := ha P (Finset.mem_univ P)
      have hle : P.1 ^ expAt K q P ≤ P.1 := by
        have hpos : 0 < expAt K q P := Nat.pos_iff_ne_zero.mpr (expAt_ne_zero K hq P)
        obtain ⟨m, hm⟩ : ∃ m, expAt K q P = m + 1 := ⟨expAt K q P - 1, by omega⟩
        rw [hm, pow_succ]
        exact Ideal.mul_le_left
      intro hamem
      apply haP_notMem P
      have hsub : aP P = a - (a - aP P) := by ring
      rw [hsub]
      exact Ideal.sub_mem _ hamem (hle hmem)
    have ha0 : a ≠ 0 := fun h => ha_notMem ⟨P₀, hP₀⟩ (h ▸ P₀.zero_mem)
    have haK : algebraMap (𝓞 K) K a ≠ 0 := by
      intro h
      exact ha0 (IsFractionRing.injective (𝓞 K) K (by rw [h, map_zero]))
    let u : Kˣ := Units.mk0 (algebraMap (𝓞 K) K a) haK
    have huKS : u ∈ KS K q := by
      intro p hp
      have hmem : p.asIdeal ∈ facSet K q := by
        haveI : Subsingleton ((Ideal (𝓞 K))ˣ) := subsingleton_idealUnits K

        rw [facSet, Multiset.mem_toFinset,
          UniqueFactorizationMonoid.factors_eq_normalizedFactors q,
          Ideal.mem_normalizedFactors_iff hq]
        exact ⟨p.isPrime, (Ideal.dvd_iff_le.mp hp)⟩
      let P : ↥(facSet K q) := ⟨p.asIdeal, hmem⟩
      have hPeq : hsAt K q P = p :=
        IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr rfl
      rw [← hPeq]
      show (hsAt K q P).valuation K (algebraMap (𝓞 K) K a) = 1
      exact (hsAt K q P).valuation_eq_one_iff_notMem.mpr (ha_notMem P)
    refine ⟨⟨u, huKS⟩, ?_⟩
    funext P
    have h1 : (1 : 𝓞 K) ∉ P.1 := by
      intro h
      refine (hsAt K q P).isPrime.ne_top (top_le_iff.mp ?_)
      rw [← Ideal.span_singleton_one]
      exact (Ideal.span_singleton_le_iff_mem P.1).mpr h
    have hnd : (((⟨u, huKS⟩ : ↥(KS K q)) : Kˣ) : K) * algebraMap (𝓞 K) K 1
        = algebraMap (𝓞 K) K a := by
      rw [map_one, mul_one]
      rfl
    change redUnitAt K q ⟨u, huKS⟩ P = g P
    rw [redUnitAt_eq_of_repr K ⟨u, huKS⟩ P (ha_notMem P) h1 hnd]
    have hU1 : unitAt K q P (1 : 𝓞 K) h1 = 1 := by
      apply Units.ext
      rw [unitAt_val, map_one]
      rfl
    rw [hU1, inv_one, mul_one]
    apply Units.ext
    rw [unitAt_val, ← haP P]
    exact Ideal.Quotient.eq.mpr (ha P (Finset.mem_univ P))
  · have hempty : facSet K q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨1, ?_⟩
    funext P
    exact absurd (hempty ▸ P.2) (Finset.notMem_empty P.1)

/-! ## 四、前提 1：`|K^S/U_𝔮| = φ_K(𝔮)` -/

/-- **前提 1**：`K^S/U_𝔮 ≅ (𝒪_K/𝔮)^×`，所以基数相等。 -/
theorem card_KS_quot_UqSub_eq_eulerPhi (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Nat.card (↥(KS K q) ⧸ (Uq K q).subgroupOf (KS K q)) = eulerPhi K q := by
  classical
  haveI hfin : Fintype ↥(facSet K q) := Fintype.ofFinite _
  -- 约化给出同构
  have hmulEquiv : (↥(KS K q) ⧸ (Uq K q).subgroupOf (KS K q))
      ≃* (∀ P : ↥(facSet K q), ((𝓞 K) ⧸ (P.1 ^ expAt K q P))ˣ) :=
    (QuotientGroup.quotientMulEquivOfEq (redProd_ker K hq)).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective (redProd K q) (redProd_surjective K hq))
  -- CRT：`𝒪_K/𝔮 ≅ ∏ 𝒪_K/𝔭^{n_𝔭}`
  have hcrt : ((𝓞 K) ⧸ q) ≃+*
      (∀ P : ↥(facSet K q), (𝓞 K) ⧸ (P.1 ^ expAt K q P)) :=
    IsDedekindDomain.quotientEquivPiFactors hq
  -- `φ_K(q)` 等于各素幂处单位群基数之积
  have hcard : Nat.card ((𝓞 K) ⧸ q)ˣ
      = ∏ P : ↥(facSet K q), Nat.card (((𝓞 K) ⧸ (P.1 ^ expAt K q P))ˣ) := by
    rw [Nat.card_congr (Units.mapEquiv hcrt.toMulEquiv).toEquiv,
      Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]
  rw [eulerPhi, hcard, ← Nat.card_pi]
  exact Nat.card_congr hmulEquiv.toEquiv


/-! ## 公理检查 -/

#print axioms RayClassHeckeMoment.toClassGroupStd_surjective
#print axioms RayClassHeckeMoment.card_KS_quot_UqSub_eq_eulerPhi


/-- **射线类数公式（无条件版）**：`h_𝔮 = h_K · φ_K(𝔮) · w_𝔮 / w_K`。

这是论文第 107–112 行的公式。`CardFormula.card_rayClassGroupStd_of_hyp` 原本需要两条前提，
本文件把两条都证了（`toClassGroupStd_surjective`、`card_KS_quot_UqSub_eq_eulerPhi`），
于是公式成立不再依赖任何外部假设。 -/
theorem card_rayClassGroupStd_final [IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Nat.card (rayClassGroupStd K q)
      = classNumber K * eulerPhi K q * wq K q / NumberField.Units.torsionOrder K :=
  card_rayClassGroupStd_of_hyp K hfin q hq
    (card_KS_quot_UqSub_eq_eulerPhi K q hq)
    (toClassGroupStd_surjective K q hq)

end RayClassHeckeMoment

/-
# 定理 1.1 的最终组装：标准射线类群上的陈述

所有定义与定理都建立在标准射线类群

```
rayClassGroupStd K q = I(𝔮)/P_𝔮
```

之上。这个群有限（`finite_rayClassGroupStd_of_ne_bot`），所以

* `RayCharStd K q = rayClassGroupStd K q →* ℂˣ` 的 `Fintype` 实例可以真的证出来，
  `SKStd` 的定义里不再需要把 `[Fintype]` / `[DecidableEq]` 作为假设传入；
* 「理想 ↦ 射线类」只在理想与 `𝔮` 互素时才有定义，与论文的狄利克雷级数
  求和范围一致。用全体分式理想对主理想作商的 `J/P_𝔮` 没有这两个性质：
  它是无限群，特征集不可能是有限的。

## 本部分内容

1. **特征群 `RayCharStd` 与 `S_K`**：
   `RayCharStd K q = rayClassGroupStd K q →* ℂˣ`，`SKStd K q = Σ_{χ≠1} ‖L_K(1,χ)‖²`。
2. **定理 1.1 的陈述**：`theorem_1_1_std_of_estimates` 把组装中**泛型**的部分
   （`error_accumulation_log`）原样接到这个定义上。
   无条件的 `theorem_1_1_std` 需要论文 §5 的四项估计，这里把它们写成具名命题
   `Theorem11StdEstimates`（见第五节）。
3. **与 `RayClassCorrect.lean` 定义的对比**：`theorem_1_1_final_correct` 在
   `J/P_𝔮` 上**空洞真**——该群无限，`hFt : ∀ q, Fintype (RayCharCorrect K q)`
   不可能满足（`not_fintype_rayCharCorrect_of_ne`）。标准定义下对应的特征集确实
   有限（`nonempty_fintype_rayCharStd`），所以这里对应的陈述**不空洞**；
   它缺的只是论文 §5 的四项估计，与群的定义无关。

## 为什么换群不用重证那些泛型定理

`sum_char_mul_conj_eq`、`diagonalization_generic`、`double_truncation`、
`I2_bound`/`I3_bound`/`I4_bound`、`error_accumulation_log`、
`four_term_assembly_of_pointwise` 都**只用到「有限交换群」或纯实数不等式**，
与群的具体构造无关，换 `G` 不用重证。这里只是换指标类型。

## 论文 §5 的四项估计

`Theorem11StdEstimates` 就是论文 §5 的 `S_K = I_1 + I_2 + I_3 + I_4` 加四项估计
（主项估计 + 三条余项估计，常数只依赖 `K`）。它对应论文的引理 2.1（格点计数）、
模块 G（Euler 乘积渐近）、模块 D（理想调和和渐近）以及式 (5.5) 的三条余项估计。
本工程最终改用 `StdSection5Data` 路线直接得到定理 1.1（见 `FinalGap`）。
-/


/-! ## 零、自足的「有限群特征有限」

Mathlib 有 `Finite (G →* Rˣ)`（`rootsOfUnity` 那一条）但在本工程的
`rayClassGroupStd` 上类型类搜索不稳定，所以这里写一条自足的实例
（`Finite` 是 `Prop`，重复声明不会有冲突）。 -/

/-- 有限群到 `ℂˣ` 的同态只有有限个：每个特征取值都是 `|G|` 次单位根。 -/
instance (priority := high) instFiniteMonoidHomUnitsComplex {G : Type*} [Group G] [Finite G] :
    Finite (G →* ℂˣ) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  let S := rootsOfUnity (Fintype.card G) ℂ
  haveI : Fintype S := inferInstance
  let toS : (G →* ℂˣ) → (G →* S) := fun f =>
    { toFun := fun g =>
        ⟨f g, by rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp [map_mul] }
  have hinj : Function.Injective toS := by
    intro f g hfg
    refine MonoidHom.ext fun x => ?_
    exact congrArg (fun φ : G →* S => ((φ x : S) : ℂˣ)) hfg
  haveI : Finite (G → S) := inferInstance
  have h2 : Finite (G →* S) :=
    Finite.of_injective (fun f : G →* S => (f : G → S)) DFunLike.coe_injective
  haveI := h2
  exact Finite.of_injective toS hinj


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、新的特征群

`rayClassGroupStd` 已经是有限群（`finite_rayClassGroupStd_of_ne_bot`），
所以 `G →* ℂˣ` 也有限。**这是新定义最大的好处**：
`Fintype` 是证出来的，不是假设。 -/

/-- **新的射线类群特征**：`Ĝ_𝔮 = Hom(Cl_𝔮, ℂ^×)`，其中 `Cl_𝔮 = I(𝔮)/P_𝔮`。 -/
abbrev RayCharStd (q : Ideal (𝓞 K)) := rayClassGroupStd K q →* ℂˣ

/-- **有限性 ⟹ 特征有限**（不用再假设 `Fintype (RayCharStd K q)`）。 -/
theorem finite_rayCharStd_of_finite (q : Ideal (𝓞 K))
    (hfinite : Finite (rayClassGroupStd K q)) : Finite (RayCharStd K q) := by
  letI := hfinite
  exact instFiniteMonoidHomUnitsComplex

/-- **`Cl_𝔮` 有限 ⟹ 特征集有限**（`𝔮 ≠ 0` 时成立，由 `finite_rayClassGroupStd_of_ne_bot`）。 -/
theorem finite_rayCharStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) : Finite (RayCharStd K q) :=
  finite_rayCharStd_of_finite K q (finite_rayClassGroupStd_of_ne_bot K q hq)

/-- `𝔮 ≠ 0` 时特征集的 `Fintype` 实例真的能造出来（这是新定义的关键改进）。 -/
theorem nonempty_fintype_rayCharStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Nonempty (Fintype (RayCharStd K q)) := by
  have hfin : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Finite (RayCharStd K q) := finite_rayCharStd_of_finite K q hfin
  exact ⟨Fintype.ofFinite _⟩

/-- `Cl_𝔮` 有限时 `RayCharStd` 的 `Finite` 类型类实例（真的能证，不是假设）。 -/
instance instFiniteRayCharStd (q : Ideal (𝓞 K)) [Finite (rayClassGroupStd K q)] :
    Finite (RayCharStd K q) :=
  finite_rayCharStd_of_finite K q ‹Finite (rayClassGroupStd K q)›

/-! ## 二、理想 ↦ 射线类（只对与 `𝔮` 互素的理想）

论文的 `L_K(s,χ) = Σ_{(𝔞,𝔮)=1} χ(𝔞)/(N𝔞)^s` 只对与 `𝔮` 互素的理想求和。
标准射线类群 `Cl_𝔮 = I(𝔮)/P_𝔮` 的分子 `I(𝔮)` 恰好就是这些理想，所以
「理想 ↦ 射线类」只在互素时才有定义；`J/P_𝔮` 虽然能对**所有**理想取类，
但代价是群无限。

对非互素的理想（以及零理想），`pinnedWStd` 取值为 `0`，与论文求和的取值范围一致。 -/

/-- 一个非零整理想的类落在 `Cl_𝔮 = I(𝔮)/P_𝔮` 里（与 `𝔮` 互素时）。 -/
noncomputable def rayClassOfIdealStd (q : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (hc : IsCoprimeTo K q
      (((toFractionalIdealUnit K I hI) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    rayClassGroupStd K q :=
  QuotientGroup.mk (⟨toFractionalIdealUnit K I hI, hc⟩ : ↥(Ifrac K q))

/-- **把 `w` 钉成特征求值**（新定义版）：

```
pinnedWStd q χ I = χ( 𝔞 的射线类 )   若 (𝔞,𝔮)=1，
                 = 0                  否则。
```

这样 `L_K(1,χ) = lim Σ_{N𝔞≤T} pinnedWStd q χ 𝔞 / N𝔞` 就是论文的狄利克雷级数
（按理想范数排序）。这里只在互素时取类，
因为 `I(𝔮)/P_𝔮` 本来就只含互素理想。 -/
noncomputable def pinnedWStd (q : Ideal (𝓞 K)) (χ : RayCharStd K q) :
    Ideal (𝓞 K) → ℂ := by
  classical
  exact fun I => if h : ∃ (hI : I ≠ 0), IsCoprimeTo K q
      (((toFractionalIdealUnit K I hI) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    then (χ (rayClassOfIdealStd K q I h.choose h.choose_spec) : ℂ) else 0

/-- `pinnedWStd` 在互素理想上的取值：就是特征在射线类上的值。 -/
theorem pinnedWStd_apply (q : Ideal (𝓞 K)) (χ : RayCharStd K q) (I : Ideal (𝓞 K))
    (hI : I ≠ 0)
    (hc : IsCoprimeTo K q
      (((toFractionalIdealUnit K I hI) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    pinnedWStd K q χ I
      = (χ (rayClassOfIdealStd K q I hI hc) : ℂ) := by
  classical
  unfold pinnedWStd
  rw [dif_pos ⟨hI, hc⟩]

/-- **`pinnedWStd` 的取值在单位圆内**（`‖w‖ ≤ 1`）。

互素时它是 `ℂˣ` 的元素，而有限群的每个特征取值都是单位根；否则是 `0`。
`w` 由特征唯一决定、不是自由函数，所以 `‖w‖ ≤ 1` 无条件成立
（把 `w` 当作自由函数时存在 `w ≡ 0` 的平凡反例，这里排除的正是那种情形）。 -/
theorem norm_pinnedWStd_le_one (q : Ideal (𝓞 K))
    (hfinite : Finite (rayClassGroupStd K q)) (χ : RayCharStd K q)
    (I : Ideal (𝓞 K)) : ‖pinnedWStd K q χ I‖ ≤ 1 := by
  classical
  letI := hfinite
  by_cases h : ∃ (hI : I ≠ 0), IsCoprimeTo K q
      (((toFractionalIdealUnit K I hI) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  · rw [show pinnedWStd K q χ I
        = (χ (rayClassOfIdealStd K q I h.choose h.choose_spec) : ℂ) from by
      unfold pinnedWStd
      rw [dif_pos h]]
    -- 有限群的元素的像有有限阶，故作为复数模长为 1。
    have hu : IsOfFinOrder (χ (rayClassOfIdealStd K q I h.choose h.choose_spec)) :=
      MonoidHom.isOfFinOrder χ (isOfFinOrder_of_finite _)
    have hnorm : ‖(χ (rayClassOfIdealStd K q I h.choose h.choose_spec) : ℂ)‖ = 1 :=
      (Units.isOfFinOrder_val.mpr hu).norm_eq_one
    rw [hnorm]
  · rw [show pinnedWStd K q χ I = 0 from by
      unfold pinnedWStd
      rw [dif_neg h]]
    simp

/-! ## 三、非主特征集与 `S_K`

为了让 `SKStd K q` 是不带任何类型类参数的函数（`q` 是唯一参数），
定义里用 `if h : Finite … then … else 0` 把有限性证明实例化到内部：
在 `𝔮 ≠ 0`（定理 1.1 的讨论范围）上它正好给出 `Σ_{χ≠1} ‖L_K(1,χ)‖²`；
`𝔮 = 0` 时约定为 `0`（那不是模数，论文不考虑）。 -/

/-- 由 `Cl_𝔮` 的有限性得到的非主特征集 `Finset.univ.erase 1`。 -/
noncomputable def nonPrincipalCharsStdOf (q : Ideal (𝓞 K))
    (h : Finite (rayClassGroupStd K q)) : Finset (RayCharStd K q) := by
  classical
  haveI := h
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  haveI : Finite (RayCharStd K q) := instFiniteRayCharStd K q
  haveI : Fintype (RayCharStd K q) := Fintype.ofFinite _
  exact Finset.univ.erase 1

/-- 非主特征集就是「全部特征去掉主特征」。 -/
theorem mem_nonPrincipalCharsStdOf (q : Ideal (𝓞 K))
    (h : Finite (rayClassGroupStd K q)) {χ : RayCharStd K q} :
    χ ∈ nonPrincipalCharsStdOf K q h ↔ χ ≠ 1 := by
  classical
  unfold nonPrincipalCharsStdOf
  simp

/-- 非主特征集（用 `𝔮 ≠ 0` 直接给出，不暴露有限性证明）。 -/
noncomputable def nonPrincipalCharsStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finset (RayCharStd K q) :=
  nonPrincipalCharsStdOf K q (finite_rayClassGroupStd_of_ne_bot K q hq)

/-- 非主特征集的成员判定（`𝔮 ≠ 0` 版本）。 -/
theorem mem_nonPrincipalCharsStd (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    {χ : RayCharStd K q} : χ ∈ nonPrincipalCharsStd K q hq ↔ χ ≠ 1 :=
  mem_nonPrincipalCharsStdOf K q _ 

/-- **`S_K(𝔮) = Σ_{χ≠1} ‖L_K(1,χ)‖²`**（有限性证明给定的版本）。 -/
noncomputable def SKStdOf (q : Ideal (𝓞 K)) (h : Finite (rayClassGroupStd K q)) : ℝ :=
  ∑ χ ∈ nonPrincipalCharsStdOf K q h, ‖LK K (pinnedWStd K q χ)‖ ^ 2

/-- **新定义下的二次矩 `S_K(𝔮)`**（无参数版本，有限性从群结构自动得到）。 -/
noncomputable def SKStd (q : Ideal (𝓞 K)) : ℝ := by
  classical
  exact if h : Finite (rayClassGroupStd K q) then SKStdOf K q h else 0

/-- `SKStd` 在有限时的展开：它就是非主特征上的平方和。 -/
theorem SKStd_eq_SKStdOf (q : Ideal (𝓞 K)) (h : Finite (rayClassGroupStd K q)) :
    SKStd K q = SKStdOf K q h := by
  classical
  rw [SKStd, dif_pos h]

/-- `𝔮 ≠ 0` 时 `SKStd K q` 就是论文的 `Σ_{χ≠1} ‖L_K(1,χ)‖²`。 -/
theorem SKStd_eq_sum (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    SKStd K q = ∑ χ ∈ nonPrincipalCharsStd K q hq,
      ‖LK K (pinnedWStd K q χ)‖ ^ 2 :=
  SKStd_eq_SKStdOf K q (finite_rayClassGroupStd_of_ne_bot K q hq)

/-! ## 四、射线类数与主项（新定义版） -/

/-- **正确的射线类数** `h_𝔮 = |Cl_𝔮| = |I(𝔮)/P_𝔮|`。 -/
noncomputable def rayClassNumberStd (q : Ideal (𝓞 K)) : ℕ :=
  Nat.card (rayClassGroupStd K q)

/-- **定理 1.1 的主项**（论文方框公式右端，`h_𝔮` 用新定义的射线类数）：

```
h_𝔮·ζ_K(2)·∏_{𝔭∣𝔮}(1 − 1/(N𝔭)²) − λ_K²·(φ_K(𝔮)/Q)²·(log Q + Σ_𝔮)²
``` -/
noncomputable def mainTermStd (q : Ideal (𝓞 K)) : ℝ :=
  (rayClassNumberStd K q : ℝ) * zetaTwo K * eulerFactor K q -
    (lambdaK K) ^ 2 * ((eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)) ^ 2 *
      (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q) ^ 2

/-- 主项合并：`mainTermStd = h_𝔮·ζ_K(2)·E_𝔮 − η_𝔮²`，其中 `η_𝔮` 是 `ModuleD.eta`。 -/
theorem mainTermStd_eq_hzeta_minus_eta (q : Ideal (𝓞 K)) :
    mainTermStd K q
      = (rayClassNumberStd K q : ℝ) * zetaTwo K * eulerFactor K q - (eta K q) ^ 2 := by
  unfold mainTermStd eta
  ring

/-- 主项的 Euler 乘积形式（与论文方框公式逐字对照）：

```
h_𝔮·ζ_K(2)·∏_{𝔭|𝔮}(1 − 1/(N𝔭)²) − (λ_K·∏_{𝔭|𝔮}(1 − 1/N𝔭)·(log Q + Σ_𝔮))²
```

用已证的 `eulerPhi_div_absNorm_eq_prod_primeDivs` 把 `φ_K(𝔮)/Q` 展开。 -/
theorem mainTermStd_eq_prod_form (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    mainTermStd K q
      = (rayClassNumberStd K q : ℝ) * zetaTwo K
          * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ) ^ 2))
        - (lambdaK K * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ)))
            * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)) ^ 2 := by
  rw [mainTermStd_eq_hzeta_minus_eta]
  unfold eulerFactor eta
  have hfac := eulerPhi_div_absNorm_eq_prod_primeDivs q hq
  have hlam : (lambdaK K * (eulerPhi K q : ℝ)) / (Ideal.absNorm q : ℝ)
      = lambdaK K * (∏ p ∈ primeDivs K q, (1 - 1 / (Ideal.absNorm p : ℝ))) := by
    rw [mul_div_assoc, hfac]
  rw [hlam]

/-- **定理 1.1 的结论（新定义版）**：存在只依赖 `K` 的常数 `C` 和阈值 `Q₀ ≥ 2`，
使所有非零 `𝔮`、`N𝔮 ≥ Q₀` 满足 `|S_K(𝔮) − mainTermStd| ≤ C·log N𝔮`。 -/
def Theorem11StdConclusion : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Q0 : ℝ, 2 ≤ Q0 ∧
    ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥), Q0 ≤ (Ideal.absNorm q : ℝ) →
      |SKStd K q - mainTermStd K q| ≤ C * Real.log (Ideal.absNorm q : ℝ)

/-- **定理 1.1（新定义版）的完整陈述**：虚二次域（完全虚、次数 2）上的
`∃ C > 0, ∃ Q₀ ≥ 2, ∀ 𝔮 ≠ 0, N𝔮 ≥ Q₀ → |S_K(𝔮) − 主项| ≤ C·log N𝔮`。 -/
def Theorem11StdStatement : Prop :=
  IsTotallyComplex K → Module.finrank ℚ K = 2 → Theorem11StdConclusion K

/-! ## 五、定理 1.1 的显式缺口（论文 §5 的四项估计）

这一节把「`S_K = I_1+I_2+I_3+I_4` 且四项都是 `O(log Q)`」写成具名命题。
它与 `RayClassCorrect.lean` 的 `theorem_1_1_final_correct_of_estimates` 的 `hest`
逐字对应，只是把 `SKCorrect` / `mainTermCorrect` 换成 `SKStd` / `mainTermStd`，
并**去掉** `Fintype`、`DecidableEq`、`RayClassFiniteCorrect` 三个假设
（它们由标准射线类群的有限性给出）。

论文出处：

- `|I_1 − 主项| ≤ C_1 log Q`：§5 的主项估计（引理 2.1 的强形式 + 模块 G/D）；
- `|I_2|, |I_3|, |I_4| ≤ C_j log Q`：式 (5.5) 的三条余项估计（模块 F）；-/
def Theorem11StdEstimates : Prop :=
  ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧ 0 ≤ C4 ∧
    ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      ∃ I1 I2 I3 I4 : ℝ,
        SKStd K q = I1 + I2 + I3 + I4 ∧
        |I1 - mainTermStd K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I2| ≤ C2 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I3| ≤ C3 * Real.log (Ideal.absNorm q : ℝ) ∧
        |I4| ≤ C4 * Real.log (Ideal.absNorm q : ℝ)

/-- **定理 1.1（新定义版），以论文 §5 的四项估计为显式前提。**

这是「把最终组装搬到标准定义」的第二步：证明只用已证的泛型实数引理
`error_accumulation_log`，不需要任何新数学。
把 `hEst` 补出来就得到无条件的定理 1.1（缺口见 `Theorem11StdEstimates`）。 -/
theorem theorem_1_1_std_of_estimates [IsTotallyComplex K]
    (_hfin : Module.finrank ℚ K = 2) (hEst : Theorem11StdEstimates K) :
    Theorem11StdConclusion K := by
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hest⟩ := hEst
  refine ⟨C1 + C2 + C3 + C4 + 1, by linarith, Real.exp 2, ?_, ?_⟩
  · -- `2 ≤ exp 2`，因为 `x + 1 ≤ exp x`。
    have h := Real.add_one_le_exp 2
    linarith
  · intro q hq hQ
    obtain ⟨I1, I2, I3, I4, hS, h1, h2, h3, h4⟩ := hest q hq
    -- `Q₀ = exp 2` 保证 `log (N𝔮) ≥ 1`。
    have hL : 1 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      have hlog : Real.log (Real.exp 2) ≤ Real.log (Ideal.absNorm q : ℝ) :=
        Real.log_le_log hpos hQ
      rw [Real.log_exp] at hlog
      linarith
    have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by linarith
    -- 误差合并（泛型引理 `error_accumulation_log`，与群无关）。
    have hmain : |SKStd K q - mainTermStd K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) :=
      error_accumulation_log (SKStd K q) (mainTermStd K q) I1 I2 I3 I4
        C1 C2 C3 C4 _ hS h1 h2 h3 h4 hL
    calc |SKStd K q - mainTermStd K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) := hmain
      _ ≤ (C1 + C2 + C3 + C4 + 1) * Real.log (Ideal.absNorm q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          linarith

/-- **定理 1.1（新定义版）的完整陈述，以四项估计为显式前提。**

这就是 `Theorem11StdStatement` 的形状：`[IsTotallyComplex K]`、`finrank ℚ K = 2` 都保留，
但不再有 `Fintype`、`DecidableEq`、`RayClassFiniteCorrect` 这些额外假设。
缺口只有 `Theorem11StdEstimates`（论文 §5）。 -/
theorem theorem_1_1_std_of_estimates_full (hEst : Theorem11StdEstimates K) :
    Theorem11StdStatement K := by
  intro hTC hfin
  letI := hTC
  exact theorem_1_1_std_of_estimates K hfin hEst

/-! ## 五之二、按论文 §5 的「逐点界 + 系数比较」形式的组装

这一节把论文 §5 的实际组装方式（`P`、`R` 的逐点界 + `H_𝔮·C_k/Q ≪ log Q`
的系数比较）也搬到新定义上，全部复用已证的泛型引理
`four_term_assembly_of_pointwise`（它内部用 `double_truncation` 与
`I2_bound`/`I3_bound`/`I4_bound`，都与群的定义无关）。 -/

/-- **定理 1.1（新定义版），按论文 §5 的结构化假设。**

输入：

- `L_χ = L_K(1,χ)` 的双截断分解 `L_χ = P_χ(Y) + R_χ(Y)`、
  `conj L_χ = conj P_χ(X) + conj R_χ(X)`（`double_truncation` 的两条前提）；
- `P`、`R` 的逐点界（常数 `HP`、`HR`、`HX`）；
- `I_1` 的 `O(log Q)` 界（论文 §5 主项估计）；
- 三个系数比较 `HP·HX·|Ĝ_𝔮| ≤ C_2 log Q` 等（即 `H_𝔮·C_k/Q ≪ log Q`）。

结论是定理 1.1 的最终不等式。 -/
theorem theorem_1_1_std_of_pointwise [IsTotallyComplex K]
    (_hfin : Module.finrank ℚ K = 2)
    (PX PY RX RY : ∀ q : Ideal (𝓞 K), RayCharStd K q → ℂ)
    (HP HR HX : Ideal (𝓞 K) → ℝ)
    (C1 C2 C3 C4 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hHP : ∀ q, 0 ≤ HP q) (hHR : ∀ q, 0 ≤ HR q) (hHX : ∀ q, 0 ≤ HX q)
    (hY : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharStd K q), χ ≠ 1 →
      LK K (pinnedWStd K q χ) = PY q χ + RY q χ)
    (hXc : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharStd K q), χ ≠ 1 →
      (starRingEnd ℂ) (LK K (pinnedWStd K q χ))
        = (starRingEnd ℂ) (PX q χ) + (starRingEnd ℂ) (RX q χ))
    (hPX : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharStd K q), χ ≠ 1 →
      ‖PX q χ‖ ≤ HP q)
    (hPY : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharStd K q), χ ≠ 1 →
      ‖PY q χ‖ ≤ HP q)
    (hRX : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharStd K q), χ ≠ 1 →
      ‖RX q χ‖ ≤ HX q)
    (hRY : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (χ : RayCharStd K q), χ ≠ 1 →
      ‖RY q χ‖ ≤ HR q)
    (hI1 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      |(∑ χ ∈ nonPrincipalCharsStd K q _hq, PY q χ * (starRingEnd ℂ) (PX q χ)).re
          - mainTermStd K q| ≤ C1 * Real.log (Ideal.absNorm q : ℝ))
    (hc2 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      HP q * HX q * ((nonPrincipalCharsStd K q _hq).card : ℝ)
        ≤ C2 * Real.log (Ideal.absNorm q : ℝ))
    (hc3 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      HP q * HR q * ((nonPrincipalCharsStd K q _hq).card : ℝ)
        ≤ C3 * Real.log (Ideal.absNorm q : ℝ))
    (hc4 : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
      HR q * HX q * ((nonPrincipalCharsStd K q _hq).card : ℝ)
        ≤ C4 * Real.log (Ideal.absNorm q : ℝ)) :
    Theorem11StdConclusion K := by
  refine ⟨C1 + C2 + C3 + C4 + 1, by linarith, Real.exp 2, ?_, ?_⟩
  · have h := Real.add_one_le_exp 2
    linarith
  · intro q hq hQ
    have hL : 1 ≤ Real.log (Ideal.absNorm q : ℝ) := by
      have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      have hlog : Real.log (Real.exp 2) ≤ Real.log (Ideal.absNorm q : ℝ) :=
        Real.log_le_log hpos hQ
      rw [Real.log_exp] at hlog
      linarith
    have hlog0 : 0 ≤ Real.log (Ideal.absNorm q : ℝ) := by linarith
    -- `SKStd` 展开成非主特征上的平方和。
    have hSK : SKStd K q
        = ∑ χ ∈ nonPrincipalCharsStd K q hq, ‖LK K (pinnedWStd K q χ)‖ ^ 2 :=
      SKStd_eq_sum K q hq
    -- 把「`χ ≠ 1`」形式的假设转成「`χ ∈ 非主特征集`」。
    have hY' : ∀ χ ∈ nonPrincipalCharsStd K q hq,
        LK K (pinnedWStd K q χ) = PY q χ + RY q χ :=
      fun χ hχ => hY q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ)
    have hXc' : ∀ χ ∈ nonPrincipalCharsStd K q hq,
        (starRingEnd ℂ) (LK K (pinnedWStd K q χ))
          = (starRingEnd ℂ) (PX q χ) + (starRingEnd ℂ) (RX q χ) :=
      fun χ hχ => hXc q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ)
    have hPX' : ∀ χ ∈ nonPrincipalCharsStd K q hq, ‖PX q χ‖ ≤ HP q :=
      fun χ hχ => hPX q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ)
    have hPY' : ∀ χ ∈ nonPrincipalCharsStd K q hq, ‖PY q χ‖ ≤ HP q :=
      fun χ hχ => hPY q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ)
    have hRX' : ∀ χ ∈ nonPrincipalCharsStd K q hq, ‖RX q χ‖ ≤ HX q :=
      fun χ hχ => hRX q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ)
    have hRY' : ∀ χ ∈ nonPrincipalCharsStd K q hq, ‖RY q χ‖ ≤ HR q :=
      fun χ hχ => hRY q hq χ ((mem_nonPrincipalCharsStd K q hq).mp hχ)
    have hmain : |(∑ χ ∈ nonPrincipalCharsStd K q hq,
          ‖LK K (pinnedWStd K q χ)‖ ^ 2) - mainTermStd K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) :=
      four_term_assembly_of_pointwise
        (nonPrincipalCharsStd K q hq)
        (fun χ => LK K (pinnedWStd K q χ)) (PX q) (PY q) (RX q) (RY q)
        hY' hXc'
        (mainTermStd K q) (HP q) (HR q) (HX q) C1 C2 C3 C4
        (Real.log (Ideal.absNorm q : ℝ))
        (hHP q) (hHR q) (hHX q)
        hPX' hPY' hRX' hRY'
        (hI1 q hq) (hc2 q hq) (hc3 q hq) (hc4 q hq) hL
    rw [hSK]
    calc |(∑ χ ∈ nonPrincipalCharsStd K q hq,
            ‖LK K (pinnedWStd K q χ)‖ ^ 2) - mainTermStd K q|
        ≤ (C1 + C2 + C3 + C4) * Real.log (Ideal.absNorm q : ℝ) := hmain
      _ ≤ (C1 + C2 + C3 + C4 + 1) * Real.log (Ideal.absNorm q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          linarith

/-! ## 六、`J/P_𝔮` 定义下定理空洞、`I(𝔮)/P_𝔮` 定义下不空洞

`RayClassCorrect.lean:330` 的 `theorem_1_1_final_correct` 要求

```
hfin : ∀ q, RayClassFiniteCorrect K q
hFt  : ∀ q, Fintype (RayCharCorrect K q)
```

而 `rayClassGroupCorrect K q = J/P_𝔮` 是**无限群**（`RayClassStd.lean` 的
`infinite_rayClassGroupCorrect_of_ne`），所以它到 `ℂˣ` 的特征**不可能有限**。
于是 `hFt` 在 `q ∉ {0, 1}` 上根本无法满足，那条定理是**空洞真**的。

标准定义下 `Cl_𝔮` 有限，`Fintype (RayCharStd K q)` 真的能造出来
（`nonempty_fintype_rayCharStd`），所以对应陈述**不空洞**：它的真假是实质问题，
而实质缺口正是上一节的 `Theorem11StdEstimates`。 -/

/-- `ℂˣ` 无限：`x ↦ exp x`（作为复数）给出 `ℝ → ℂˣ` 的单射。 -/
theorem infinite_units_complex : Infinite ℂˣ := by
  refine Infinite.of_injective
    (fun x : ℝ => Units.mk0 ((Real.exp x : ℝ) : ℂ) ?_) ?_
  · intro h
    simp only [Complex.ofReal_eq_zero] at h
    exact (Real.exp_pos x).ne' h
  · intro x y hxy
    have h : ((Real.exp x : ℝ) : ℂ) = ((Real.exp y : ℝ) : ℂ) :=
      congrArg (fun u : ℂˣ => (u : ℂ)) hxy
    have h' : Real.exp x = Real.exp y := Complex.ofReal_injective h
    exact Real.exp_strictMono.injective h'

/-- `Multiplicative ℤ →* ℂˣ` 无限：它与 `ℂˣ` 一一对应（`zpowersHom`）。 -/
theorem infinite_zpowers_hom_complex : Infinite (Multiplicative ℤ →* ℂˣ) := by
  haveI : Infinite ℂˣ := infinite_units_complex
  exact Infinite.of_injective (zpowersHom ℂˣ) (zpowersHom ℂˣ).injective

/-- **`J/P_𝔮` 的特征集不可能有限**：该群无限，`G →* ℂˣ` 因而无限。

证明：`J/P_𝔮` 有到 `Multiplicative ℤ` 的满射 `countQuot`，把 `ℤ →* ℂˣ` 拖回
就得到无限多个特征；而 `Fintype` 会迫使它们有限。 -/
theorem infinite_rayCharCorrect_of_ne (q : Ideal (𝓞 K))
    (hbot : q ≠ ⊥) (htop : q ≠ ⊤) : Infinite (RayCharCorrect K q) := by
  obtain ⟨p, hp⟩ := exists_prime_dvd_of_ne_bot_ne_top K q hbot htop
  haveI : Infinite (Multiplicative ℤ →* ℂˣ) := infinite_zpowers_hom_complex
  -- 满射上的拉回是单射：`f ↦ f ∘ countQuot`。
  have hinj : Function.Injective
      (fun f : Multiplicative ℤ →* ℂˣ => f.comp (countQuot K q p hp)) := by
    intro f g hfg
    refine MonoidHom.ext fun m => ?_
    obtain ⟨x, rfl⟩ := countQuot_surjective K q p hp m
    exact DFunLike.congr_fun hfg x
  exact Infinite.of_injective (fun f : Multiplicative ℤ →* ℂˣ =>
    f.comp (countQuot K q p hp)) hinj

/-- **`J/P_𝔮` 的特征集不可能有限**（`Fintype` 版本）：与上一条等价。 -/
theorem not_fintype_rayCharCorrect_of_ne (q : Ideal (𝓞 K))
    (hbot : q ≠ ⊥) (htop : q ≠ ⊤) : ¬ Nonempty (Fintype (RayCharCorrect K q)) := by
  rintro ⟨hFt⟩
  letI := hFt
  haveI : Finite (RayCharCorrect K q) := Finite.of_fintype _
  exact (infinite_rayCharCorrect_of_ne K q hbot htop).false

/-- **新定义的特征集确实有限**（与上一条对照：新版本不空洞）。 -/
theorem finite_rayCharStd_nonvacuous (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Finite (RayCharStd K q) :=
  finite_rayCharStd K q hq

/-- **标准定义的特征集 `Fintype` 确实存在**（`J/P_𝔮` 下这是不可能的）。 -/
theorem nonempty_fintype_rayCharStd' (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    Nonempty (Fintype (RayCharStd K q)) :=
  nonempty_fintype_rayCharStd K q hq

/-- **`theorem_1_1_final_correct` 的 `hfin` 在 `q ∉ {0,1}` 上不可满足**：`J/P_𝔮` 无限。 -/
theorem not_rayClassFiniteCorrect_of_ne (q : Ideal (𝓞 K))
    (hbot : q ≠ ⊥) (htop : q ≠ ⊤) : ¬ RayClassFiniteCorrect K q :=
  (infinite_rayClassGroupCorrect_of_ne K q hbot htop).not_finite

/-- **`theorem_1_1_final_correct` 的假设包是矛盾的**：该定理同时要求
`hfin : ∀ q, RayClassFiniteCorrect K q` 与 `hFt : ∀ q, Fintype (RayCharCorrect K q)`；
而在每个 `q ∉ {0,1}` 上这两条都不成立。所以那条定理是**空洞真**的
（结论根本没有被要求为真）。 -/
theorem rayClassFiniteCorrect_hypotheses_inconsistent (q : Ideal (𝓞 K))
    (hbot : q ≠ ⊥) (htop : q ≠ ⊤) :
    ¬ (RayClassFiniteCorrect K q ∧ Nonempty (Fintype (RayCharCorrect K q))) := by
  rintro ⟨_hfin, hFt⟩
  exact not_fintype_rayCharCorrect_of_ne K q hbot htop hFt

/-! ## 七、公理审计

预期只出现 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`，
**不出现 `sorryAx`**——本文件没有用任何 `sorry` / `admit` / 自定义公理。 -/

#print axioms instFiniteMonoidHomUnitsComplex
#print axioms finite_rayCharStd_of_finite
#print axioms nonempty_fintype_rayCharStd
#print axioms rayClassOfIdealStd
#print axioms pinnedWStd
#print axioms pinnedWStd_apply
#print axioms norm_pinnedWStd_le_one
#print axioms mem_nonPrincipalCharsStd
#print axioms SKStd_eq_sum
#print axioms Theorem11StdEstimates
#print axioms theorem_1_1_std_of_estimates
#print axioms theorem_1_1_std_of_estimates_full
#print axioms theorem_1_1_std_of_pointwise
#print axioms infinite_units_complex
#print axioms infinite_zpowers_hom_complex
#print axioms infinite_rayCharCorrect_of_ne
#print axioms not_fintype_rayCharCorrect_of_ne
#print axioms not_rayClassFiniteCorrect_of_ne
#print axioms rayClassFiniteCorrect_hypotheses_inconsistent
#print axioms mainTermStd_eq_hzeta_minus_eta
#print axioms mainTermStd_eq_prod_form

end RayClassHeckeMoment
