import Mathlib.Tactic
import RayClassHeckeMoment.MCDict
import RayClassHeckeMoment.ModuleEUncond

/-! # `ClassCountBridge`：逐射线类的理想计数与 `MC` 的桥接 -/
/-!
# 逐射线类的理想计数与 `MC` 的桥接

本文件把「按射线类分组、按范数截断的理想计数」这条链打通：

`classCountStd`（标准射线类群上的计数）＝ `MC`（`MC` 是同一个集合的另一种写法）。

核心是 `classCountStd_eq_MC`：对每个非零理想 `𝔟`（与 `𝔮` 互素），
固定 `𝔟` 所在的射线类后按范数截断计数，等于 `MC` 在对应类上的值。
几条小引理分别负责：

* `unitToFrac`：把理想看成主分式理想单位；
* `classOfIdealStd_eq_some` / `exists_of_classOfIdealStd_eq_some`：`classOfIdealStd` 的拆解；
* `rayClassOfIdealStd_eq_iff_rayClassOfIdeal_eq`：标准射线类群与 `J/P_𝔮` 的类比较；
* `count_spanSingleton_eq_zero_of_isOneMod`：`IsOneMod` 的赋值条件给出 `spanSingleton` 的计数为零；
* `natCard_subtype_mem_finset`：`Finset.card` 与 `Nat.card` 的桥；
* `MCIdealSetStd` 一族：把集合改写成可计数的子类型。

注意：文件里出现的 `rayClassOfIdeal` 走的是 `RayClassCorrect` 里的 `J/P_𝔮`。
那个群是**无限群**，最终定理不走这条线；这里只用它与现有接口对接。
-/

universe u_1 u_2 u_3
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
namespace RayClassHeckeMoment

/-- 把非零理想 `I` 看成主分式理想，并作为分式理想的单位。 -/
noncomputable def unitToFrac : {K : Type u_1} →
  [_inst : Field K] →
    [NumberField K] →
      (I : Ideal (NumberField.RingOfIntegers K)) →
        I ≠ 0 → FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K :=
fun {K} [Field K] [NumberField K] I hI => ↑(toFractionalIdealUnit K I hI)

/-- `unitToFrac I hI` 展开后就是理想 `I` 本身（作为分式理想）。 -/
theorem unitToFrac_eq : ∀ {K : Type u_1} [_inst : Field K] [_inst_1 : NumberField K]
  (I : Ideal (NumberField.RingOfIntegers K)) (hI : I ≠ 0), unitToFrac I hI = ↑I :=
fun {K} [Field K] [NumberField K] I hI => coe_fracUnit I hI

/-- 非零理想对应的主分式理想不为零。 -/
theorem unitToFrac_ne_zero : ∀ {K : Type u_1} [_inst : Field K] [_inst_1 : NumberField K]
  (I : Ideal (NumberField.RingOfIntegers K)) (hI : I ≠ 0), unitToFrac I hI ≠ 0 :=
fun {K} [Field K] [NumberField K] I hI =>
  Eq.mpr (id (congrArg (fun _a => _a ≠ 0) (unitToFrac_eq I hI)))
    (FractionalIdeal.coeIdeal_ne_zero.mpr (id hI))

/-- `toFractionalIdealUnit` 与所用的非零性证明无关。 -/
theorem toFractionalIdealUnit_eq_of_proof : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (I : Ideal (NumberField.RingOfIntegers K)) (hI hI' : I ≠ 0),
  toFractionalIdealUnit K I hI = toFractionalIdealUnit K I hI' :=
fun {K} [Field K] [NumberField K] I hI hI' =>
  Units.ext (Eq.trans (coe_fracUnit I hI) (Eq.symm (coe_fracUnit I hI')))

/-- 标准射线类群里的类与非零性/互素性证明的选取无关。 -/
theorem rayClassOfIdealStd_eq_of_proof : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q I : Ideal (NumberField.RingOfIntegers K)) (hI hI' : I ≠ 0)
  (hc : IsCoprimeTo K q (unitToFrac I hI))
  (hc' : IsCoprimeTo K q (unitToFrac I hI')),
  rayClassOfIdealStd K q I hI hc = rayClassOfIdealStd K q I hI' hc' :=
fun {K} [Field K] [NumberField K] q I hI hI' hc hc' =>
  have hsub : (⟨toFractionalIdealUnit K I hI, hc⟩ : ↥(Ifrac K q)) =
      ⟨toFractionalIdealUnit K I hI', hc'⟩ := by
    apply Subtype.ext
    exact toFractionalIdealUnit_eq_of_proof I hI hI'
  congrArg (fun x : ↥(Ifrac K q) => (↑x : rayClassGroupStd K q)) hsub

/-- 若 `I ≠ 0` 且与 `𝔮` 互素，则 `classOfIdealStd K q I = some (rayClassOfIdealStd …)`。 -/
theorem classOfIdealStd_eq_some : ∀ {K : Type u_1} [_inst : Field K] [_inst_1 : NumberField K]
  (q I : Ideal (NumberField.RingOfIntegers K)) (hI : I ≠ 0)
  (hc : IsCoprimeTo K q (unitToFrac I hI)),
  classOfIdealStd K q I = some (rayClassOfIdealStd K q I hI hc) :=
fun {K} [Field K] [NumberField K] q I hI hc =>
  id
    (Eq.mpr
      (id
        (congrArg (fun _a => _a = some (rayClassOfIdealStd K q I hI hc))
          (dif_pos (Exists.intro hI hc))))
      (Eq.refl
        (some
          (rayClassOfIdealStd K q I
            (classOfIdealStd._proof_1 K q I (Exists.intro hI hc))
            (classOfIdealStd._proof_2 K q I (Exists.intro hI hc))))))

/-- `classOfIdealStd K q I = some C` 时，可以取出非零性与互素性证明，并把类写成 `rayClassOfIdealStd`。 -/
theorem exists_of_classOfIdealStd_eq_some : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q I : Ideal (NumberField.RingOfIntegers K)) (C : rayClassGroupStd K q),
  classOfIdealStd K q I = some C →
    ∃ (hI : I ≠ 0) (hc : IsCoprimeTo K q (unitToFrac I hI)),
      rayClassOfIdealStd K q I hI hc = C :=
fun {K} [Field K] [NumberField K] q I C hcls =>
  if hex : ∃ (hI : I ≠ 0), IsCoprimeTo K q ↑(toFractionalIdealUnit K I hI) then
    Exists.intro (Exists.choose hex)
      (Exists.intro (Exists.choose_spec hex)
        (Option.some.inj (Eq.mp (congrFun' (congrArg Eq (dif_pos hex)) (some C)) hcls)))
  else
    False.elim
      (Eq.mp
        (Eq.trans (congrFun' (congrArg Eq (dif_neg hex)) (some C))
          (eq_false' fun h => False.elim (noConfusion_of_Nat Option.ctorIdx h)))
        hcls)

/-- 标准射线类群里的相等与 `J/P_𝔮` 里的相等是同一件事。 -/
theorem rayClassOfIdealStd_eq_iff_rayClassOfIdeal_eq : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥)
  (hb' : IsCoprimeTo K q (unitToFrac b hb))
  {I : Ideal (NumberField.RingOfIntegers K)} (hI : I ≠ 0)
  (hcI : IsCoprimeTo K q (unitToFrac I hI)),
  rayClassOfIdealStd K q I hI hcI = rayClassOfIdealStd K q b hb hb' ↔
    rayClassOfIdeal K q I = rayClassOfIdeal K q b :=
fun {K} [Field K] [NumberField K] q b hb hb' {I} hI hcI =>
  id
    (Eq.mpr
      (id
        (congrArg
          (fun _a =>
            rayClassOfIdealStd K q I hI hcI =
                rayClassOfIdealStd K q b hb hb' ↔
              _a = rayClassOfIdeal K q b)
          (have this := rayClassOfIdeal_of_ne_zero q I hI;
          this)))
      (Eq.mpr
        (id
          (congrArg
            (fun _a =>
              rayClassOfIdealStd K q I hI hcI =
                  rayClassOfIdealStd K q b hb hb' ↔
                (QuotientGroup.mk (toFractionalIdealUnit K I hI) : rayClassGroupCorrect K q) = _a)
            (have this := rayClassOfIdeal_of_ne_zero q b hb;
            this)))
        (Iff.intro
          (fun h =>
            Eq.mpr (id (congrArg (fun _a => _a) (propext QuotientGroup.eq)))
              (Subgroup.mem_subgroupOf.mp (Eq.mp (congrArg (fun _a => _a) (propext QuotientGroup.eq)) h)))
          (fun h =>
            Eq.mpr (id (congrArg (fun _a => _a) (propext QuotientGroup.eq)))
              (Subgroup.mem_subgroupOf.mpr (Eq.mp (congrArg (fun _a => _a) (propext QuotientGroup.eq)) h))))))

/-- `IsOneMod` 的赋值条件推出：`spanSingleton α` 在每个 `𝔭 ∣ 𝔮` 处的计数为零。 -/
theorem count_spanSingleton_eq_zero_of_isOneMod : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q : Ideal (NumberField.RingOfIntegers K)) {α : K},
  α ≠ 0 →
    IsOneMod K q α →
      ∀ (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
        p.asIdeal ∣ q →
          FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K)) α) =
            0 :=
fun {K} [Field K] [NumberField K] _q {α} hα0 hα p hp =>
  have hsp := rfl;
  Eq.mpr (id (congrArg (fun _a => FractionalIdeal.count K p _a = 0) hsp))
    (Eq.mpr (id (congrArg (fun _a => _a = 0) (count_principalUnit K p (Units.mk0 α hα0))))
      (have hval := id (hα p hp).left;
      have hcoe :=
        Eq.mpr
          (id
            (congrArg (fun _a => _a = 1) (IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq p (Units.mk0 α hα0))))
          (Eq.mpr (id (congrArg (fun _a => _a = 1) hval)) (Eq.refl 1));
      have hone := WithZero.coe_inj.mp hcoe;
      Eq.mpr (id (congrArg (fun _a => -Multiplicative.toAdd _a = 0) hone))
        (of_eq_true (Eq.trans (congrFun' (congrArg Eq neg_zero) 0) (eq_self 0)))))

/-- `J/P_𝔮` 中类相等时，`unitToFrac I hI` 与 `𝔮` 互素。 -/
theorem isCoprimeTo_unitToFrac_of_rayClass_eq : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥),
  IsCoprimeTo K q (unitToFrac b hb) →
    ∀ {I : Ideal (NumberField.RingOfIntegers K)} (hI : I ≠ 0),
      rayClassOfIdeal K q I = rayClassOfIdeal K q b →
        IsCoprimeTo K q (unitToFrac I hI) :=
fun {K} [Field K] [NumberField K] q b hb hb' {_I} hI h =>
  Exists.casesOn (exists_alpha_of_rayClass_eq q b hb hI h) fun _α h =>
    And.casesOn h fun hα0 right =>
      And.casesOn right fun hα hcoe =>
        have hcoe' := hcoe;
        fun p hp =>
        have hS0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα0;
        have hB0 := unitToFrac_ne_zero b (id hb);
        have hBcount := hb' p hp;
        Eq.mpr (id (congrArg (fun _a => FractionalIdeal.count K p _a = 0) hcoe'))
          (Eq.mpr (id (congrArg (fun _a => _a = 0) (FractionalIdeal.count_mul K p hS0 hB0)))
            (Eq.mpr
              (id
                (congrArg (fun _a => _a + FractionalIdeal.count K p (unitToFrac b hb) = 0)
                  (count_spanSingleton_eq_zero_of_isOneMod q hα0 hα p hp)))
              (Eq.mpr (id (congrArg (fun _a => 0 + _a = 0) hBcount))
                (Eq.mpr (id (congrArg (fun _a => _a = 0) (add_zero 0))) (Eq.refl 0)))))

/-- `Finset.card` 与子类型的 `Nat.card` 相同。 -/
theorem natCard_subtype_mem_finset : ∀ {α : Type u_2} (s : Finset α), Nat.card ↥s = s.card :=
fun {_α} s =>
  Eq.mpr (id (congrArg (fun _a => _a = s.card) Nat.card_eq_fintype_card))
    (Eq.mpr (id (congrArg (fun _a => _a = s.card) (Fintype.card_coe s))) (Eq.refl s.card))

/-- 一个理想落在按 `classOfIdealStd` 过滤的集合里，等价于它非零、与 `𝔟` 同类、范数不超过 `N`。 -/
theorem mem_filter_classOfIdealStd_iff : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥),
  IsCoprimeTo K q (unitToFrac b hb) →
    ∀ (N : ℕ) (I : Ideal (NumberField.RingOfIntegers K)),
      I ∈
          {I ∈ idealsUpTo K N |
            classOfIdealStd K q I = classOfIdealStd K q b} ↔
        I ≠ 0 ∧
          rayClassOfIdeal K q I = rayClassOfIdeal K q b ∧
            ↑(Ideal.absNorm I) ≤ ↑N :=
fun {K} [Field K] [NumberField K] q b hb hb' _N I =>
  have hbcls := classOfIdealStd_eq_some q b hb hb';
  {
    mp := fun hmem =>
      And.casesOn
        (Eq.mp
          (congrArg
            (fun _a => _a ∧ classOfIdealStd K q I = classOfIdealStd K q b)
            (propext (mem_idealsUpTo K)))
          (Eq.mp (congrArg (fun _a => _a) (propext Finset.mem_filter)) hmem))
        fun left hcls =>
        And.casesOn left fun hI0 hN =>
          have hcls' :=
            Eq.mpr (id (congrArg (fun _a => _a = some (rayClassOfIdealStd K q b hb hb')) hcls))
              (Eq.mpr (id (congrArg (fun _a => _a = some (rayClassOfIdealStd K q b hb hb')) hbcls))
                (Eq.refl (some (rayClassOfIdealStd K q b hb hb'))));
          Exists.casesOn
            (exists_of_classOfIdealStd_eq_some q I
              (rayClassOfIdealStd K q b hb hb') hcls')
            fun hI h =>
            Exists.casesOn h fun hcI hEq =>
              have hold := (rayClassOfIdealStd_eq_iff_rayClassOfIdeal_eq q b hb hb' hI hcI).mp hEq;
              ⟨hI0, ⟨hold, cast (Eq.symm Nat.cast_le._simp_1) hN⟩⟩,
    mpr := fun a =>
      And.casesOn a fun hI right =>
        And.casesOn right fun hold hN =>
          Eq.mpr (id (congrArg (fun _a => _a) (propext Finset.mem_filter)))
            (Eq.mpr
              (id
                (congrArg
                  (fun _a => _a ∧ classOfIdealStd K q I = classOfIdealStd K q b)
                  (propext (mem_idealsUpTo K))))
              ⟨⟨hI, cast Nat.cast_le._simp_1 hN⟩,
                have hcI := isCoprimeTo_unitToFrac_of_rayClass_eq q b hb hb' hI hold;
                Eq.mpr
                  (id
                    (congrArg (fun _a => _a = classOfIdealStd K q b)
                      (classOfIdealStd_eq_some q I hI hcI)))
                  (Eq.mpr
                    (id (congrArg (fun _a => some (rayClassOfIdealStd K q I hI hcI) = _a) hbcls))
                    (congrArg some
                      ((rayClassOfIdealStd_eq_iff_rayClassOfIdeal_eq q b hb hb' hI hcI).mpr
                        hold)))⟩) }

/-- 按 `classOfIdealStd` 过滤后的计数等于 `MC`。 -/
theorem card_filter_classOfIdealStd_eq_MC : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥),
  IsCoprimeTo K q (unitToFrac b hb) →
    ∀ (N : ℕ),
      {I ∈ idealsUpTo K N |
            classOfIdealStd K q I = classOfIdealStd K q b}.card =
        MC q (rayClassOfIdeal K q b) ↑N :=
fun {K} [Field K] [NumberField K] q b hb hb' N =>
  Eq.mpr
    (id
      (congrArg (fun _a => _a = MC q (rayClassOfIdeal K q b) ↑N)
        (Eq.symm
          (natCard_subtype_mem_finset
            ({I ∈ idealsUpTo K N |
              classOfIdealStd K q I = classOfIdealStd K q b})))))
    (Eq.mpr
      (id
        (congrArg (fun _a => _a = MC q (rayClassOfIdeal K q b) ↑N)
          (have this :=
            Nat.card_congr
              (Equiv.subtypeEquivRight fun I => mem_filter_classOfIdealStd_iff q b hb hb' N I);
          this)))
      (by
        simp only [MC]
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun a => by simp [Nat.cast_le]))))

/-- 由 `classOfIdealStd_eq_some` 形式的展开推出逐类计数等于 `MC`。 -/
theorem classCountStd_eq_MC_of_classOfIdealStd_eq_some : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥),
  IsCoprimeTo K q (unitToFrac b hb) →
    ∀ {C : rayClassGroupStd K q},
      classOfIdealStd K q b = some C →
        ∀ (N : ℕ),
          classCountStd K q C N =
            MC q (rayClassOfIdeal K q b) ↑N :=
fun {K} [Field K] [NumberField K] q b hb hb' {_C} hC N =>
  id
    (Eq.mpr
      (id
        (congrArg
          (fun _a =>
            {I ∈ idealsUpTo K N | classOfIdealStd K q I = _a}.card =
              MC q (rayClassOfIdeal K q b) ↑N)
          (Eq.symm hC)))
      (card_filter_classOfIdealStd_eq_MC q b hb hb' N))

/-- **核心结论**：标准射线类群上的逐类计数等于 `MC`。 -/
theorem classCountStd_eq_MC : ∀ {K : Type u_1} [_inst : Field K] [_inst_1 : NumberField K]
  (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥) (hcop : IsCoprime b q) (N : ℕ),
  classCountStd K q
      (rayClassOfIdealStd K q b hb (isCoprimeTo_of_isCoprime q b hb hcop)) N =
    MC q (rayClassOfIdeal K q b) ↑N :=
fun {K} [Field K] [NumberField K] q b hb hcop N =>
  classCountStd_eq_MC_of_classOfIdealStd_eq_some q b hb
    (isCoprimeTo_of_isCoprime q b hb hcop)
    (classOfIdealStd_eq_some q b hb (isCoprimeTo_of_isCoprime q b hb hcop)) N

/-- `classCountStd_eq_MC` 的互素性前提版本。 -/
theorem classCountStd_eq_MC_of_isCoprimeTo : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥)
  (hc : IsCoprimeTo K q (unitToFrac b hb)) (N : ℕ),
  classCountStd K q (rayClassOfIdealStd K q b hb hc) N =
    MC q (rayClassOfIdeal K q b) ↑N :=
fun {K} [Field K] [NumberField K] q b hb hc N =>
  classCountStd_eq_MC_of_classOfIdealStd_eq_some q b hb hc
    (classOfIdealStd_eq_some q b hb hc) N

/-- `MCIdealSetStd`：用 `classOfIdealStd` 描述的、可计数的理想子类型。 -/
noncomputable def MCIdealSetStd : {K : Type u_1} →
  [_inst : Field K] →
    [NumberField K] → Ideal (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K) → ℝ → Type u_1 :=
fun {K} [Field K] [NumberField K] q b x =>
  { a //
    a ≠ 0 ∧
      classOfIdealStd K q a = classOfIdealStd K q b ∧ ↑(Ideal.absNorm a) ≤ x }

/-- 标准射线类相等与 `J/P_𝔮` 类相等互相转化。 -/
theorem classOfIdealStd_eq_iff_rayClassOfIdeal_eq : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥),
  IsCoprimeTo K q (unitToFrac b hb) →
    ∀ {a : Ideal (NumberField.RingOfIntegers K)},
      a ≠ 0 →
        (classOfIdealStd K q a = classOfIdealStd K q b ↔
          rayClassOfIdeal K q a = rayClassOfIdeal K q b) :=
fun {K} [Field K] [NumberField K] q b hb hb' {a} ha =>
  have hbcls := classOfIdealStd_eq_some q b hb hb';
  {
    mp := fun h =>
      have h' :=
        Eq.mpr (id (congrArg (fun _a => _a = some (rayClassOfIdealStd K q b hb hb')) h))
          (Eq.mpr (id (congrArg (fun _a => _a = some (rayClassOfIdealStd K q b hb hb')) hbcls))
            (Eq.refl (some (rayClassOfIdealStd K q b hb hb'))));
      Exists.casesOn
        (exists_of_classOfIdealStd_eq_some q a (rayClassOfIdealStd K q b hb hb')
          h')
        fun ha' h =>
        Exists.casesOn h fun hca hEq =>
          (rayClassOfIdealStd_eq_iff_rayClassOfIdeal_eq q b hb hb' ha' hca).mp hEq,
    mpr := fun h =>
      have hca := isCoprimeTo_unitToFrac_of_rayClass_eq q b hb hb' ha h;
      Eq.mpr
        (id
          (congrArg (fun _a => _a = classOfIdealStd K q b)
            (classOfIdealStd_eq_some q a ha hca)))
        (Eq.mpr (id (congrArg (fun _a => some (rayClassOfIdealStd K q a ha hca) = _a) hbcls))
          (congrArg some
            ((rayClassOfIdealStd_eq_iff_rayClassOfIdeal_eq q b hb hb' ha hca).mpr h))) }

/-- `MCIdealSetStd` 与 `MCIdealSet` 是同一个集合：两者的条件只差
`classOfIdealStd` 与 `rayClassOfIdeal` 的相等性，而这一条由
`classOfIdealStd_eq_iff_rayClassOfIdeal_eq` 给出。 -/
theorem MCIdealSetStd_equiv_MCIdealSet_iff {K : Type u_1} [Field K] [NumberField K]
    (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥)
    (hb' : IsCoprimeTo K q (unitToFrac b hb)) (x : ℝ) (a : Ideal (NumberField.RingOfIntegers K)) :
    (a ≠ 0 ∧ classOfIdealStd K q a = classOfIdealStd K q b ∧ ↑(Ideal.absNorm a) ≤ x) ↔
      (a ≠ 0 ∧ rayClassOfIdeal K q a = rayClassOfIdeal K q b ∧ ↑(Ideal.absNorm a) ≤ x) := by
  constructor
  · rintro ⟨ha, hcls, hN⟩
    exact ⟨ha, (classOfIdealStd_eq_iff_rayClassOfIdeal_eq q b hb hb' ha).mp hcls, hN⟩
  · rintro ⟨ha, hold, hN⟩
    exact ⟨ha, (classOfIdealStd_eq_iff_rayClassOfIdeal_eq q b hb hb' ha).mpr hold, hN⟩

/-- `MCIdealSetStd` 与 `MCIdealSet` 等势（两者是同一个集合）。 -/
noncomputable def MCIdealSetStd_equiv_MCIdealSet : {K : Type u_1} →
  [_inst : Field K] →
    [_inst_1 : NumberField K] →
      (q b : Ideal (NumberField.RingOfIntegers K)) →
        (hb : b ≠ ⊥) →
          IsCoprimeTo K q (unitToFrac b hb) →
            (x : ℝ) → MCIdealSetStd q b x ≃ MCIdealSet q b x :=
fun {K} [Field K] [NumberField K] q b hb hb' x =>
  Equiv.subtypeEquivRight (fun a => MCIdealSetStd_equiv_MCIdealSet_iff q b hb hb' x a)

/-- `MCIdealSetStd` 的基数等于 `MC`。 -/
theorem natCard_MCIdealSetStd_eq_MC : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (hb : b ≠ ⊥),
  IsCoprimeTo K q (unitToFrac b hb) →
    ∀ (x : ℝ),
      Nat.card (MCIdealSetStd q b x) =
        MC q (rayClassOfIdeal K q b) x :=
fun {K} [Field K] [NumberField K] q b hb hb' x =>
  Eq.mpr
    (id
      (congrArg (fun _a => _a = MC q (rayClassOfIdeal K q b) x)
        (Nat.card_congr (MCIdealSetStd_equiv_MCIdealSet q b hb hb' x))))
    (card_MCIdealSet q b x)

/-- `MCIdealSetStd` 的另一个等势表述。 -/
noncomputable def MCIdealSetStd_equiv : {K : Type u_1} →
  [_inst : Field K] →
    [_inst_1 : NumberField K] →
      NumberField.InfinitePlace.nrRealPlaces K = 0 →
        NumberField.InfinitePlace.nrComplexPlaces K = 1 →
          (q b : Ideal (NumberField.RingOfIntegers K)) →
            (hb : b ≠ ⊥) →
              IsCoprimeTo K q (unitToFrac b hb) →
                (x : ℝ) →
                  MCIdealSetStd q b x × ↥(wqUnits q) ≃
                    MCAlphaSet q b hb x :=
fun {K} [Field K] [NumberField K] h1 h2 q b hb hb' x =>
  ((MCIdealSetStd_equiv_MCIdealSet q b hb hb' x).prodCongr
        (Equiv.refl ↥(wqUnits q))).trans
    (MCAlphaSet_equiv h1 h2 q b hb x)

/-- `MCIdealSetStd` 的基数等于过滤集合的 `Finset.card`。 -/
theorem natCard_MCIdealSetStd_eq_filter_card : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)) (N : ℕ),
  Nat.card (MCIdealSetStd q b ↑N) =
    {I ∈ idealsUpTo K N |
        classOfIdealStd K q I = classOfIdealStd K q b}.card :=
fun {K} [Field K] [NumberField K] q b N =>
  Eq.mpr
    (id
      (congrArg (fun _a => Nat.card (MCIdealSetStd q b ↑N) = _a)
        (Eq.symm
          (natCard_subtype_mem_finset
            ({I ∈ idealsUpTo K N |
              classOfIdealStd K q I = classOfIdealStd K q b})))))
    (Nat.card_congr
      (Equiv.subtypeEquivRight fun I =>
        {
          mp := fun a =>
            And.casesOn a fun hI0 right =>
              And.casesOn right fun hP hN =>
                Eq.mpr (id (congrArg (fun _a => _a) (propext Finset.mem_filter)))
                  (Eq.mpr
                    (id
                      (congrArg
                        (fun _a =>
                          _a ∧ classOfIdealStd K q I = classOfIdealStd K q b)
                        (propext (mem_idealsUpTo K))))
                    ⟨⟨hI0, cast Nat.cast_le._simp_1 hN⟩, hP⟩),
          mpr := fun hmem =>
            And.casesOn
              (Eq.mp
                (congrArg
                  (fun _a => _a ∧ classOfIdealStd K q I = classOfIdealStd K q b)
                  (propext (mem_idealsUpTo K)))
                (Eq.mp (congrArg (fun _a => _a) (propext Finset.mem_filter)) hmem))
              fun left hP => And.casesOn left fun hI0 hN => ⟨hI0, ⟨hP, cast (Eq.symm Nat.cast_le._simp_1) hN⟩⟩ }))

/-- `MCIdealSetStd` 的基数等于 `classCountStd`。 -/
theorem natCard_MCIdealSetStd_eq_classCountStd : ∀ {K : Type u_1} [_inst : Field K]
  [_inst_1 : NumberField K] (q b : Ideal (NumberField.RingOfIntegers K)),
  b ≠ ⊥ →
    ∀ {C : rayClassGroupStd K q},
      classOfIdealStd K q b = some C →
        ∀ (N : ℕ), Nat.card (MCIdealSetStd q b ↑N) = classCountStd K q C N :=
fun {K} [Field K] [NumberField K] q b _hb {C} hC N =>
  Eq.mpr
    (id
      (congrArg (fun _a => _a = classCountStd K q C N)
        (natCard_MCIdealSetStd_eq_filter_card q b N)))
    (id
      (Eq.mpr
        (id
          (congrArg
            (fun _a =>
              {I ∈ idealsUpTo K N |
                    classOfIdealStd K q I = classOfIdealStd K q b}.card =
                {I ∈ idealsUpTo K N | classOfIdealStd K q I = _a}.card)
            (Eq.symm hC)))
        (Eq.refl
          {I ∈ idealsUpTo K N |
              classOfIdealStd K q I = classOfIdealStd K q b}.card)))

end RayClassHeckeMoment
