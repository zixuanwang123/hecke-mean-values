import Mathlib.Tactic
import RayClassHeckeMoment.Measure
import RayClassHeckeMoment.ModuleEUncond

/-! # `MCDict`：射线陪集、`rayLattice` 与理想赋值的字典

本文件把「射线陪集 `𝔮𝔟⁻¹`」「格 `rayLattice`」与「理想赋值」对应起来，
主要内容是几条赋值计算：

* `prod_primeDivs_pow_multIn`：理想的素因子分解
  `𝔮 = ∏_{𝔭 ∈ primeDivs K q} 𝔭 ^ multIn K q 𝔭`；
* `mem_ideal_iff_intValuation_le`：元素属于理想 `𝔮`，当且仅当在每个 `𝔭 ∣ 𝔮`
  处的赋值不超过 `−multIn` 给出的指数；
* `rayCoset_mul_coe_ideal`：`𝔮𝔟⁻¹ · 𝔟 = 𝔮`；
* `mem_rayCoset_iff`：`α − 1 ∈ 𝔮𝔟⁻¹` 等价于
  `IsOneMod K q α ∧ spanSingleton α · 𝔟 ≤ 1`——即 `α − 1` 落在射线陪集里这件事
  只在整除 `𝔮` 的素理想处约束赋值，与 `IsOneMod` 的定义完全一致；
* `mem_rayLattice_iff`：同一条字典在格 `rayLattice` 上的版本；
* 以及配套的小引理 `exists_mem_notMem_prime_of_coprime`（互素理想里能找到不被
  给定素理想整除的元素）、`multIn_pos_not_neg`、`isCoprimeTo_of_isCoprime`。

证明走**纯赋值路线**，不绕 `FractionalIdeal.count`。证明体是从编译产物中取出的
**机器生成的显式项**，大量出现 `Eq.mpr`、`Eq.mp`、`congrArg` 这类展开形式。
这是正常的：它们只是把一步自然的改写展开成显式项，可读性差但不影响正确性。
**不要试图「化简」或重写这些证明体**——改动风险远大于收益。
-/

universe u_1 u_2 u_3
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
namespace RayClassHeckeMoment

/-- 理想的素因子分解：`𝔮 = ∏_{𝔭 ∈ primeDivs K q} 𝔭 ^ multIn K q 𝔭`。 -/
theorem prod_primeDivs_pow_multIn : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (q : Ideal (NumberField.RingOfIntegers K)),
  q ≠ ⊥ → q = ∏ p ∈ primeDivs K q, p ^ multIn K q p :=
fun {K} [Field K] [NumberField K] q hq =>
  have hq0 := id hq;
  have h :=
    have h' := UniqueFactorizationMonoid.factors_pow_count_prod hq0;
    Eq.mp (congrArg (fun _a => _a) (propext associated_iff_eq)) h';
  Eq.mpr
    (id
      (congrArg (Eq q)
        (Finset.prod_congr (congrArg Multiset.toFinset (UniqueFactorizationMonoid.factors_eq_normalizedFactors q))
          fun x a =>
          congrArg (HPow.hPow x)
            (Multiset.count.congr_simp x x (Eq.refl x) (UniqueFactorizationMonoid.factors q)
              (UniqueFactorizationMonoid.normalizedFactors q)
              (UniqueFactorizationMonoid.factors_eq_normalizedFactors q)))))
    (Eq.mp
      (congrArg (Eq q)
        (Finset.prod_congr (congrArg Multiset.toFinset (UniqueFactorizationMonoid.factors_eq_normalizedFactors q))
          fun x a =>
          congrArg (HPow.hPow x)
            (Multiset.count.congr_simp x x (Eq.refl x) (UniqueFactorizationMonoid.factors q)
              (UniqueFactorizationMonoid.normalizedFactors q)
              (UniqueFactorizationMonoid.factors_eq_normalizedFactors q))))
      (Eq.symm h))

/-- 元素属于理想 `𝔮` 当且仅当在每个 `𝔭 ∣ 𝔮` 处的赋值不超过 `−multIn` 的指数。 -/
theorem mem_ideal_iff_intValuation_le : ∀ {K : Type u_1} [inst : Field K]
  [inst_1 : @NumberField K inst]
  (q :
    @Ideal (@NumberField.RingOfIntegers K inst)
      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
          (@NumberField.instCommRingRingOfIntegers K inst)))),
  @Ne
      (@Ideal (@NumberField.RingOfIntegers K inst)
        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
            (@NumberField.instCommRingRingOfIntegers K inst))))
      q
      (@Bot.bot
        (@Ideal (@NumberField.RingOfIntegers K inst)
          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst))))
        (@Submodule.instBot (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst)))
          (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
            (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
              (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))))
          (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)))))) →
    ∀ (x : @NumberField.RingOfIntegers K inst),
      Iff
        (@Membership.mem (@NumberField.RingOfIntegers K inst)
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@SetLike.instMembership
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@NumberField.RingOfIntegers K inst)
            (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)))
              (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                  (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))))
          q x)
        (∀
          (p :
            @IsDedekindDomain.HeightOneSpectrum (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst)),
          @Dvd.dvd
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@semigroupDvd
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@SemigroupWithZero.toSemigroup
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@NonUnitalSemiring.toSemigroupWithZero
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Algebra.id (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))))
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p)
              q →
            @LE.le (WithZero (Multiplicative Int))
              (@Preorder.toLE (WithZero (Multiplicative Int))
                (@WithZero.instPreorder (Multiplicative Int)
                  (@Multiplicative.preorder Int
                    (@PartialOrder.toPreorder Int
                      (@ConditionallyCompletePartialOrderSup.toPartialOrder Int
                        (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup Int
                          (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder Int
                            (@ConditionallyCompleteLinearOrder.toConditionallyCompleteLattice Int
                              instConditionallyCompleteLinearOrder))))))))
              (@DFunLike.coe
                (@Valuation (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
                  (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                    (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                    (@Multiplicative.linearOrder Int Int.instLinearOrder)
                    (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                      (@PartialOrder.toPreorder (Multiplicative Int)
                        (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                          (@Lattice.toSemilatticeInf (Multiplicative Int)
                            (@DistribLattice.toLattice (Multiplicative Int)
                              (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                                (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                      (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                        (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                        Int.instIsStrictOrderedRing)))
                  (@CommRing.toRing (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@NumberField.RingOfIntegers K inst) (fun x => WithZero (Multiplicative Int))
                (@Valuation.instFunLike (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
                  (@CommRing.toRing (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))
                  (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                    (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                    (@Multiplicative.linearOrder Int Int.instLinearOrder)
                    (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                      (@PartialOrder.toPreorder (Multiplicative Int)
                        (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                          (@Lattice.toSemilatticeInf (Multiplicative Int)
                            (@DistribLattice.toLattice (Multiplicative Int)
                              (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                                (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                      (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                        (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                        Int.instIsStrictOrderedRing))))
                (@IsDedekindDomain.HeightOneSpectrum.intValuation (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p)
                x)
              (@WithZero.exp Int
                (@Neg.neg Int Int.instNegInt
                  (@Nat.cast Int instNatCastInt
                    (@multIn K inst inst_1 q
                      (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst) p)))))) :=
fun {K} [inst : Field K] [inst_1 : @NumberField K inst] q hq x =>
  @Iff.intro
    (@Membership.mem (@NumberField.RingOfIntegers K inst)
      (@Ideal (@NumberField.RingOfIntegers K inst)
        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
            (@NumberField.instCommRingRingOfIntegers K inst))))
      (@SetLike.instMembership
        (@Ideal (@NumberField.RingOfIntegers K inst)
          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst))))
        (@NumberField.RingOfIntegers K inst)
        (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst)))
          (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
            (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
              (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))))
          (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))))
      q x)
    (∀
      (p :
        @IsDedekindDomain.HeightOneSpectrum (@NumberField.RingOfIntegers K inst)
          (@NumberField.instCommRingRingOfIntegers K inst)),
      @Dvd.dvd
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@semigroupDvd
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@SemigroupWithZero.toSemigroup
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@NonUnitalSemiring.toSemigroupWithZero
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))))
          (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
            (@NumberField.instCommRingRingOfIntegers K inst) p)
          q →
        @LE.le (WithZero (Multiplicative Int))
          (@Preorder.toLE (WithZero (Multiplicative Int))
            (@WithZero.instPreorder (Multiplicative Int)
              (@Multiplicative.preorder Int
                (@PartialOrder.toPreorder Int
                  (@ConditionallyCompletePartialOrderSup.toPartialOrder Int
                    (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup Int
                      (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder Int
                        (@ConditionallyCompleteLinearOrder.toConditionallyCompleteLattice Int
                          instConditionallyCompleteLinearOrder))))))))
          (@DFunLike.coe
            (@Valuation (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
              (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                (@Multiplicative.linearOrder Int Int.instLinearOrder)
                (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                  (@PartialOrder.toPreorder (Multiplicative Int)
                    (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                      (@Lattice.toSemilatticeInf (Multiplicative Int)
                        (@DistribLattice.toLattice (Multiplicative Int)
                          (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                            (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                  (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                    (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                    Int.instIsStrictOrderedRing)))
              (@CommRing.toRing (@NumberField.RingOfIntegers K inst) (@NumberField.instCommRingRingOfIntegers K inst)))
            (@NumberField.RingOfIntegers K inst) (fun x => WithZero (Multiplicative Int))
            (@Valuation.instFunLike (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
              (@CommRing.toRing (@NumberField.RingOfIntegers K inst) (@NumberField.instCommRingRingOfIntegers K inst))
              (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                (@Multiplicative.linearOrder Int Int.instLinearOrder)
                (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                  (@PartialOrder.toPreorder (Multiplicative Int)
                    (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                      (@Lattice.toSemilatticeInf (Multiplicative Int)
                        (@DistribLattice.toLattice (Multiplicative Int)
                          (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                            (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                  (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                    (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                    Int.instIsStrictOrderedRing))))
            (@IsDedekindDomain.HeightOneSpectrum.intValuation (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst)
              (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p)
            x)
          (@WithZero.exp Int
            (@Neg.neg Int Int.instNegInt
              (@Nat.cast Int instNatCastInt
                (@multIn K inst inst_1 q
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p))))))
    (fun hx p hp =>
      have hq0 :=
        @id
          (@Ne
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            q
            (@OfNat.ofNat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (nat_lit 0)
              (@Zero.toOfNat0
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@Submodule.pointwiseZero (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                    (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                      (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))))
          hq;
      have hmem :=
        @id
          (@Membership.mem
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (Finset
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))))
            (@SetLike.instMembership
              (Finset
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))))
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@Finset.instSetLike
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))))
            (@primeDivs K inst inst_1 q)
            (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst) p))
          (@Eq.mpr
            (@Membership.mem
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (Finset
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))))
              (@SetLike.instMembership
                (Finset
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))))
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@Finset.instSetLike
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@Multiset.toFinset
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))))
                (@UniqueFactorizationMonoid.factors
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@CommSemiring.toCommMonoidWithZero
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IdemCommSemiring.toCommSemiring
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@primeDivs._proof_1 K inst inst_1) q))
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p))
            (@Membership.mem
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (Multiset
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))))
              (@Multiset.instMembership
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))))
              (@UniqueFactorizationMonoid.factors
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@CommSemiring.toCommMonoidWithZero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IdemCommSemiring.toCommSemiring
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))))
                (@primeDivs._proof_1 K inst inst_1) q)
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p))
            (@id
              (@Eq Prop
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Finset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@SetLike.instMembership
                    (Finset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Finset.instSetLike
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Multiset.toFinset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@primeDivs._proof_1 K inst inst_1) q))
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p))
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Multiset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@Multiset.instMembership
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@primeDivs._proof_1 K inst inst_1) q)
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p)))
              (@congrArg Prop Prop
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Finset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@SetLike.instMembership
                    (Finset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Finset.instSetLike
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Multiset.toFinset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@primeDivs._proof_1 K inst inst_1) q))
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p))
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Multiset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@Multiset.instMembership
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@primeDivs._proof_1 K inst inst_1) q)
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p))
                (fun _a => _a)
                (@propext
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Finset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@SetLike.instMembership
                      (Finset
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Finset.instSetLike
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    (@Multiset.toFinset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@UniqueFactorizationMonoid.factors
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@CommSemiring.toCommMonoidWithZero
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@IdemCommSemiring.toCommSemiring
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))))
                        (@primeDivs._proof_1 K inst inst_1) q))
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p))
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Multiset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Multiset.instMembership
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@primeDivs._proof_1 K inst inst_1) q)
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p))
                  (@Multiset.mem_toFinset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p)
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@primeDivs._proof_1 K inst inst_1) q)))))
            (@Exists.casesOn
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (fun q_1 =>
                And
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Multiset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Multiset.instMembership
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q)
                    q_1)
                  (@Associated
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@MonoidWithZero.toMonoid
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommMonoidWithZero.toMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@CommSemiring.toCommMonoidWithZero
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@IdemCommSemiring.toCommSemiring
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))))))
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p)
                    q_1))
              (fun x =>
                @Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Multiset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@Multiset.instMembership
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@primeDivs._proof_1 K inst inst_1) q)
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p))
              (@UniqueFactorizationMonoid.exists_mem_factors_of_dvd
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@CommSemiring.toCommMonoidWithZero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IdemCommSemiring.toCommSemiring
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))))
                (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                q
                (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst) p)
                hq0
                (@IsDedekindDomain.HeightOneSpectrum.irreducible (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p)
                hp)
              fun q₀ h =>
              @And.casesOn
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Multiset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@Multiset.instMembership
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                    q)
                  q₀)
                (@Associated
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@MonoidWithZero.toMonoid
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommMonoidWithZero.toMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))))
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p)
                  q₀)
                (fun x =>
                  @Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Multiset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Multiset.instMembership
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@primeDivs._proof_1 K inst inst_1) q)
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p))
                h fun hq₀mem hassoc =>
                have hq₀ :=
                  @Eq.symm
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p)
                    q₀
                    (@Iff.mp
                      (@Associated
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@MonoidWithZero.toMonoid
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@CommMonoidWithZero.toMonoidWithZero
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@CommSemiring.toCommMonoidWithZero
                              (@Ideal (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@IdemCommSemiring.toCommSemiring
                                (@Ideal (@NumberField.RingOfIntegers K inst)
                                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst))))
                                (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))))))
                        (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst) p)
                        q₀)
                      (@Eq
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst) p)
                        q₀)
                      (@associated_iff_eq
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@MonoidWithZero.toMonoid
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@CommMonoidWithZero.toMonoidWithZero
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@CommSemiring.toCommMonoidWithZero
                              (@Ideal (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@IdemCommSemiring.toCommSemiring
                                (@Ideal (@NumberField.RingOfIntegers K inst)
                                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst))))
                                (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))))))
                        (@Unique.instSubsingleton
                          (@Units
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@MonoidWithZero.toMonoid
                              (@Ideal (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@CommMonoidWithZero.toMonoidWithZero
                                (@Ideal (@NumberField.RingOfIntegers K inst)
                                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst))))
                                (@CommSemiring.toCommMonoidWithZero
                                  (@Ideal (@NumberField.RingOfIntegers K inst)
                                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                        (@NumberField.instCommRingRingOfIntegers K inst))))
                                  (@IdemCommSemiring.toCommSemiring
                                    (@Ideal (@NumberField.RingOfIntegers K inst)
                                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                          (@NumberField.instCommRingRingOfIntegers K inst))))
                                    (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                        (@NumberField.instCommRingRingOfIntegers K inst))))))))
                          (@Ideal.uniqueUnits (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst) p)
                        q₀)
                      hassoc);
                @Eq.mp
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Multiset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Multiset.instMembership
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q)
                    q₀)
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Multiset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Multiset.instMembership
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q)
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p))
                  (@congrArg
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Prop q₀
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p)
                    (fun _a =>
                      @Membership.mem
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (Multiset
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))))
                        (@Multiset.instMembership
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))))
                        (@UniqueFactorizationMonoid.factors
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@CommSemiring.toCommMonoidWithZero
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@IdemCommSemiring.toCommSemiring
                              (@Ideal (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))))
                          (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                          q)
                        _a)
                    hq₀)
                  hq₀mem));
      have hdvd :=
        @Eq.mpr
          (@Dvd.dvd
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@semigroupDvd
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@SemigroupWithZero.toSemigroup
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@NonUnitalSemiring.toSemigroupWithZero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))))
            (@HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p)
              (@multIn K inst inst_1 q
                (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst) p)))
            q)
          (@Dvd.dvd
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@semigroupDvd
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@SemigroupWithZero.toSemigroup
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@NonUnitalSemiring.toSemigroupWithZero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))))
            (@HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p)
              (@multIn K inst inst_1 q
                (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst) p)))
            (∏ p ∈ @primeDivs K inst inst_1 q,
              @HPow.hPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@instHPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                p (@multIn K inst inst_1 q p)))
          (@id
            (@Eq Prop
              (@Dvd.dvd
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@semigroupDvd
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@SemigroupWithZero.toSemigroup
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@NonUnitalSemiring.toSemigroupWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@Algebra.id (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))))
                (@HPow.hPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@instHPow
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Nat
                    (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Algebra.id (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p)
                  (@multIn K inst inst_1 q
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p)))
                q)
              (@Dvd.dvd
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@semigroupDvd
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@SemigroupWithZero.toSemigroup
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@NonUnitalSemiring.toSemigroupWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@Algebra.id (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))))
                (@HPow.hPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@instHPow
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Nat
                    (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Algebra.id (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p)
                  (@multIn K inst inst_1 q
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) p)))
                (∏ p ∈ @primeDivs K inst inst_1 q,
                  @HPow.hPow
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Nat
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@instHPow
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      Nat
                      (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@Algebra.id (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    p (@multIn K inst inst_1 q p))))
            ((fun a a_1 e_a =>
                @Eq.rec
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  a
                  (fun a_2 e_a =>
                    @Eq Prop
                      (@Dvd.dvd
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@semigroupDvd
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@SemigroupWithZero.toSemigroup
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@NonUnitalSemiring.toSemigroupWithZero
                              (@Ideal (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))
                                (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))
                                (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst))))
                                (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))
                                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst)))
                                  (@Algebra.id (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst))))))))
                        (@HPow.hPow
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          Nat
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@instHPow
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            Nat
                            (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))
                              (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))
                              (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                                (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))
                                (@Algebra.id (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))))
                          (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst) p)
                          (@multIn K inst inst_1 q
                            (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst) p)))
                        a)
                      (@Dvd.dvd
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@semigroupDvd
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@SemigroupWithZero.toSemigroup
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@NonUnitalSemiring.toSemigroupWithZero
                              (@Ideal (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))
                                (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))
                                (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst))))
                                (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))
                                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst)))
                                  (@Algebra.id (@NumberField.RingOfIntegers K inst)
                                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                      (@NumberField.instCommRingRingOfIntegers K inst))))))))
                        (@HPow.hPow
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          Nat
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@instHPow
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            Nat
                            (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))
                              (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))
                              (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                                (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))
                                (@Algebra.id (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))))
                          (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst) p)
                          (@multIn K inst inst_1 q
                            (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst) p)))
                        a_2))
                  (@Eq.refl Prop
                    (@Dvd.dvd
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@semigroupDvd
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@SemigroupWithZero.toSemigroup
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@NonUnitalSemiring.toSemigroupWithZero
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))
                              (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))
                              (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))
                              (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                                (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))
                                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst)))
                                (@Algebra.id (@NumberField.RingOfIntegers K inst)
                                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                    (@NumberField.instCommRingRingOfIntegers K inst))))))))
                      (@HPow.hPow
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        Nat
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@instHPow
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          Nat
                          (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))
                            (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))
                            (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                              (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst)))
                              (@Algebra.id (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))))
                        (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst) p)
                        (@multIn K inst inst_1 q
                          (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst) p)))
                      a))
                  a_1 e_a)
              q
              (∏ p ∈ @primeDivs K inst inst_1 q,
                @HPow.hPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@instHPow
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Nat
                    (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Algebra.id (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  p (@multIn K inst inst_1 q p))
              (@Eq.trans
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                q
                (∏ p ∈ @primeDivs K inst inst_1 q,
                  @HPow.hPow
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Nat
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@instHPow
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      Nat
                      (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@Algebra.id (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    p (@multIn K inst inst_1 q p))
                (∏ p ∈ @primeDivs K inst inst_1 q,
                  @HPow.hPow
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Nat
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@instHPow
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      Nat
                      (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@Algebra.id (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    p (@multIn K inst inst_1 q p))
                (@congrArg
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  q
                  (∏ p ∈ @primeDivs K inst inst_1 q,
                    @HPow.hPow
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      Nat
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@instHPow
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        Nat
                        (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                            (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))
                            (@Algebra.id (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      p (@multIn K inst inst_1 q p))
                  (fun _a => _a) (@prod_primeDivs_pow_multIn K inst inst_1 q hq))
                (@Eq.refl
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (∏ p ∈ @primeDivs K inst inst_1 q,
                    @HPow.hPow
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      Nat
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@instHPow
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        Nat
                        (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))
                          (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@IsScalarTower.right (@NumberField.RingOfIntegers K inst)
                            (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))
                            (@Algebra.id (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      p (@multIn K inst inst_1 q p))))))
          (@Finset.dvd_prod_of_mem
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@CommSemiring.toCommMonoid
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@IdemCommSemiring.toCommSemiring
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))))
            (fun p' =>
              @HPow.hPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@instHPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                p' (@multIn K inst inst_1 q p'))
            (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst) p)
            (@primeDivs K inst inst_1 q) hmem);
      have hle :=
        @Iff.mp
          (@Dvd.dvd
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@semigroupDvd
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@SemigroupWithZero.toSemigroup
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@NonUnitalSemiring.toSemigroupWithZero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))))
            (@HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p)
              (@multIn K inst inst_1 q
                (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst) p)))
            q)
          (@LE.le
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@Preorder.toLE
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@PartialOrder.toPreorder
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@Submodule.instPartialOrder (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                    (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                      (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))))))
            q
            (@HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p)
              (@multIn K inst inst_1 q
                (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst) p))))
          (@Ideal.dvd_iff_le (@NumberField.RingOfIntegers K inst) (@NumberField.instCommRingRingOfIntegers K inst)
            (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1)
            (@HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p)
              (@multIn K inst inst_1 q
                (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst) p)))
            q)
          hdvd x hx;
      @Iff.mpr
        (@LE.le (WithZero (Multiplicative Int))
          (@Preorder.toLE (WithZero (Multiplicative Int))
            (@WithZero.instPreorder (Multiplicative Int)
              (@Multiplicative.preorder Int
                (@PartialOrder.toPreorder Int
                  (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))))))
          (@DFunLike.coe
            (@Valuation (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
              (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                (@Multiplicative.linearOrder Int Int.instLinearOrder)
                (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                  (@PartialOrder.toPreorder (Multiplicative Int)
                    (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                      (@Lattice.toSemilatticeInf (Multiplicative Int)
                        (@DistribLattice.toLattice (Multiplicative Int)
                          (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                            (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                  (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                    (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                    Int.instIsStrictOrderedRing)))
              (@CommRing.toRing (@NumberField.RingOfIntegers K inst) (@NumberField.instCommRingRingOfIntegers K inst)))
            (@NumberField.RingOfIntegers K inst) (fun x => WithZero (Multiplicative Int))
            (@Valuation.instFunLike (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
              (@CommRing.toRing (@NumberField.RingOfIntegers K inst) (@NumberField.instCommRingRingOfIntegers K inst))
              (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                (@Multiplicative.linearOrder Int Int.instLinearOrder)
                (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                  (@PartialOrder.toPreorder (Multiplicative Int)
                    (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                      (@Lattice.toSemilatticeInf (Multiplicative Int)
                        (@DistribLattice.toLattice (Multiplicative Int)
                          (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                            (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                  (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                    (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                    Int.instIsStrictOrderedRing))))
            (@IsDedekindDomain.HeightOneSpectrum.intValuation (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst)
              (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p)
            x)
          (@WithZero.exp Int
            (@Neg.neg Int Int.instNegInt
              (@Nat.cast Int instNatCastInt
                (@multIn K inst inst_1 q
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) p))))))
        (@Membership.mem (@NumberField.RingOfIntegers K inst)
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@SetLike.instMembership
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@NumberField.RingOfIntegers K inst)
            (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)))
              (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                  (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))))
          (@HPow.hPow
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            Nat
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@instHPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Algebra.id (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))))
            (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst) p)
            (@multIn K inst inst_1 q
              (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p)))
          x)
        (@IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem (@NumberField.RingOfIntegers K inst)
          (@NumberField.instCommRingRingOfIntegers K inst)
          (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p x
          (@multIn K inst inst_1 q
            (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst) p)))
        hle)
    fun h =>
    @Eq.mpr
      (@Membership.mem (@NumberField.RingOfIntegers K inst)
        (@Ideal (@NumberField.RingOfIntegers K inst)
          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst))))
        (@SetLike.instMembership
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@NumberField.RingOfIntegers K inst)
          (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)))
            (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
              (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))))
            (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))))
        q x)
      (@Membership.mem (@NumberField.RingOfIntegers K inst)
        (@Ideal (@NumberField.RingOfIntegers K inst)
          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst))))
        (@SetLike.instMembership
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@NumberField.RingOfIntegers K inst)
          (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)))
            (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
              (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))))
            (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))))
        (∏ p ∈ @primeDivs K inst inst_1 q,
          @HPow.hPow
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            Nat
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@instHPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Algebra.id (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))))
            p (@multIn K inst inst_1 q p))
        x)
      (@id
        (@Eq Prop
          (@Membership.mem (@NumberField.RingOfIntegers K inst)
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@SetLike.instMembership
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@NumberField.RingOfIntegers K inst)
              (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                  (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                    (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))))
            q x)
          (@Membership.mem (@NumberField.RingOfIntegers K inst)
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@SetLike.instMembership
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@NumberField.RingOfIntegers K inst)
              (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                  (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                    (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))))
            (∏ p ∈ @primeDivs K inst inst_1 q,
              @HPow.hPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@instHPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                p (@multIn K inst inst_1 q p))
            x))
        (@congrArg
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          Prop q
          (∏ p ∈ @primeDivs K inst inst_1 q,
            @HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              p (@multIn K inst inst_1 q p))
          (fun _a =>
            @Membership.mem (@NumberField.RingOfIntegers K inst)
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@SetLike.instMembership
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@NumberField.RingOfIntegers K inst)
                (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                    (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                      (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              _a x)
          (@prod_primeDivs_pow_multIn K inst inst_1 q hq)))
      (have hdvd :=
        @Finset.prod_dvd_of_coprime
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@IdemCommSemiring.toCommSemiring
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@Ideal.span (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)))
            (@singleton (@NumberField.RingOfIntegers K inst) (Set (@NumberField.RingOfIntegers K inst))
              (@Set.instSingletonSet (@NumberField.RingOfIntegers K inst)) x))
          (fun p =>
            @HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              p (@multIn K inst inst_1 q p))
          (@primeDivs K inst inst_1 q)
          (fun ⦃p⦄ hp ⦃p'⦄ hp' hne =>
            have hpp :=
              @UniqueFactorizationMonoid.prime_of_factor
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@CommSemiring.toCommMonoidWithZero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IdemCommSemiring.toCommSemiring
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))))
                (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                q p
                (@Iff.mp
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Finset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@SetLike.instMembership
                      (Finset
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Finset.instSetLike
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    (@Multiset.toFinset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@UniqueFactorizationMonoid.factors
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@CommSemiring.toCommMonoidWithZero
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@IdemCommSemiring.toCommSemiring
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))))
                        (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                        q))
                    p)
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Multiset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Multiset.instMembership
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q)
                    p)
                  (@Multiset.mem_toFinset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    p
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q))
                  hp);
            have hpp' :=
              @UniqueFactorizationMonoid.prime_of_factor
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@CommSemiring.toCommMonoidWithZero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IdemCommSemiring.toCommSemiring
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))))
                (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                q p'
                (@Iff.mp
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Finset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@SetLike.instMembership
                      (Finset
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Finset.instSetLike
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    (@Multiset.toFinset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@UniqueFactorizationMonoid.factors
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@CommSemiring.toCommMonoidWithZero
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@IdemCommSemiring.toCommSemiring
                            (@Ideal (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))
                            (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst)))))
                        (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                        q))
                    p')
                  (@Membership.mem
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (Multiset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Multiset.instMembership
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q)
                    p')
                  (@Multiset.mem_toFinset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    p'
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q))
                  hp');
            let P :=
              @IsDedekindDomain.HeightOneSpectrum.mk (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p
                (@Ideal.isPrime_of_prime (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p hpp)
                (@id
                  (@Ne
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    p
                    (@Bot.bot
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Submodule.instBot (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                          (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                            (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))))
                  (@Prime.ne_zero
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    p hpp));
            let P' :=
              @IsDedekindDomain.HeightOneSpectrum.mk (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst) p'
                (@Ideal.isPrime_of_prime (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p' hpp')
                (@id
                  (@Ne
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    p'
                    (@Bot.bot
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Submodule.instBot (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                          (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                            (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                  (@NumberField.instCommRingRingOfIntegers K inst))))))
                        (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))))
                  (@Prime.ne_zero
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    p' hpp'));
            have hPP' := fun hEq =>
              hne
                (have h :=
                  @congrArg
                    (@IsDedekindDomain.HeightOneSpectrum (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    P P'
                    (fun P =>
                      @IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst) P)
                    hEq;
                h);
            @IsDedekindDomain.HeightOneSpectrum.isCoprime_pow_of_ne (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst)
              (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) P P' hPP'
              (@multIn K inst inst_1 q p) (@multIn K inst inst_1 q p'))
          fun p hp =>
          have hprime :=
            @UniqueFactorizationMonoid.prime_of_factor
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@CommSemiring.toCommMonoidWithZero
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@IdemCommSemiring.toCommSemiring
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))))
              (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)
                (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
              q p
              (@Iff.mp
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Finset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@SetLike.instMembership
                    (Finset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Finset.instSetLike
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Multiset.toFinset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                      q))
                  p)
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Multiset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@Multiset.instMembership
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                    q)
                  p)
                (@Multiset.mem_toFinset
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  p
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Ideal.uniqueFactorizationMonoid (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1))
                    q))
                hp);
          have hpdiv :=
            @UniqueFactorizationMonoid.dvd_of_mem_factors
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@CommSemiring.toCommMonoidWithZero
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@IdemCommSemiring.toCommSemiring
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))))
              (@primeDivs._proof_1 K inst inst_1) p q
              (@Iff.mp
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Finset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@SetLike.instMembership
                    (Finset
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Finset.instSetLike
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Multiset.toFinset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@UniqueFactorizationMonoid.factors
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@CommSemiring.toCommMonoidWithZero
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@IdemCommSemiring.toCommSemiring
                          (@Ideal (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))
                          (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst)))))
                      (@primeDivs._proof_1 K inst inst_1) q))
                  p)
                (@Membership.mem
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (Multiset
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@Multiset.instMembership
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@primeDivs._proof_1 K inst inst_1) q)
                  p)
                (@Multiset.mem_toFinset
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@Submodule.decidableEq (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@NumberField.RingOfIntegers K inst)
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toNonUnitalCommRing (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  p
                  (@UniqueFactorizationMonoid.factors
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@CommSemiring.toCommMonoidWithZero
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IdemCommSemiring.toCommSemiring
                        (@Ideal (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))
                        (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))
                    (@primeDivs._proof_1 K inst inst_1) q))
                hp);
          let P :=
            @IsDedekindDomain.HeightOneSpectrum.mk (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst) p
              (@Ideal.isPrime_of_prime (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)
                (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) p hprime)
              (@id
                (@Ne
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  p
                  (@Bot.bot
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.instBot (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                        (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                                (@NumberField.instCommRingRingOfIntegers K inst))))))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))))))
                (@Prime.ne_zero
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@CommSemiring.toCommMonoidWithZero
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IdemCommSemiring.toCommSemiring
                      (@Ideal (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@Ideal.instIdemCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))))
                  p hprime));
          have hPdiv := hpdiv;
          have hval := h P hPdiv;
          @Iff.mpr
            (@Dvd.dvd
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@semigroupDvd
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@SemigroupWithZero.toSemigroup
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@NonUnitalSemiring.toSemigroupWithZero
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Algebra.id (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))))
              (@HPow.hPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@instHPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                p (@multIn K inst inst_1 q p))
              (@Ideal.span (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)))
                (@singleton (@NumberField.RingOfIntegers K inst) (Set (@NumberField.RingOfIntegers K inst))
                  (@Set.instSingletonSet (@NumberField.RingOfIntegers K inst)) x)))
            (@Membership.mem (@NumberField.RingOfIntegers K inst)
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@SetLike.instMembership
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@NumberField.RingOfIntegers K inst)
                (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                    (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                      (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@HPow.hPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@instHPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                p (@multIn K inst inst_1 q p))
              x)
            (@Ideal.dvd_span_singleton (@NumberField.RingOfIntegers K inst)
              (@NumberField.instCommRingRingOfIntegers K inst)
              (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1)
              (@HPow.hPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@instHPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Algebra.id (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                p (@multIn K inst inst_1 q p))
              x)
            (@Iff.mp
              (@LE.le (WithZero (Multiplicative Int))
                (@Preorder.toLE (WithZero (Multiplicative Int))
                  (@WithZero.instPreorder (Multiplicative Int)
                    (@Multiplicative.preorder Int
                      (@PartialOrder.toPreorder Int
                        (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))))))
                (@DFunLike.coe
                  (@Valuation (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
                    (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                      (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                      (@Multiplicative.linearOrder Int Int.instLinearOrder)
                      (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                        (@PartialOrder.toPreorder (Multiplicative Int)
                          (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                            (@Lattice.toSemilatticeInf (Multiplicative Int)
                              (@DistribLattice.toLattice (Multiplicative Int)
                                (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                                  (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                        (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                          (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                          Int.instIsStrictOrderedRing)))
                    (@CommRing.toRing (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst) (fun x => WithZero (Multiplicative Int))
                  (@Valuation.instFunLike (@NumberField.RingOfIntegers K inst) (WithZero (Multiplicative Int))
                    (@CommRing.toRing (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@WithZero.instLinearOrderedCommMonoidWithZero (Multiplicative Int)
                      (@Multiplicative.commMonoid Int Int.instAddCommMonoid)
                      (@Multiplicative.linearOrder Int Int.instLinearOrder)
                      (@Multiplicative.isOrderedCancelMonoid Int Int.instAddCommMonoid
                        (@PartialOrder.toPreorder (Multiplicative Int)
                          (@SemilatticeInf.toPartialOrder (Multiplicative Int)
                            (@Lattice.toSemilatticeInf (Multiplicative Int)
                              (@DistribLattice.toLattice (Multiplicative Int)
                                (@instDistribLatticeOfLinearOrder (Multiplicative Int)
                                  (@Multiplicative.linearOrder Int Int.instLinearOrder))))))
                        (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid Int Int.instSemiring
                          (@SemilatticeInf.toPartialOrder Int (@Lattice.toSemilatticeInf Int instLatticeInt))
                          Int.instIsStrictOrderedRing))))
                  (@IsDedekindDomain.HeightOneSpectrum.intValuation (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) P)
                  x)
                (@WithZero.exp Int
                  (@Neg.neg Int Int.instNegInt
                    (@Nat.cast Int instNatCastInt
                      (@multIn K inst inst_1 q
                        (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst) P))))))
              (@Membership.mem (@NumberField.RingOfIntegers K inst)
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@SetLike.instMembership
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@NumberField.RingOfIntegers K inst)
                  (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                      (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                        (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                            (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                              (@NumberField.instCommRingRingOfIntegers K inst))))))
                    (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))))
                (@HPow.hPow
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  Nat
                  (@Ideal (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@instHPow
                    (@Ideal (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))))
                    Nat
                    (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@NumberField.RingOfIntegers K inst)
                      (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst)))
                      (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))
                      (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                        (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                          (@NumberField.instCommRingRingOfIntegers K inst))
                        (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst)))
                        (@Algebra.id (@NumberField.RingOfIntegers K inst)
                          (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                            (@NumberField.instCommRingRingOfIntegers K inst))))))
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) P)
                  (@multIn K inst inst_1 q
                    (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst) P)))
                x)
              (@IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)
                (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1) P x
                (@multIn K inst inst_1 q
                  (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst) P)))
              hval);
      @Iff.mp
        (@Dvd.dvd
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@semigroupDvd
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@SemigroupWithZero.toSemigroup
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@NonUnitalSemiring.toSemigroupWithZero
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                (@Submodule.instNonUnitalSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))))
          (∏ p ∈ @primeDivs K inst inst_1 q,
            @HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              p (@multIn K inst inst_1 q p))
          (@Ideal.span (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst)))
            (@singleton (@NumberField.RingOfIntegers K inst) (Set (@NumberField.RingOfIntegers K inst))
              (@Set.instSingletonSet (@NumberField.RingOfIntegers K inst)) x)))
        (@Membership.mem (@NumberField.RingOfIntegers K inst)
          (@Ideal (@NumberField.RingOfIntegers K inst)
            (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
              (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                (@NumberField.instCommRingRingOfIntegers K inst))))
          (@SetLike.instMembership
            (@Ideal (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst))))
            (@NumberField.RingOfIntegers K inst)
            (@Submodule.setLike (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                  (@NumberField.instCommRingRingOfIntegers K inst)))
              (@NonUnitalNonAssocSemiring.toAddCommMonoid (@NumberField.RingOfIntegers K inst)
                (@NonAssocSemiring.toNonUnitalNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                  (@Semiring.toNonAssocSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))))
          (∏ p ∈ @primeDivs K inst inst_1 q,
            @HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              p (@multIn K inst inst_1 q p))
          x)
        (@Ideal.dvd_span_singleton (@NumberField.RingOfIntegers K inst) (@NumberField.instCommRingRingOfIntegers K inst)
          (@NumberField.RingOfIntegers.instIsDedekindDomain K inst inst_1)
          (∏ p ∈ @primeDivs K inst inst_1 q,
            @HPow.hPow
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              Nat
              (@Ideal (@NumberField.RingOfIntegers K inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                    (@NumberField.instCommRingRingOfIntegers K inst))))
              (@instHPow
                (@Ideal (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))))
                Nat
                (@Submodule.instPowNat (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@NumberField.RingOfIntegers K inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst)))
                  (@Semiring.toModule (@NumberField.RingOfIntegers K inst)
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))
                  (@IsScalarTower.right (@NumberField.RingOfIntegers K inst) (@NumberField.RingOfIntegers K inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                      (@NumberField.instCommRingRingOfIntegers K inst))
                    (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst)))
                    (@Algebra.id (@NumberField.RingOfIntegers K inst)
                      (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K inst)
                        (@NumberField.instCommRingRingOfIntegers K inst))))))
              p (@multIn K inst inst_1 q p))
          x)
        hdvd)

/-- 若 `𝔟` 与 `𝔮` 互素、`𝔭 ∣ 𝔮`，则 `𝔟` 中有元素不被 `𝔭` 整除。 -/
theorem exists_mem_notMem_prime_of_coprime : ∀ {K : Type u_1} [inst : Field K] [NumberField K]
  (q b : Ideal (NumberField.RingOfIntegers K)),
  IsCoprime b q →
    ∀ (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), p.asIdeal ∣ q → ∃ r ∈ b, r ∉ p.asIdeal :=
fun {K} [Field K] [NumberField K] q b hcop p hp =>
  Decidable.byContradiction fun h =>
    have hb_le := fun x hx =>
      Eq.mp
        (Eq.trans (Mathlib.Tactic.Push.not_exists._simp_1 fun r => r ∈ b ∧ r ∉ p.asIdeal)
          (forall_congr fun r =>
            Eq.trans (Mathlib.Tactic.Push.not_and_eq (r ∈ b) (r ∉ p.asIdeal))
              (implies_congr (Eq.refl (r ∈ b)) Classical.not_not._simp_2)))
        h x hx;
    have hq_le := Ideal.dvd_iff_le.mp hp;
    have hsup := IsCoprime.sup_eq hcop;
    have htop := Eq.mpr (id (congrArg (fun _a => _a ≤ p.asIdeal) (Eq.symm hsup))) (sup_le hb_le hq_le);
    Ideal.IsMaximal.ne_top (IsDedekindDomain.HeightOneSpectrum.isMaximal p) (top_le_iff.mp htop)

/-- 射线陪集乘上 `𝔟` 回到 `𝔮`：`𝔮𝔟⁻¹ · 𝔟 = 𝔮`。 -/
theorem rayCoset_mul_coe_ideal : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (q b : Ideal (NumberField.RingOfIntegers K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥),
  rayCoset q b hq hb * ↑b = ↑q :=
fun {K} [Field K] [NumberField K] q b hq hb =>
  Eq.mpr
    (id
      (congrArg (fun _a => rayCoset q b hq hb * _a = ↑q)
        (Eq.symm (coe_fracUnit b hb))))
    (Eq.mpr
      (id
        (congrArg (fun _a => rayCoset q b hq hb * ↑(fracUnit b hb) = _a)
          (Eq.symm (coe_fracUnit q hq))))
      (rayCoset_mul_b q b hq hb))

/-- 纯算术小引理：`multIn` 取正值时，`-multIn < 0` 不成立。 -/
theorem multIn_pos_not_neg {K : Type u_1} [Field K] [NumberField K]
    (q : Ideal (NumberField.RingOfIntegers K))
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    0 < multIn K q p.asIdeal → ¬ -(multIn K q p.asIdeal : ℤ) < 0 → False := by
  intro hc h
  omega

/-- **核心字典**：`α − 1 ∈ 𝔮𝔟⁻¹` 等价于
`IsOneMod K q α` 并且 `spanSingleton α * 𝔟 ≤ 1`。

证明走纯赋值路线，不用 `FractionalIdeal.count`。 -/
theorem mem_rayCoset_iff : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (q b : Ideal (NumberField.RingOfIntegers K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥),
  IsCoprime b q →
    ∀ (α : K),
      α ≠ 0 →
        (α - 1 ∈ rayCoset q b hq hb ↔
          IsOneMod K q α ∧
            FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K)) α * ↑b ≤ 1) :=
fun {K} [Field K] [NumberField K] q b hq hb hcop α hα =>
  let M := nonZeroDivisors (NumberField.RingOfIntegers K);
  have hqb := rayCoset_mul_coe_ideal q b hq hb;
  {
    mp := fun hmem =>
      have hle := FractionalIdeal.spanSingleton_le_iff_mem.mpr hmem;
      have hqb' :=
        have hmono := mul_le_mul_left hle ↑b;
        Eq.mp (congrArg (fun _a => FractionalIdeal.spanSingleton M (α - 1) * ↑b ≤ _a) hqb) hmono;
      have hxq_of_mem := fun r hrb =>
        FractionalIdeal.mul_le.mp hqb' (α - 1) (FractionalIdeal.mem_spanSingleton_self M (α - 1))
          ((algebraMap (NumberField.RingOfIntegers K) K) r)
          ((FractionalIdeal.mem_coeIdeal M).mpr (Exists.intro r ⟨hrb, rfl⟩));
      ⟨fun p hp =>
        Exists.casesOn (exists_mem_notMem_prime_of_coprime q b hcop p hp) fun r h =>
          And.casesOn h fun hrb hrp =>
            have hrv := IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hrp;
            have hxq := hxq_of_mem r hrb;
            Exists.casesOn ((FractionalIdeal.mem_coeIdeal M).mp hxq) fun s h =>
              And.casesOn h fun hs_mem hs_eq =>
                have hvα1 :=
                  Eq.mpr
                    (id
                      (congrArg (fun _a => (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) = _a)
                        (map_mul (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1)
                          ((algebraMap (NumberField.RingOfIntegers K) K) r))))
                    (Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) =
                              (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) * _a)
                          (IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap p r)))
                      (Eq.mpr
                        (id
                          (congrArg
                            (fun _a =>
                              (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) =
                                (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) * _a)
                            hrv))
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) = _a)
                              (mul_one ((IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1)))))
                          (Eq.refl ((IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1))))));
                have hvalx :=
                  Eq.mpr
                    (id
                      (congrArg (fun _a => (IsDedekindDomain.HeightOneSpectrum.valuation K p) _a = p.intValuation s)
                        (Eq.symm hs_eq)))
                    (Eq.mpr
                      (id
                        (congrArg (fun _a => _a = p.intValuation s)
                          (IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap p s)))
                      (Eq.refl (p.intValuation s)));
                have hint := (mem_ideal_iff_intValuation_le q hq s).mp hs_mem p hp;
                have hsmall :=
                  Eq.mpr
                    (id (congrArg (fun _a => _a ≤ WithZero.exp (-↑(multIn K q p.asIdeal))) hvα1))
                    (Eq.mpr
                      (id (congrArg (fun _a => _a ≤ WithZero.exp (-↑(multIn K q p.asIdeal))) hvalx))
                      hint);
                have hcne := multIn_ne_zero_of_dvd K q hq p hp;
                have hclt :=
                  have hc :=
                    cast
                      (Eq.symm
                        (Eq.trans
                          (congrFun' (congrArg LT.lt (Eq.symm Nat.cast_zero))
                            ↑(multIn K q p.asIdeal))
                          Nat.cast_lt._simp_1))
                      (Nat.pos_of_ne_zero hcne);
                  Eq.mpr
                    (id
                      (congrArg (fun _a => WithZero.exp (-↑(multIn K q p.asIdeal)) < _a)
                        (Eq.symm WithZero.exp_zero)))
                    (Eq.mpr (id (congrArg (fun _a => _a) (propext WithZero.exp_lt_exp)))
                      (Decidable.byContradiction fun a => multIn_pos_not_neg q p hc a));
                ⟨have hlt :=
                    Eq.mpr
                      (id
                        (congrArg (fun _a => (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) < _a)
                          (Valuation.map_one (IsDedekindDomain.HeightOneSpectrum.valuation K p))))
                      (lt_of_le_of_lt hsmall hclt);
                  have hαeq :=
                    Mathlib.Tactic.Ring.of_eq
                      (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                        (Eq.mpr
                          (id
                            (congrArg (fun _a => α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                              (Eq.symm rfl)))
                          (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                      (Mathlib.Tactic.Ring.Common.add_congr
                        (Mathlib.Tactic.Ring.Common.sub_congr
                          (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                            (Eq.mpr
                              (id
                                (congrArg (fun _a => α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                  (Eq.symm rfl)))
                              (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                          (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat K Nat.cast_one))
                          (Mathlib.Tactic.Ring.Common.sub_pf
                            (Mathlib.Tactic.Ring.Common.neg_add
                              (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                  (Eq.refl (Int.negOfNat 1))))
                              Mathlib.Tactic.Ring.Common.neg_zero)
                            (Mathlib.Tactic.Ring.Common.add_pf_add_gt (Int.negOfNat 1).rawCast
                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                        (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat K Nat.cast_one))
                        (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                          (Mathlib.Meta.NormNum.IsInt.to_isNat
                            (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                              (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                              (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                              (Eq.refl (Int.ofNat 0))))
                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))));
                  Eq.mpr (id (congrArg (fun _a => (IsDedekindDomain.HeightOneSpectrum.valuation K p) _a = 1) hαeq))
                    (Eq.mpr
                      (id
                        (congrArg (fun _a => _a = 1)
                          (Valuation.map_add_eq_of_lt_right (IsDedekindDomain.HeightOneSpectrum.valuation K p) hlt)))
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => _a = 1)
                            (Valuation.map_one (IsDedekindDomain.HeightOneSpectrum.valuation K p))))
                        (Eq.refl 1))),
                  hsmall⟩,
        FractionalIdeal.mul_le.mpr fun x hx y hy =>
          Exists.casesOn ((FractionalIdeal.mem_spanSingleton M).mp hx) fun c h =>
            Eq.ndrec (motive := fun x =>
              x ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K)) α → x * y ∈ 1)
              (fun hx =>
                Exists.casesOn ((FractionalIdeal.mem_coeIdeal M).mp hy) fun r h =>
                  And.casesOn h fun hrb right =>
                    Eq.ndrec (motive := fun y : K =>
                      y ∈ (↑b : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) →
                        c • α * y ∈ (1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K))
                      (fun hy =>
                        have hxq := hxq_of_mem r hrb;
                        Exists.casesOn ((FractionalIdeal.mem_coeIdeal M).mp hxq) fun s h =>
                          And.casesOn h fun hs_mem hs_eq =>
                            have hαr :=
                              (FractionalIdeal.mem_one_iff M).mpr
                                (Exists.intro (s + r)
                                  (Eq.mpr
                                    (id
                                      (congrArg (fun _a => _a = α * (algebraMap (NumberField.RingOfIntegers K) K) r)
                                        (map_add (algebraMap (NumberField.RingOfIntegers K) K) s r)))
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a =>
                                            _a + (algebraMap (NumberField.RingOfIntegers K) K) r =
                                              α * (algebraMap (NumberField.RingOfIntegers K) K) r)
                                          hs_eq))
                                      (Mathlib.Tactic.Ring.of_eq
                                        (Mathlib.Tactic.Ring.Common.add_congr
                                          (Mathlib.Tactic.Ring.Common.mul_congr
                                            (Mathlib.Tactic.Ring.Common.sub_congr
                                              (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                                (Eq.mpr
                                                  (id
                                                    (congrArg
                                                      (fun _a =>
                                                        α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                      (Eq.symm rfl)))
                                                  (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                              (Mathlib.Tactic.Ring.cast_pos
                                                (Mathlib.Meta.NormNum.isNat_ofNat K Nat.cast_one))
                                              (Mathlib.Tactic.Ring.Common.sub_pf
                                                (Mathlib.Tactic.Ring.Common.neg_add
                                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                                      (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                      (Eq.refl (Int.negOfNat 1))))
                                                  Mathlib.Tactic.Ring.Common.neg_zero)
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_gt (Int.negOfNat 1).rawCast
                                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                    (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                                            (Mathlib.Tactic.Ring.Common.atom_pf
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                              (Eq.mpr
                                                (id
                                                  (congrArg
                                                    (fun _a =>
                                                      (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                          Nat.rawCast 1 =
                                                        (algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                            Nat.rawCast 1 *
                                                          _a)
                                                    (Eq.symm rfl)))
                                                (Eq.refl
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1))))
                                            (Mathlib.Tactic.Ring.Common.add_mul
                                              (Mathlib.Tactic.Ring.Common.mul_add
                                                (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                                      (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                      (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                      (Eq.refl (Int.negOfNat 1)))))
                                                (Mathlib.Tactic.Ring.Common.mul_zero (Int.negOfNat 1).rawCast)
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      (Int.negOfNat 1).rawCast +
                                                    0)))
                                              (Mathlib.Tactic.Ring.Common.add_mul
                                                (Mathlib.Tactic.Ring.Common.mul_add
                                                  (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                                    (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                      (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                        (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                          (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                          (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                                  (Mathlib.Tactic.Ring.Common.mul_zero
                                                    (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                    (α ^ Nat.rawCast 1 *
                                                        ((algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                            Nat.rawCast 1 *
                                                          Nat.rawCast 1) +
                                                      0)))
                                                (Mathlib.Tactic.Ring.Common.zero_mul
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1 +
                                                    0))
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  (α ^ Nat.rawCast 1 *
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1) +
                                                    0)))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                                (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1))
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      (Int.negOfNat 1).rawCast +
                                                    0)))))
                                          (Mathlib.Tactic.Ring.Common.atom_pf
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                            (Eq.mpr
                                              (id
                                                (congrArg
                                                  (fun _a =>
                                                    (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1 =
                                                      (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        _a)
                                                  (Eq.symm rfl)))
                                              (Eq.refl
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1))))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                            (α ^ Nat.rawCast 1 *
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero
                                              (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                (Mathlib.Meta.NormNum.IsInt.to_isNat
                                                  (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                                                    (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                    (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                    (Eq.refl (Int.ofNat 0)))))
                                              (Mathlib.Tactic.Ring.Common.add_pf_zero_add 0))))
                                        (Mathlib.Tactic.Ring.Common.mul_congr
                                          (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                            (Eq.mpr
                                              (id
                                                (congrArg
                                                  (fun _a => α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                  (Eq.symm rfl)))
                                              (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                          (Mathlib.Tactic.Ring.Common.atom_pf
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                            (Eq.mpr
                                              (id
                                                (congrArg
                                                  (fun _a =>
                                                    (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1 =
                                                      (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        _a)
                                                  (Eq.symm rfl)))
                                              (Eq.refl
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1))))
                                          (Mathlib.Tactic.Ring.Common.add_mul
                                            (Mathlib.Tactic.Ring.Common.mul_add
                                              (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                                (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                  (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                              (Mathlib.Tactic.Ring.Common.mul_zero (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                (α ^ Nat.rawCast 1 *
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1) +
                                                  0)))
                                            (Mathlib.Tactic.Ring.Common.zero_mul
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1 +
                                                0))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1) +
                                                0))))))));
                            have hkey :=
                              Eq.mpr
                                (id
                                  (congrArg
                                    (fun _a =>
                                      _a * (algebraMap (NumberField.RingOfIntegers K) K) r =
                                        (algebraMap (NumberField.RingOfIntegers K) K) c *
                                          (α * (algebraMap (NumberField.RingOfIntegers K) K) r))
                                    (Algebra.smul_def c α)))
                                (Mathlib.Tactic.Ring.of_eq
                                  (Mathlib.Tactic.Ring.Common.mul_congr
                                    (Mathlib.Tactic.Ring.Common.mul_congr
                                      (Mathlib.Tactic.Ring.Common.atom_pf
                                        ((algebraMap (NumberField.RingOfIntegers K) K) c) rfl
                                        (Eq.mpr
                                          (id
                                            (congrArg
                                              (fun _a =>
                                                (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1 =
                                                  (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 * _a)
                                              (Eq.symm rfl)))
                                          (Eq.refl
                                            ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                              Nat.rawCast 1))))
                                      (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                        (Eq.mpr
                                          (id
                                            (congrArg
                                              (fun _a => α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                              (Eq.symm rfl)))
                                          (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                      (Mathlib.Tactic.Ring.Common.add_mul
                                        (Mathlib.Tactic.Ring.Common.mul_add
                                          (Mathlib.Tactic.Ring.Common.mul_pf_left
                                            ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                            (Mathlib.Tactic.Ring.Common.mul_pf_right α (Nat.rawCast 1)
                                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                          (Mathlib.Tactic.Ring.Common.mul_zero
                                            ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                              Nat.rawCast 1))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                            ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                (α ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                              0)))
                                        (Mathlib.Tactic.Ring.Common.zero_mul (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                              (α ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                            0))))
                                    (Mathlib.Tactic.Ring.Common.atom_pf
                                      ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a =>
                                              (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1 =
                                                (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl
                                          ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                            Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.add_mul
                                      (Mathlib.Tactic.Ring.Common.mul_add
                                        (Mathlib.Tactic.Ring.Common.mul_pf_left
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                          (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                            (Mathlib.Tactic.Ring.Common.mul_pf_right
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1))))))
                                        (Mathlib.Tactic.Ring.Common.mul_zero
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                            (α ^ Nat.rawCast 1 * Nat.rawCast 1)))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                              (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1)) +
                                            0)))
                                      (Mathlib.Tactic.Ring.Common.zero_mul
                                        ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                            Nat.rawCast 1 +
                                          0))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                            (α ^ Nat.rawCast 1 *
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1)) +
                                          0))))
                                  (Mathlib.Tactic.Ring.Common.mul_congr
                                    (Mathlib.Tactic.Ring.Common.atom_pf
                                      ((algebraMap (NumberField.RingOfIntegers K) K) c) rfl
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a =>
                                              (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1 =
                                                (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 * _a)
                                            (Eq.symm rfl)))
                                        (Eq.refl
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                            Nat.rawCast 1))))
                                    (Mathlib.Tactic.Ring.Common.mul_congr
                                      (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                        (Eq.mpr
                                          (id
                                            (congrArg
                                              (fun _a => α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                              (Eq.symm rfl)))
                                          (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                      (Mathlib.Tactic.Ring.Common.atom_pf
                                        ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                        (Eq.mpr
                                          (id
                                            (congrArg
                                              (fun _a =>
                                                (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1 =
                                                  (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 * _a)
                                              (Eq.symm rfl)))
                                          (Eq.refl
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                              Nat.rawCast 1))))
                                      (Mathlib.Tactic.Ring.Common.add_mul
                                        (Mathlib.Tactic.Ring.Common.mul_add
                                          (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                            (Mathlib.Tactic.Ring.Common.mul_pf_right
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                          (Mathlib.Tactic.Ring.Common.mul_zero (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                            (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1) +
                                              0)))
                                        (Mathlib.Tactic.Ring.Common.zero_mul
                                          ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                              Nat.rawCast 1 +
                                            0))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          (α ^ Nat.rawCast 1 *
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1) +
                                            0))))
                                    (Mathlib.Tactic.Ring.Common.add_mul
                                      (Mathlib.Tactic.Ring.Common.mul_add
                                        (Mathlib.Tactic.Ring.Common.mul_pf_left
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                          (Mathlib.Tactic.Ring.Common.mul_pf_right α (Nat.rawCast 1)
                                            (Mathlib.Tactic.Ring.Common.mul_pf_right
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                              (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1))))))
                                        (Mathlib.Tactic.Ring.Common.mul_zero
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                            Nat.rawCast 1))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                              (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1)) +
                                            0)))
                                      (Mathlib.Tactic.Ring.Common.zero_mul
                                        (α ^ Nat.rawCast 1 *
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                              Nat.rawCast 1) +
                                          0))
                                      (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                        ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                            (α ^ Nat.rawCast 1 *
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1)) +
                                          0)))));
                            Eq.mpr (id (congrArg (fun _a => _a ∈ 1) hkey))
                              (have hmem1 :=
                                FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_one_iff M).mpr (Exists.intro c rfl))
                                  hαr;
                              Eq.mpr
                                (id
                                  (FractionalIdeal.mem_one_iff._simp_1
                                    (nonZeroDivisors (NumberField.RingOfIntegers K))))
                                (Eq.mp
                                  (Eq.trans
                                    (congrFun' (congrArg Membership.mem (mul_one 1))
                                      ((algebraMap (NumberField.RingOfIntegers K) K) c *
                                        (α * (algebraMap (NumberField.RingOfIntegers K) K) r)))
                                    (FractionalIdeal.mem_one_iff._simp_1 M))
                                  hmem1)))
                      right hy)
              h hx⟩,
    mpr := fun h =>
      match h with
      | ⟨hα1, hαb⟩ =>
        have hmem :=
          Eq.mpr (id (congrArg (fun _a => _a) (propext FractionalIdeal.mul_le))) fun x hx y hy =>
            Exists.casesOn ((FractionalIdeal.mem_spanSingleton M).mp hx) fun c h =>
              Eq.ndrec (motive := fun x : K =>
                x ∈ FractionalIdeal.spanSingleton M (α - 1) →
                  x * y ∈ (↑q : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K))
                (fun hx =>
                  Exists.casesOn ((FractionalIdeal.mem_coeIdeal M).mp hy) fun r h =>
                    And.casesOn h fun hrb right =>
                      Eq.ndrec (motive := fun y : K =>
                        y ∈ (↑b : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) →
                          c • (α - 1) * y ∈ (↑q : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K))
                        (fun hy =>
                          have hαr :=
                            FractionalIdeal.mul_le.mp hαb α (FractionalIdeal.mem_spanSingleton_self M α)
                              ((algebraMap (NumberField.RingOfIntegers K) K) r)
                              ((FractionalIdeal.mem_coeIdeal M).mpr (Exists.intro r ⟨hrb, rfl⟩));
                          Exists.casesOn ((FractionalIdeal.mem_one_iff M).mp hαr) fun s hs_eq =>
                            have hsr :=
                              Eq.mpr
                                (id
                                  (congrArg (fun _a => _a)
                                    (propext (mem_ideal_iff_intValuation_le q hq (s - r)))))
                                fun p hp =>
                                have hval :=
                                  have hkey :=
                                    Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a => _a = (α - 1) * (algebraMap (NumberField.RingOfIntegers K) K) r)
                                          (map_sub (algebraMap (NumberField.RingOfIntegers K) K) s r)))
                                      (Eq.mpr
                                        (id
                                          (congrArg
                                            (fun _a =>
                                              _a - (algebraMap (NumberField.RingOfIntegers K) K) r =
                                                (α - 1) * (algebraMap (NumberField.RingOfIntegers K) K) r)
                                            hs_eq))
                                        (Mathlib.Tactic.Ring.of_eq
                                          (Mathlib.Tactic.Ring.Common.sub_congr
                                            (Mathlib.Tactic.Ring.Common.mul_congr
                                              (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                                (Eq.mpr
                                                  (id
                                                    (congrArg
                                                      (fun _a =>
                                                        α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                      (Eq.symm rfl)))
                                                  (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                              (Mathlib.Tactic.Ring.Common.atom_pf
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                                (Eq.mpr
                                                  (id
                                                    (congrArg
                                                      (fun _a =>
                                                        (algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                              Nat.rawCast 1 *
                                                            Nat.rawCast 1 =
                                                          (algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                              Nat.rawCast 1 *
                                                            _a)
                                                      (Eq.symm rfl)))
                                                  (Eq.refl
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1))))
                                              (Mathlib.Tactic.Ring.Common.add_mul
                                                (Mathlib.Tactic.Ring.Common.mul_add
                                                  (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                                    (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                      (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                        (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                          (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                          (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                                  (Mathlib.Tactic.Ring.Common.mul_zero
                                                    (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                    (α ^ Nat.rawCast 1 *
                                                        ((algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                            Nat.rawCast 1 *
                                                          Nat.rawCast 1) +
                                                      0)))
                                                (Mathlib.Tactic.Ring.Common.zero_mul
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1 +
                                                    0))
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  (α ^ Nat.rawCast 1 *
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1) +
                                                    0))))
                                            (Mathlib.Tactic.Ring.Common.atom_pf
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                              (Eq.mpr
                                                (id
                                                  (congrArg
                                                    (fun _a =>
                                                      (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                          Nat.rawCast 1 =
                                                        (algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                            Nat.rawCast 1 *
                                                          _a)
                                                    (Eq.symm rfl)))
                                                (Eq.refl
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1))))
                                            (Mathlib.Tactic.Ring.Common.sub_pf
                                              (Mathlib.Tactic.Ring.Common.neg_add
                                                (Mathlib.Tactic.Ring.Common.neg_mul
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                                      (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                      (Eq.refl (Int.negOfNat 1)))))
                                                Mathlib.Tactic.Ring.Common.neg_zero)
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                                (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1))
                                                (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      (Int.negOfNat 1).rawCast +
                                                    0)))))
                                          (Mathlib.Tactic.Ring.Common.mul_congr
                                            (Mathlib.Tactic.Ring.Common.sub_congr
                                              (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                                (Eq.mpr
                                                  (id
                                                    (congrArg
                                                      (fun _a =>
                                                        α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                      (Eq.symm rfl)))
                                                  (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                              (Mathlib.Tactic.Ring.cast_pos
                                                (Mathlib.Meta.NormNum.isNat_ofNat K Nat.cast_one))
                                              (Mathlib.Tactic.Ring.Common.sub_pf
                                                (Mathlib.Tactic.Ring.Common.neg_add
                                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                                      (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                      (Eq.refl (Int.negOfNat 1))))
                                                  Mathlib.Tactic.Ring.Common.neg_zero)
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_gt (Int.negOfNat 1).rawCast
                                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                    (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                                            (Mathlib.Tactic.Ring.Common.atom_pf
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                              (Eq.mpr
                                                (id
                                                  (congrArg
                                                    (fun _a =>
                                                      (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                          Nat.rawCast 1 =
                                                        (algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                            Nat.rawCast 1 *
                                                          _a)
                                                    (Eq.symm rfl)))
                                                (Eq.refl
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1))))
                                            (Mathlib.Tactic.Ring.Common.add_mul
                                              (Mathlib.Tactic.Ring.Common.mul_add
                                                (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                                      (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                      (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                      (Eq.refl (Int.negOfNat 1)))))
                                                (Mathlib.Tactic.Ring.Common.mul_zero (Int.negOfNat 1).rawCast)
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      (Int.negOfNat 1).rawCast +
                                                    0)))
                                              (Mathlib.Tactic.Ring.Common.add_mul
                                                (Mathlib.Tactic.Ring.Common.mul_add
                                                  (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                                    (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                      (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                        (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                          (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                          (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                                  (Mathlib.Tactic.Ring.Common.mul_zero
                                                    (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                                  (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                    (α ^ Nat.rawCast 1 *
                                                        ((algebraMap (NumberField.RingOfIntegers K) K) r ^
                                                            Nat.rawCast 1 *
                                                          Nat.rawCast 1) +
                                                      0)))
                                                (Mathlib.Tactic.Ring.Common.zero_mul
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1 +
                                                    0))
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  (α ^ Nat.rawCast 1 *
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1) +
                                                    0)))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                                (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1))
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      (Int.negOfNat 1).rawCast +
                                                    0)))))));
                                  Trans.trans
                                    (Trans.trans
                                      (Trans.trans
                                        (Eq.mpr
                                          (id
                                            (congrArg (fun _a => p.intValuation (s - r) = _a)
                                              (IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap p (s - r))))
                                          (Eq.refl (p.intValuation (s - r))))
                                        (Eq.mpr
                                          (id
                                            (congrArg
                                              (fun _a =>
                                                (IsDedekindDomain.HeightOneSpectrum.valuation K p) _a =
                                                  (IsDedekindDomain.HeightOneSpectrum.valuation K p)
                                                    ((α - 1) * (algebraMap (NumberField.RingOfIntegers K) K) r))
                                              hkey))
                                          (Eq.refl
                                            ((IsDedekindDomain.HeightOneSpectrum.valuation K p)
                                              ((α - 1) * (algebraMap (NumberField.RingOfIntegers K) K) r)))))
                                      (map_mul (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1)
                                        ((algebraMap (NumberField.RingOfIntegers K) K) r)))
                                    (Eq.mpr
                                      (id
                                        (congrArg
                                          (fun _a =>
                                            (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) * _a =
                                              (IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) *
                                                p.intValuation r)
                                          (IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap p r)))
                                      (Eq.refl
                                        ((IsDedekindDomain.HeightOneSpectrum.valuation K p) (α - 1) *
                                          p.intValuation r)));
                                have h1 := (hα1 p hp).right;
                                have h2 := IsDedekindDomain.HeightOneSpectrum.intValuation_le_one p r;
                                Trans.trans (Trans.trans hval (mul_le_mul h1 h2 zero_le zero_le))
                                  (mul_one (WithZero.exp (-↑(multIn K q p.asIdeal))));
                            have hkey :=
                              Eq.mpr
                                (id
                                  (congrArg (fun _a => _a = (α - 1) * (algebraMap (NumberField.RingOfIntegers K) K) r)
                                    (map_sub (algebraMap (NumberField.RingOfIntegers K) K) s r)))
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a =>
                                        _a - (algebraMap (NumberField.RingOfIntegers K) K) r =
                                          (α - 1) * (algebraMap (NumberField.RingOfIntegers K) K) r)
                                      hs_eq))
                                  (Mathlib.Tactic.Ring.of_eq
                                    (Mathlib.Tactic.Ring.Common.sub_congr
                                      (Mathlib.Tactic.Ring.Common.mul_congr
                                        (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                          (Eq.mpr
                                            (id
                                              (congrArg
                                                (fun _a => α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                (Eq.symm rfl)))
                                            (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                        (Mathlib.Tactic.Ring.Common.atom_pf
                                          ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                          (Eq.mpr
                                            (id
                                              (congrArg
                                                (fun _a =>
                                                  (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1 =
                                                    (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      _a)
                                                (Eq.symm rfl)))
                                            (Eq.refl
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1))))
                                        (Mathlib.Tactic.Ring.Common.add_mul
                                          (Mathlib.Tactic.Ring.Common.mul_add
                                            (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                              (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                  (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                    (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                    (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                            (Mathlib.Tactic.Ring.Common.mul_zero (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1) +
                                                0)))
                                          (Mathlib.Tactic.Ring.Common.zero_mul
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1 +
                                              0))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                            (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1) +
                                              0))))
                                      (Mathlib.Tactic.Ring.Common.atom_pf
                                        ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                        (Eq.mpr
                                          (id
                                            (congrArg
                                              (fun _a =>
                                                (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1 =
                                                  (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 * _a)
                                              (Eq.symm rfl)))
                                          (Eq.refl
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                              Nat.rawCast 1))))
                                      (Mathlib.Tactic.Ring.Common.sub_pf
                                        (Mathlib.Tactic.Ring.Common.neg_add
                                          (Mathlib.Tactic.Ring.Common.neg_mul
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                              (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                                (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                (Eq.refl (Int.negOfNat 1)))))
                                          Mathlib.Tactic.Ring.Common.neg_zero)
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                          (α ^ Nat.rawCast 1 *
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                              Nat.rawCast 1))
                                          (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                (Int.negOfNat 1).rawCast +
                                              0)))))
                                    (Mathlib.Tactic.Ring.Common.mul_congr
                                      (Mathlib.Tactic.Ring.Common.sub_congr
                                        (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                          (Eq.mpr
                                            (id
                                              (congrArg
                                                (fun _a => α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                (Eq.symm rfl)))
                                            (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                        (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat K Nat.cast_one))
                                        (Mathlib.Tactic.Ring.Common.sub_pf
                                          (Mathlib.Tactic.Ring.Common.neg_add
                                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                              (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                                (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                (Eq.refl (Int.negOfNat 1))))
                                            Mathlib.Tactic.Ring.Common.neg_zero)
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_gt (Int.negOfNat 1).rawCast
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                                      (Mathlib.Tactic.Ring.Common.atom_pf
                                        ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                        (Eq.mpr
                                          (id
                                            (congrArg
                                              (fun _a =>
                                                (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1 =
                                                  (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 * _a)
                                              (Eq.symm rfl)))
                                          (Eq.refl
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                              Nat.rawCast 1))))
                                      (Mathlib.Tactic.Ring.Common.add_mul
                                        (Mathlib.Tactic.Ring.Common.mul_add
                                          (Mathlib.Tactic.Ring.Common.mul_pf_right
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                              (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                                (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                  (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                (Eq.refl (Int.negOfNat 1)))))
                                          (Mathlib.Tactic.Ring.Common.mul_zero (Int.negOfNat 1).rawCast)
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                (Int.negOfNat 1).rawCast +
                                              0)))
                                        (Mathlib.Tactic.Ring.Common.add_mul
                                          (Mathlib.Tactic.Ring.Common.mul_add
                                            (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                              (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                  (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                    (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                    (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                            (Mathlib.Tactic.Ring.Common.mul_zero (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1) +
                                                0)))
                                          (Mathlib.Tactic.Ring.Common.zero_mul
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1 +
                                              0))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                            (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1) +
                                              0)))
                                        (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                          (α ^ Nat.rawCast 1 *
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                              Nat.rawCast 1))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                (Int.negOfNat 1).rawCast +
                                              0)))))));
                            have hgoal :=
                              Eq.mpr
                                (id
                                  (congrArg
                                    (fun _a =>
                                      _a * (algebraMap (NumberField.RingOfIntegers K) K) r =
                                        (algebraMap (NumberField.RingOfIntegers K) K) (c * (s - r)))
                                    (Algebra.smul_def c (α - 1))))
                                (Eq.mpr
                                  (id
                                    (congrArg
                                      (fun _a =>
                                        (algebraMap (NumberField.RingOfIntegers K) K) c * (α - 1) *
                                            (algebraMap (NumberField.RingOfIntegers K) K) r =
                                          _a)
                                      (map_mul (algebraMap (NumberField.RingOfIntegers K) K) c (s - r))))
                                  (Eq.mpr
                                    (id
                                      (congrArg
                                        (fun _a =>
                                          (algebraMap (NumberField.RingOfIntegers K) K) c * (α - 1) *
                                              (algebraMap (NumberField.RingOfIntegers K) K) r =
                                            (algebraMap (NumberField.RingOfIntegers K) K) c * _a)
                                        hkey))
                                    (Mathlib.Tactic.Ring.of_eq
                                      (Mathlib.Tactic.Ring.Common.mul_congr
                                        (Mathlib.Tactic.Ring.Common.mul_congr
                                          (Mathlib.Tactic.Ring.Common.atom_pf
                                            ((algebraMap (NumberField.RingOfIntegers K) K) c) rfl
                                            (Eq.mpr
                                              (id
                                                (congrArg
                                                  (fun _a =>
                                                    (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1 =
                                                      (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                        _a)
                                                  (Eq.symm rfl)))
                                              (Eq.refl
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1))))
                                          (Mathlib.Tactic.Ring.Common.sub_congr
                                            (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                              (Eq.mpr
                                                (id
                                                  (congrArg
                                                    (fun _a =>
                                                      α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                    (Eq.symm rfl)))
                                                (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                            (Mathlib.Tactic.Ring.cast_pos
                                              (Mathlib.Meta.NormNum.isNat_ofNat K Nat.cast_one))
                                            (Mathlib.Tactic.Ring.Common.sub_pf
                                              (Mathlib.Tactic.Ring.Common.neg_add
                                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                  (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                                    (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                    (Eq.refl (Int.negOfNat 1))))
                                                Mathlib.Tactic.Ring.Common.neg_zero)
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_gt (Int.negOfNat 1).rawCast
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                                          (Mathlib.Tactic.Ring.Common.add_mul
                                            (Mathlib.Tactic.Ring.Common.mul_add
                                              (Mathlib.Tactic.Ring.Common.mul_pf_left
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                  (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                                    (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                    (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                    (Eq.refl (Int.negOfNat 1)))))
                                              (Mathlib.Tactic.Ring.Common.mul_add
                                                (Mathlib.Tactic.Ring.Common.mul_pf_left
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                                  (Mathlib.Tactic.Ring.Common.mul_pf_right α (Nat.rawCast 1)
                                                    (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                      (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                                (Mathlib.Tactic.Ring.Common.mul_zero
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1))
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                      (α ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                                    0)))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  (Int.negOfNat 1).rawCast)
                                                (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                      (α ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                                    0))))
                                            (Mathlib.Tactic.Ring.Common.zero_mul
                                              ((Int.negOfNat 1).rawCast + (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  (Int.negOfNat 1).rawCast +
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                    (α ^ Nat.rawCast 1 * Nat.rawCast 1) +
                                                  0)))))
                                        (Mathlib.Tactic.Ring.Common.atom_pf
                                          ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                          (Eq.mpr
                                            (id
                                              (congrArg
                                                (fun _a =>
                                                  (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1 =
                                                    (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      _a)
                                                (Eq.symm rfl)))
                                            (Eq.refl
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                Nat.rawCast 1))))
                                        (Mathlib.Tactic.Ring.Common.add_mul
                                          (Mathlib.Tactic.Ring.Common.mul_add
                                            (Mathlib.Tactic.Ring.Common.mul_pf_left
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                              (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                  (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                                    (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                    (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                    (Eq.refl (Int.negOfNat 1))))))
                                            (Mathlib.Tactic.Ring.Common.mul_zero
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                (Int.negOfNat 1).rawCast))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    (Int.negOfNat 1).rawCast) +
                                                0)))
                                          (Mathlib.Tactic.Ring.Common.add_mul
                                            (Mathlib.Tactic.Ring.Common.mul_add
                                              (Mathlib.Tactic.Ring.Common.mul_pf_left
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                                (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                                  (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                    (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                      (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1))))))
                                              (Mathlib.Tactic.Ring.Common.mul_zero
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  (α ^ Nat.rawCast 1 * Nat.rawCast 1)))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                    (α ^ Nat.rawCast 1 *
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1)) +
                                                  0)))
                                            (Mathlib.Tactic.Ring.Common.zero_mul
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1 +
                                                0))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  (α ^ Nat.rawCast 1 *
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1)) +
                                                0)))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                            ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                              (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1)))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    (Int.negOfNat 1).rawCast) +
                                                0)))))
                                      (Mathlib.Tactic.Ring.Common.mul_congr
                                        (Mathlib.Tactic.Ring.Common.atom_pf
                                          ((algebraMap (NumberField.RingOfIntegers K) K) c) rfl
                                          (Eq.mpr
                                            (id
                                              (congrArg
                                                (fun _a =>
                                                  (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1 =
                                                    (algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                      _a)
                                                (Eq.symm rfl)))
                                            (Eq.refl
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                Nat.rawCast 1))))
                                        (Mathlib.Tactic.Ring.Common.mul_congr
                                          (Mathlib.Tactic.Ring.Common.sub_congr
                                            (Mathlib.Tactic.Ring.Common.atom_pf α rfl
                                              (Eq.mpr
                                                (id
                                                  (congrArg
                                                    (fun _a =>
                                                      α ^ Nat.rawCast 1 * Nat.rawCast 1 = α ^ Nat.rawCast 1 * _a)
                                                    (Eq.symm rfl)))
                                                (Eq.refl (α ^ Nat.rawCast 1 * Nat.rawCast 1))))
                                            (Mathlib.Tactic.Ring.cast_pos
                                              (Mathlib.Meta.NormNum.isNat_ofNat K Nat.cast_one))
                                            (Mathlib.Tactic.Ring.Common.sub_pf
                                              (Mathlib.Tactic.Ring.Common.neg_add
                                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                  (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                                                    (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                    (Eq.refl (Int.negOfNat 1))))
                                                Mathlib.Tactic.Ring.Common.neg_zero)
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_gt (Int.negOfNat 1).rawCast
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  (α ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))))
                                          (Mathlib.Tactic.Ring.Common.atom_pf
                                            ((algebraMap (NumberField.RingOfIntegers K) K) r) rfl
                                            (Eq.mpr
                                              (id
                                                (congrArg
                                                  (fun _a =>
                                                    (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1 =
                                                      (algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        _a)
                                                  (Eq.symm rfl)))
                                              (Eq.refl
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1))))
                                          (Mathlib.Tactic.Ring.Common.add_mul
                                            (Mathlib.Tactic.Ring.Common.mul_add
                                              (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                  (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                                    (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                    (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                    (Eq.refl (Int.negOfNat 1)))))
                                              (Mathlib.Tactic.Ring.Common.mul_zero (Int.negOfNat 1).rawCast)
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    (Int.negOfNat 1).rawCast +
                                                  0)))
                                            (Mathlib.Tactic.Ring.Common.add_mul
                                              (Mathlib.Tactic.Ring.Common.mul_add
                                                (Mathlib.Tactic.Ring.Common.mul_pf_left α (Nat.rawCast 1)
                                                  (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                    (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                      (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1)))))
                                                (Mathlib.Tactic.Ring.Common.mul_zero
                                                  (α ^ Nat.rawCast 1 * Nat.rawCast 1))
                                                (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                  (α ^ Nat.rawCast 1 *
                                                      ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                        Nat.rawCast 1) +
                                                    0)))
                                              (Mathlib.Tactic.Ring.Common.zero_mul
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1 +
                                                  0))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                (α ^ Nat.rawCast 1 *
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      Nat.rawCast 1) +
                                                  0)))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_gt
                                              (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    (Int.negOfNat 1).rawCast +
                                                  0)))))
                                        (Mathlib.Tactic.Ring.Common.add_mul
                                          (Mathlib.Tactic.Ring.Common.mul_add
                                            (Mathlib.Tactic.Ring.Common.mul_pf_left
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                              (Mathlib.Tactic.Ring.Common.mul_pf_right α (Nat.rawCast 1)
                                                (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                  (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isNat_mul (Eq.refl HMul.hMul)
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1)
                                                      (Mathlib.Meta.NormNum.IsNat.of_raw K 1) (Eq.refl 1))))))
                                            (Mathlib.Tactic.Ring.Common.mul_add
                                              (Mathlib.Tactic.Ring.Common.mul_pf_left
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c) (Nat.rawCast 1)
                                                (Mathlib.Tactic.Ring.Common.mul_pf_right
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r) (Nat.rawCast 1)
                                                  (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                                    (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                                      (Mathlib.Meta.NormNum.IsNat.to_isInt
                                                        (Mathlib.Meta.NormNum.IsNat.of_raw K 1))
                                                      (Mathlib.Meta.NormNum.IsInt.of_raw K (Int.negOfNat 1))
                                                      (Eq.refl (Int.negOfNat 1))))))
                                              (Mathlib.Tactic.Ring.Common.mul_zero
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1))
                                              (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      (Int.negOfNat 1).rawCast) +
                                                  0)))
                                            (Mathlib.Tactic.Ring.Common.add_pf_add_lt
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1)))
                                              (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                                                ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                    ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                      (Int.negOfNat 1).rawCast) +
                                                  0))))
                                          (Mathlib.Tactic.Ring.Common.zero_mul
                                            (α ^ Nat.rawCast 1 *
                                                ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  Nat.rawCast 1) +
                                              ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                  (Int.negOfNat 1).rawCast +
                                                0)))
                                          (Mathlib.Tactic.Ring.Common.add_pf_add_zero
                                            ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                (α ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    Nat.rawCast 1)) +
                                              ((algebraMap (NumberField.RingOfIntegers K) K) c ^ Nat.rawCast 1 *
                                                  ((algebraMap (NumberField.RingOfIntegers K) K) r ^ Nat.rawCast 1 *
                                                    (Int.negOfNat 1).rawCast) +
                                                0))))))));
                            Eq.mpr (id (congrArg (fun _a : K => _a ∈ (↑q : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) hgoal))
                              ((FractionalIdeal.mem_coeIdeal M).mpr
                                (Exists.intro (c * (s - r)) ⟨Ideal.mul_mem_left q c hsr, rfl⟩)))
                        right hy)
                h hx;
        have hb0 := Eq.mpr (id (congrArg (fun _a => _a) (propext FractionalIdeal.coeIdeal_ne_zero))) hb;
        have hcancel :=
          have hmono := mul_le_mul_left hmem (↑b)⁻¹;
          Eq.mp
            (congrArg (fun _a => FractionalIdeal.spanSingleton M (α - 1) ≤ _a)
              (have this :=
                Eq.mpr (id (congrArg (fun _a => _a * (↑b)⁻¹ = rayCoset q b hq hb) (Eq.symm hqb)))
                  (Eq.mpr
                    (id
                      (congrArg (fun _a => _a = rayCoset q b hq hb)
                        (mul_assoc (rayCoset q b hq hb) (↑b) (↑b)⁻¹)))
                    (Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            rayCoset q b hq hb * _a = rayCoset q b hq hb)
                          (mul_inv_cancel₀ hb0)))
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => _a = rayCoset q b hq hb)
                            (mul_one (rayCoset q b hq hb))))
                        (Eq.refl (rayCoset q b hq hb)))));
              this))
            (Eq.mp
              (congrArg (fun _a => _a ≤ ↑q * (↑b)⁻¹)
                (have this :=
                  Eq.mpr
                    (id
                      (congrArg (fun _a => _a = FractionalIdeal.spanSingleton M (α - 1))
                        (mul_assoc (FractionalIdeal.spanSingleton M (α - 1)) (↑b) (↑b)⁻¹)))
                    (Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            FractionalIdeal.spanSingleton M (α - 1) * _a = FractionalIdeal.spanSingleton M (α - 1))
                          (mul_inv_cancel₀ hb0)))
                      (Eq.mpr
                        (id
                          (congrArg (fun _a => _a = FractionalIdeal.spanSingleton M (α - 1))
                            (mul_one (FractionalIdeal.spanSingleton M (α - 1)))))
                        (Eq.refl (FractionalIdeal.spanSingleton M (α - 1)))));
                this))
              hmono);
        FractionalIdeal.spanSingleton_le_iff_mem.mp hcancel }

/-- 理想互素时，`𝔟` 看作主分式理想后仍与 `𝔮` 互素。 -/
theorem isCoprimeTo_of_isCoprime : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (q b : Ideal (NumberField.RingOfIntegers K)), b ≠ ⊥ → IsCoprime b q → IsCoprimeTo K q ↑b :=
fun {K} [Field K] [NumberField K] q b hb hcop p hp =>
  have hb0 := id hb;
  have hnot := fun hdvd =>
    have hsup := IsCoprime.sup_eq hcop;
    have hle := sup_le (Ideal.dvd_iff_le.mp hdvd) (Ideal.dvd_iff_le.mp hp);
    Ideal.IsMaximal.ne_top (IsDedekindDomain.HeightOneSpectrum.isMaximal p)
      (top_le_iff.mp (Eq.mp (congrArg (fun _a => _a ≤ p.asIdeal) hsup) hle));
  Eq.mpr (id (congrArg (fun _a => _a = 0) (FractionalIdeal.count_coe K p hb0)))
    (have hz :=
      Decidable.byContradiction fun hne =>
        hnot ((Associates.count_ne_zero_iff_dvd hb0 (IsDedekindDomain.HeightOneSpectrum.irreducible p)).mp hne);
    Eq.mpr (id (congrArg (fun _a : ℕ => (↑_a : ℤ) = 0) hz))
      (of_eq_true (Eq.trans (congrFun' (congrArg Eq (CharP.cast_eq_zero ℤ 0)) 0) (eq_self 0))))

/-- 格版本的同一条字典：把射线陪集换成 `rayLattice`（分式理想单位群里的元素）。 -/
theorem mem_rayLattice_iff : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (q b : Ideal (NumberField.RingOfIntegers K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥),
  IsCoprime b q →
    ∀ (α : K),
      α ≠ 0 →
        (α - 1 ∈ (rayLattice q b hq hb : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ↔
          IsOneMod K q α ∧
            FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K)) α * ↑b ≤ 1) :=
fun {K} [Field K] [NumberField K] q b hq hb hcop α hα =>
  Eq.mpr
    (id
      (congrArg
        (fun _a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K =>
          α - 1 ∈ _a ↔
            IsOneMod K q α ∧
              FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers K)) α * ↑b ≤ 1)
        (rayLattice_coe_eq_rayCoset q b hq hb)))
    (mem_rayCoset_iff q b hq hb hcop α hα)

end RayClassHeckeMoment
