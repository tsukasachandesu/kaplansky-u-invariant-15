import H4Cycles
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# 交叉積の構成における移動と有理同値

参照 Stacks Project 0B0D, 0B0F, 0B0G.
有限次元ネーター・スキーム上で余次元が期待値に等しい交叉成分を取り出す。
移動に関する入力は残余サイクルの改善、降下に関する入力は適切に交わる
一つの主因子に対する検査である。いずれも一般のスキームで自動的に成り立つ
とはしていない。閉包を取った後の有理同値に対する降下は帰納法で導く。
-/
noncomputable section
open AlgebraicGeometry TopologicalSpace
open scoped Classical
namespace H4.Generic.Cycles.Product.Moving

variable {X : Scheme.{0}} {m : ℤ}

abbrev gen (x : X) : Cycle X := Finsupp.single x 1

theorem gen_smul (x : X) (n : ℤ) : n • gen x = Finsupp.single x n := by
  rw [gen, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]

theorem gen_mem (x : X) {y : X} (h : y ∈ (gen x).support) : y = x := by
  by_contra hn
  exact Finsupp.mem_support_iff.mp h (Finsupp.single_eq_of_ne hn)

theorem support_induction {P : Cycle X → Prop} (h0 : P 0)
    (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (n : ℤ) a, P a → P (n • a))
    (a : Cycle X) (h : ∀ x ∈ a.support, P (gen x)) : P a := by
  induction a using Finsupp.induction with
  | zero => exact h0
  | single_add x n z hx hn ih =>
    refine ha _ _ ?_ (ih ?_)
    · rw [← gen_smul]
      apply hs
      apply h
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hx, add_zero]
      exact hn
    · intro y hy
      have e : y ≠ x := by rintro rfl; contradiction
      apply h
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne e, zero_add]
      exact Finsupp.mem_support_iff.mp hy

theorem linear_support {A : Type*} [AddCommGroup A] (f g : Cycle X →+ A) (a : Cycle X)
    (hp : ∀ x ∈ a.support, f (gen x) = g (gen x)) : f a = g a :=
  support_induction (P := fun b => f b = g b) (by simp)
    (fun _ _ h k => by rw [map_add, map_add, h, k])
    (fun _ _ h => by rw [map_zsmul, map_zsmul, h]) a hp

def Proper (x y : X) : Prop :=
  ∀ t : X, x ⤳ t → y ⤳ t → Order.coheight x + Order.coheight y ≤ Order.coheight t

theorem Proper.symm {x y : X} (h : Proper x y) : Proper y x := by
  intro t ht kt
  rw [add_comm]
  exact h t kt ht

def Triple (x y z : X) : Prop :=
  ∀ t : X, x ⤳ t → y ⤳ t → z ⤳ t →
    Order.coheight x + Order.coheight y + Order.coheight z ≤ Order.coheight t

def Good (S : Finset X) (x : X) : Prop := ∀ y ∈ S, Proper x y
def Meets (S : Finset X) (a : Cycle X) : Prop := ∀ x ∈ a.support, Good S x
def Against (y : X) (a : Cycle X) : Prop := ∀ x ∈ a.support, Proper x y
def Pure (i : ℕ∞) (a : Cycle X) : Prop := ∀ x ∈ a.support, Order.coheight x = i

theorem supp_add {a b : Cycle X} {x : X} (h : x ∈ (a+b).support) :
    x ∈ a.support ∨ x ∈ b.support := Finset.mem_union.mp (Finsupp.support_add h)

theorem supp_smul {a : Cycle X} {n : ℤ} {x : X} (h : x ∈ (n • a).support) :
    x ∈ a.support := by
  by_contra hn
  exact Finsupp.mem_support_iff.mp h (by
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hn, smul_zero])

/-- 有限個の一般点だけを検査すれば三重交叉も制御できる。 -/
theorem finite_tests [NoetherianSpace X] (x y : X) :
    ∃ S : Finset X, ∀ t : X, x ⤳ t → y ⤳ t →
      ∃ p ∈ S, x ⤳ p ∧ y ⤳ p ∧ p ⤳ t := by
  let D := closure ({x} : Set X) ∩ closure ({y} : Set X)
  have hc : IsClosed D := isClosed_closure.inter isClosed_closure
  obtain ⟨L,hL,hcL,hiL,eL⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let f := hL.dependent_image (fun Z hZ => (hiL Z hZ).genericPoint)
  refine ⟨f.toFinset, ?_⟩
  intro t hxt hyt
  have ht : t ∈ D := ⟨specializes_iff_mem_closure.mp hxt, specializes_iff_mem_closure.mp hyt⟩
  rw [eL] at ht
  obtain ⟨Z,hZ,htZ⟩ := Set.mem_sUnion.mp ht
  let p := (hiL Z hZ).genericPoint
  have hp : IsGenericPoint p Z := (hiL Z hZ).isGenericPoint_genericPoint (hcL Z hZ)
  have hpD : p ∈ D := by rw [eL]; exact Set.mem_sUnion.mpr ⟨Z,hZ,hp.mem⟩
  exact ⟨p,f.mem_toFinset.mpr ⟨Z,hZ,rfl⟩,specializes_iff_mem_closure.mpr hpD.1,
    specializes_iff_mem_closure.mpr hpD.2,hp.specializes htZ⟩

theorem triple_tests [NoetherianSpace X] {x y : X} (h : Proper x y) :
    ∃ S : Finset X, ∀ z, Good S z → Proper x z ∧ Proper y z ∧ Triple x y z := by
  obtain ⟨S,hs⟩ := finite_tests x y
  refine ⟨insert x (insert y S),fun z hz =>
    ⟨(hz x (by simp)).symm,(hz y (by simp)).symm,?_⟩⟩
  intro t ht kt lt
  obtain ⟨p,hp,hxp,hyp,hpt⟩ := hs t ht kt
  exact (add_le_add_left (h p hxp hyp) _).trans ((hz p (by simp [hp])).symm t hpt lt)

section Local
variable [NoetherianSpace X] [FiniteDimensionalOrder X]

def AtExpected (x y t : X) : Prop :=
  x ⤳ t ∧ y ⤳ t ∧ Order.coheight t = Order.coheight x + Order.coheight y

theorem finite_expected {x y : X} (h : Proper x y) :
    {t : X | AtExpected x y t}.Finite := by
  obtain ⟨S,hs⟩ := finite_tests x y
  refine S.finite_toSet.subset ?_
  rintro t ⟨ht,kt,et⟩
  obtain ⟨p,hp,hxp,hyp,hpt⟩ := hs t ht kt
  have he : t = p := by
    by_contra hn
    have hlt := Order.coheight_strictAnti (show t < p from ⟨hpt,fun h => hn (Specializes.antisymm hpt h).eq.symm⟩)
      (Order.coheight_lt_top p)
    exact (et.symm ▸ h p hxp hyp : Order.coheight t ≤ Order.coheight p).not_gt hlt
  exact he.symm ▸ hp

/-- 交叉重複度の局所則。非固有交叉の点での値は使用しない。 -/
structure Weights (X : Scheme.{0}) where
  number : X → X → X → ℤ
  symm : ∀ x y t, Proper x y → AtExpected x y t → number x y t = number y x t

namespace Weights
variable (W : Weights X)

def coeff (x y t : X) : ℤ := if Proper x y ∧ AtExpected x y t then W.number x y t else 0

omit [NoetherianSpace X] [FiniteDimensionalOrder X] in
theorem coeff_support {x y t : X} (h : W.coeff x y t ≠ 0) :
    Proper x y ∧ AtExpected x y t := by
  by_contra hn
  exact h (if_neg hn)

/-- 適切に交わらない素サイクル対には一時的に零を置く。商上の積では必ず台を動かす。 -/
def pair (x y : X) : Cycle X :=
  Finsupp.ofSupportFinite (W.coeff x y) (by
    by_cases h : Proper x y
    · exact (finite_expected h).subset fun _ ht => (W.coeff_support ht).2
    · exact Set.finite_empty.subset fun _ ht => (h (W.coeff_support ht).1).elim)

theorem pair_eq (x y t : X) : W.pair x y t = W.coeff x y t := rfl

theorem pair_symm (x y : X) : W.pair x y = W.pair y x := by
  ext t
  rw [pair_eq,pair_eq,coeff,coeff]
  have h : (Proper x y ∧ AtExpected x y t) ↔ (Proper y x ∧ AtExpected y x t) :=
    ⟨fun ⟨p,a,b,c⟩ => ⟨p.symm,b,a,c.trans (add_comm _ _)⟩,
     fun ⟨p,a,b,c⟩ => ⟨p.symm,b,a,c.trans (add_comm _ _)⟩⟩
  by_cases k : Proper x y ∧ AtExpected x y t
  · rw [if_pos k,if_pos (h.mp k),W.symm _ _ _ k.1 k.2]
  · rw [if_neg k,if_neg (mt h.mpr k)]

theorem pair_support {x y t : X} (h : t ∈ (W.pair x y).support) : AtExpected x y t :=
  (W.coeff_support (x := x) (y := y) (t := t) (Finsupp.mem_support_iff.mp h)).2

def raw : Cycle X →+ Cycle X →+ Cycle X := linear fun x => linear (W.pair x)

@[simp] theorem raw_gen (x y : X) : W.raw (gen x) (gen y) = W.pair x y := by
  simp only [raw, gen, linear_single, one_smul]

theorem raw_comm (a b : Cycle X) : W.raw a b = W.raw b a := by
  have he : W.raw = W.raw.flip := by
    apply Finsupp.addHom_ext
    intro x r
    apply Finsupp.addHom_ext
    intro y s
    change W.raw _ _ = W.raw (Finsupp.single y s) (Finsupp.single x r)
    rw [← gen_smul x r, ← gen_smul y s]
    simp only [map_zsmul, AddMonoidHom.smul_apply, raw_gen]
    rw [W.pair_symm x y, smul_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun he a) b

end Weights
end Local

section Serre
open CategoryTheory
def higher {R : Type} [CommRing R] (I J : Ideal R) (i : ℕ) : ℕ∞ :=
  Module.length R (((Tor (ModuleCat.{0} R) (i+1)).obj
    (ModuleCat.of R (R ⧸ I))).obj (ModuleCat.of R (R ⧸ J)))

def correction {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (-1 : ℤ)^(i+1) * (higher I J i).toNat

/-- 第零項は O/(I+J) の長さ。高次項には実際の導来関手 Tor を使う。 -/
def euler {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) : ℤ :=
  ((Order.coheight (I ⊔ J)).toNat : ℤ) + correction I J n

theorem euler_of_vanishing {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ)
    (h : ∀ i, higher I J i = 0) :
    euler I J n = (Order.coheight (I ⊔ J)).toNat := by
  simp [euler,correction,h]

theorem euler_stable {R : Type} [CommRing R] {I J : Ideal R} {n : ℕ}
    (h : ∀ i ≥ n, higher I J i = 0) {r : ℕ} (hr : n ≤ r) :
    euler I J r = euler I J n := by
  induction r,hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    unfold euler correction at *
    rw [Finset.sum_range_succ, h r hr]
    simpa using ih

/-- 茎の素イデアルが被約閉包の定義イデアルを含むときの特殊化。 -/
theorem specializes_of_vanishing_le {x t : X} (h : x ⤳ t)
    (q : PrimeSpectrum (LocalRing t)) (hle : vanishing h ≤ q.asIdeal) :
    x ⤳ (X.fromSpecStalk t) q := by
  let a := Spec.map (X.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint (LocalRing x))
  have ha : X.fromSpecStalk t a = x := by
    unfold a
    erw [← Scheme.Hom.comp_apply,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.fromSpecStalk_closedPoint]
  have hs : a ⤳ q := (PrimeSpectrum.le_iff_specializes _ _).mp hle
  exact (specializes_of_eq ha.symm).trans (hs.map (X.fromSpecStalk t).continuous)

/-- 期待余次元の点では二つの定義イデアルの和による商は零次元。 -/
theorem intersection_dim_zero [FiniteDimensionalOrder X] {x y t : X}
    (p : Proper x y) (h : AtExpected x y t) :
    Ring.KrullDimLE 0 (LocalRing t ⧸ (vanishing h.1 ⊔ vanishing h.2.1)) := by
  let D := vanishing h.1 ⊔ vanishing h.2.1
  let f := Ideal.Quotient.mk D
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hd : Ideal.comap f ⊥ = D := (RingHom.ker_eq_comap_bot f).symm.trans Ideal.mk_ker
  apply Ring.krullDimLE_zero_iff.mpr
  intro I hi
  let q : PrimeSpectrum (LocalRing t) := ⟨Ideal.comap f I,Ideal.comap_isPrime f I⟩
  let z := X.fromSpecStalk t q
  have hle : D ≤ q.asIdeal := hd ▸ Ideal.comap_mono (bot_le : ⊥ ≤ I)
  have hx : x ⤳ z := specializes_of_vanishing_le h.1 q (le_sup_left.trans hle)
  have hy : y ⤳ z := specializes_of_vanishing_le h.2.1 q (le_sup_right.trans hle)
  have ht : z ⤳ t :=
    ((IsLocalRing.specializes_closedPoint q).map (X.fromSpecStalk t).continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  have e : z = t := by
    by_contra hn
    have hlt := Order.coheight_strictAnti
      (show t < z from ⟨ht,fun k => hn (Specializes.antisymm ht k).eq⟩)
      (Order.coheight_lt_top z)
    exact (h.2.2.symm ▸ p z hx hy : Order.coheight t ≤ Order.coheight z).not_gt hlt
  have hem : q.asIdeal = IsLocalRing.maximalIdeal (LocalRing t) :=
    congrArg PrimeSpectrum.asIdeal ((X.fromSpecStalk t).isEmbedding.injective
      (e.trans Scheme.fromSpecStalk_closedPoint.symm))
  have hm : (Ideal.comap f I).IsMaximal := by
    change q.asIdeal.IsMaximal
    rw [hem]
    infer_instance
  have hmap := Ideal.map_eq_top_or_isMaximal_of_surjective f hf hm
  rw [Ideal.map_comap_of_surjective f hf I] at hmap
  exact hmap.resolve_left hi.ne_top

set_option backward.isDefEq.respectTransparency false in
theorem finite_zero [FiniteDimensionalOrder X] [IsLocallyNoetherian X] {x y t : X}
    (p : Proper x y) (h : AtExpected x y t) :
    Order.coheight (vanishing h.1 ⊔ vanishing h.2.1) ≠ ⊤ := by
  let D := vanishing h.1 ⊔ vanishing h.2.1
  haveI : IsArtinianRing (LocalRing t ⧸ D) :=
    isArtinianRing_iff_krullDimLE_zero.mpr (intersection_dim_zero p h)
  rw [← Module.length_quotient, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨isNoetherian_quotient D,
    isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := D))⟩

/-- 下記条件がある場合にだけ切断された整数和を使う。 -/
structure TorBounds (X : Scheme.{0}) where
  bound : X → ℕ
  finiteHigher : ∀ x y t : X, Proper x y → (h : AtExpected x y t) →
    ∀ i, higher (vanishing h.1) (vanishing h.2.1) i ≠ ⊤
  eventuallyZero : ∀ x y t : X, Proper x y → (h : AtExpected x y t) →
    ∀ i ≥ bound t, higher (vanishing h.1) (vanishing h.2.1) i = 0
  symmetric : ∀ x y t : X, Proper x y → (h : AtExpected x y t) →
    ∀ i, higher (vanishing h.1) (vanishing h.2.1) i =
      higher (vanishing h.2.1) (vanishing h.1) i

def TorBounds.weights (T : TorBounds X) : Weights X where
  number x y t := if h : AtExpected x y t then
    euler (vanishing h.1) (vanishing h.2.1) (T.bound t) else 0
  symm x y t p h := by
    have k : AtExpected y x t := ⟨h.2.1,h.1,h.2.2.trans (add_comm _ _)⟩
    rw [dif_pos h,dif_pos k]
    unfold euler correction
    rw [sup_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [T.symmetric x y t p h i]

variable [NoetherianSpace X] [FiniteDimensionalOrder X]

theorem TorBounds.local_number (T : TorBounds X) {x y t : X}
    (p : Proper x y) (h : AtExpected x y t) :
    T.weights.pair x y t = euler (vanishing h.1) (vanishing h.2.1) (T.bound t) := by
  rw [Weights.pair_eq, Weights.coeff, if_pos ⟨p,h⟩]
  exact dif_pos h

theorem TorBounds.lengthMeet [IsLocallyNoetherian X] (T : TorBounds X) {x y : X} (p : Proper x y)
    (hv : ∀ t, ∀ h : AtExpected x y t, ∀ i, higher (vanishing h.1) (vanishing h.2.1) i = 0) :
    LengthMeet x y (T.weights.pair x y) := by
  refine ⟨fun _ ht => T.weights.pair_support (Finsupp.mem_support_iff.mpr ht), ?_⟩
  intro t ht kt et
  have h : AtExpected x y t := ⟨ht,kt,et⟩
  exact ⟨_,(ENat.coe_toNat (finite_zero p h)).symm,
    (T.local_number p h).trans (euler_of_vanishing _ _ _ (hv t h))⟩

theorem TorBounds.independent (T U : TorBounds X) (x y : X) :
    T.weights.pair x y = U.weights.pair x y := by
  ext t
  by_cases k : Proper x y ∧ AtExpected x y t
  · rw [T.local_number k.1 k.2, U.local_number k.1 k.2]
    exact (euler_stable (T.eventuallyZero x y t k.1 k.2) (le_max_left _ (U.bound t))).symm.trans
      (euler_stable (U.eventuallyZero x y t k.1 k.2) (le_max_right _ _))
  · rw [Weights.pair_eq,Weights.pair_eq,Weights.coeff,Weights.coeff,if_neg k,if_neg k]

end Serre

section Moving

/-- S に属する全ての閉包と適切に交わる主因子で生成する部分群。 -/
def safe (S : Finset X) : AddSubgroup (Cycle X) :=
  AddSubgroup.closure {a | Principal a ∧ Meets S a}

theorem safe_le (S : Finset X) (m : ℤ) : safe S ≤ relations X m := by
  apply (AddSubgroup.closure_le _).mpr
  intro a ha
  exact AddSubgroup.subset_closure (Or.inl ha.1)

theorem cl_eq_of_safe {S : Finset X} {a b : Cycle X} (m : ℤ)
    (h : a - b ∈ safe S) : cl m a = cl m b :=
  (QuotientAddGroup.eq_iff_sub_mem).mpr (safe_le S m h)

/-- 一度の射影と変形から必要な条件。r は残余サイクル、o は一般位置の切断。
S は初めから適切に交わっている制約、U は今回満たすべき全制約。
次数を保ち、残余の各成分で超過量が真に減少する。 -/
structure ResidualStep (X : Scheme.{0}) where
  excess : Finset X → X → ℕ
  improve : ∀ (S U : Finset X), S ⊆ U → ∀ x : X, Good S x → ¬ Good U x →
    ∃ r o : Cycle X, gen x + r - o ∈ safe S ∧ Meets U o ∧ Pure (Order.coheight x) o ∧
      ∀ y ∈ r.support, Good S y ∧ Order.coheight y = Order.coheight x ∧
        excess U y < excess U x

def Movable (S U : Finset X) (i : ℕ∞) (a : Cycle X) : Prop :=
  ∃ b : Cycle X, Meets U b ∧ Pure i b ∧ a - b ∈ safe S

variable {S U : Finset X} {i : ℕ∞}

theorem Movable.sum {a b : Cycle X} (h : Movable S U i a) (k : Movable S U i b) :
    Movable S U i (a + b) := by
  obtain ⟨u,hu,pu,eu⟩ := h
  obtain ⟨v,hv,pv,ev⟩ := k
  exact ⟨u+v, fun x hx => (supp_add hx).elim (hu x) (hv x),
    fun x hx => (supp_add hx).elim (pu x) (pv x),
    by rw [← sub_add_sub_comm]; exact (safe S).add_mem eu ev⟩

theorem Movable.smul (n : ℤ) {a : Cycle X} (h : Movable S U i a) :
    Movable S U i (n • a) := by
  obtain ⟨u,hu,pu,eu⟩ := h
  exact ⟨n • u, fun x hx => hu x (supp_smul hx), fun x hx => pu x (supp_smul hx),
    by rw [← smul_sub]; exact (safe S).zsmul_mem eu _⟩

theorem movable_support (a : Cycle X) (h : ∀ x ∈ a.support, Movable S U i (gen x)) :
    Movable S U i a :=
  support_induction (P := Movable S U i)
    ⟨0,by simp [Meets],by simp [Pure],by simp⟩
    (fun _ _ h k => h.sum k) (fun n _ h => h.smul n) a h

namespace ResidualStep
variable (M : ResidualStep X)

theorem prime_move (M : ResidualStep X) (hs : S ⊆ U) (x : X) (hx : Good S x) :
    Movable S U (Order.coheight x) (gen x) := by
  induction x using WellFounded.induction (measure (M.excess U)).wf with
  | h x ih =>
    by_cases hg : Good U x
    · exact ⟨gen x,fun y hy => (gen_mem x hy).symm ▸ hg,
        fun y hy => congrArg Order.coheight (gen_mem x hy), by simp⟩
    obtain ⟨r,o,he,ho,po,hr⟩ := M.improve S U hs x hx hg
    have mv : Movable S U (Order.coheight x) r := by
      apply movable_support
      intro y hy
      obtain ⟨ky,ey,ly⟩ := hr y hy
      rw [← ey]
      exact ih y ly ky
    obtain ⟨b,hb,pb,eb⟩ := mv
    rw [sub_eq_add_neg] at eb
    refine ⟨o + (-1 : ℤ) • b, fun y hy => (supp_add hy).elim (ho y)
      (fun e => hb y (supp_smul e)), fun y hy => (supp_add hy).elim (po y)
      (fun e => pb y (supp_smul e)),?_⟩
    rw [neg_one_smul,show gen x - (o + -b) = (gen x + r - o) - (r + -b) by abel]
    exact (safe S).sub_mem he eb

theorem representative (M : ResidualStep X) (S : Finset X) (x : X) (m : ℤ) :
    ∃ b : Cycle X, Meets S b ∧ Pure (Order.coheight x) b ∧ cl m b = prime m x := by
  obtain ⟨b,hb,pb,eb⟩ := M.prime_move (Finset.empty_subset S) x (by simp [Good])
  exact ⟨b,hb,pb,(cl_eq_of_safe m eb).symm⟩

theorem move_class (M : ResidualStep X) (S : Finset X) (a : CH X m) :
    ∃ b : Cycle X, Meets S b ∧ cl m b = a := by
  induction a using on_primes with
  | h0 => exact ⟨0,by simp [Meets],map_zero _⟩
  | hadd a b ha hb =>
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    exact ⟨u+v, fun y hy => (supp_add hy).elim (hu y) (hv y),map_add _ _ _⟩
  | hsmul n a ha =>
    obtain ⟨u,hu,rfl⟩ := ha
    exact ⟨n • u, fun y hy => hu y (supp_smul hy), map_zsmul _ _ _⟩
  | hp x =>
    obtain ⟨b,hb,_,h⟩ := M.representative S x m
    exact ⟨b,hb,h⟩

/-- 有限個の条件を満たす素サイクル上の値だけで準同型を比較できる。 -/
theorem ext_good (M : ResidualStep X) (S : Finset X) {A : Type*} [AddCommGroup A]
    (f g : CH X m →+ A) (h : ∀ x, Good S x → f (prime m x) = g (prime m x)) :
    f = g := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b,hb,rfl⟩ := M.move_class S a
  exact linear_support (f.comp (cl m)) (g.comp (cl m)) b fun x hx => h x (hb x hx)

end ResidualStep
end Moving

namespace Weights
variable [NoetherianSpace X] [FiniteDimensionalOrder X] (W : Weights X)

/-- 適切に交わる主因子一つについての局所的検査。任意の有理同値の検査ではない。 -/
def PrincipalTest : Prop :=
  ∀ (x : X) (d : Cycle X), Principal d → Against x d →
    cl 0 (W.raw (gen x) d) = 0

variable (M : ResidualStep X) (H : W.PrincipalTest)

include H in
theorem single_relation (m : ℤ) (x : X) {d : Cycle X} (hd : Principal d)
    (ha : Against x d) : cl m (W.raw (gen x) d) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr
    (relations_zero_le m ((QuotientAddGroup.eq_zero_iff _).mp (H x d hd ha)))

include H in
theorem controlled (m : ℤ) {S : Finset X} {x : X} (hx : x ∈ S)
    {a : Cycle X} (ha : a ∈ safe S) : cl m (W.raw (gen x) a) = 0 := by
  induction ha using AddSubgroup.closure_induction with
  | mem d hd => exact W.single_relation H m x hd.1 (fun y hy => hd.2 y hy x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | neg a _ ha => rw [map_neg,map_neg,ha,neg_zero]

/- 有理同値の表示の中間項を含む有限個の条件を取り出す。
表示の和で相殺される成分を無視すると、ここでの議論は成立しない。 -/
include H in
theorem relation_tests {a : Cycle X} (ha : a ∈ relations X m) :
    ∃ S : Finset X, ∀ y : X, Good S y → cl m (W.raw (gen y) a) = 0 := by
  induction ha using AddSubgroup.closure_induction with
  | mem d hd =>
    rcases hd with hp | ⟨w,rfl⟩
    · exact ⟨d.support,fun y hy => W.single_relation H m y hp
        (fun z hz => (hy z hz).symm)⟩
    · exact ⟨∅,fun y _ => by rw [map_zsmul,map_zsmul,multiple_zero]⟩
  | zero => exact ⟨∅,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨S,hS⟩ := ha
    obtain ⟨U,hU⟩ := hb
    refine ⟨S ∪ U,fun y hy => ?_⟩
    rw [map_add,map_add,hS y (fun _ h => hy _ (Finset.mem_union_left _ h)),
      hU y (fun _ h => hy _ (Finset.mem_union_right _ h)),zero_add]
  | neg a _ ha =>
    obtain ⟨S,hS⟩ := ha
    exact ⟨S,fun y hy => by rw [map_neg,map_neg,hS y hy,neg_zero]⟩

theorem zero_of_support {a b : Cycle X}
    (h : ∀ x ∈ a.support, cl m (W.raw (gen x) b) = 0) :
    cl m (W.raw a b) = 0 :=
  linear_support ((cl m).comp (W.raw.flip b)) 0 a h

/- 移動後の素サイクルは全中間項と適切に交わる。元の素サイクルに戻す際に
移動の過程を制御する必要があるのは、最終的な関係式の台だけである。 -/
include M H in
theorem vanish_prime {a : Cycle X} (ha : a ∈ relations X m) {x : X}
    (hx : Against x a) : cl m (W.raw (gen x) a) = 0 := by
  obtain ⟨S,hs⟩ := W.relation_tests H ha
  obtain ⟨b,hb,_,eb⟩ := M.prime_move (Finset.subset_union_left (s₁ := a.support) (s₂ := S)) x
    (fun y hy => (hx y hy).symm)
  have k : cl m (W.raw b a) = 0 :=
    W.zero_of_support fun y hy => hs y (fun z hz => hb y hy z (Finset.mem_union_right _ hz))
  have l : cl m (W.raw a (gen x - b)) = 0 :=
    W.zero_of_support fun y hy => W.controlled H m hy eb
  rw [map_sub,map_sub,W.raw_comm a b,k,sub_zero,W.raw_comm] at l
  exact l

include M H in
theorem vanish {a b : Cycle X} (hb : b ∈ relations X m)
    (h : Meets a.support b) : cl m (W.raw a b) = 0 :=
  W.zero_of_support fun x hx => W.vanish_prime M H hb (fun y hy => h y hy x hx)

omit [NoetherianSpace X] [FiniteDimensionalOrder X] in
theorem meets_flip {a b : Cycle X} (h : Meets a.support b) : Meets b.support a :=
  fun x hx y hy => (h y hy x hx).symm

theorem agrees {a b c : Cycle X} (hb : Meets a.support b) (hc : Meets a.support c)
    (he : cl m b = cl m c) (M : ResidualStep X) (H : W.PrincipalTest) :
    cl m (W.raw a b) = cl m (W.raw a c) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  apply W.vanish M H (QuotientAddGroup.eq_iff_sub_mem.mp he)
  intro x hx
  exact (Finset.mem_union.mp (Finsupp.support_sub hx)).elim (hb x) (hc x)

def value (a : Cycle X) (v : CH X m) : CH X m :=
  cl m (W.raw a (M.move_class a.support v).choose)

include H in
theorem value_mk (a b : Cycle X) (h : Meets a.support b) :
    W.value M a (cl m b) = cl m (W.raw a b) := by
  obtain ⟨hp,he⟩ := (M.move_class a.support (cl m b)).choose_spec
  exact W.agrees hp h he M H

def row (a : Cycle X) (H : W.PrincipalTest) (m : ℤ) : CH X m →+ CH X m where
  toFun := W.value M a
  map_zero' := by
    have e := W.value_mk (m := m) M H a 0 (by simp [Meets])
    simpa using e
  map_add' u v := by
    obtain ⟨b,hb,rfl⟩ := M.move_class a.support u
    obtain ⟨c,hc,rfl⟩ := M.move_class a.support v
    rw [← map_add, W.value_mk M H a (b+c) (fun x hx => (supp_add hx).elim (hb x) (hc x)),
      W.value_mk M H a b hb,W.value_mk M H a c hc,map_add,map_add]

theorem row_mk (a b : Cycle X) (h : Meets a.support b) :
    W.row M a H m (cl m b) = cl m (W.raw a b) := W.value_mk M H a b h

def rows (H : W.PrincipalTest) (m : ℤ) : Cycle X →+ CH X m →+ CH X m where
  toFun a := W.row M a H m
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    obtain ⟨b,rfl⟩ := cl_surj m v
    rw [W.row_mk M H 0 b (by simp [Meets,Good]),map_zero]
    simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro v
    obtain ⟨c,hc,rfl⟩ := M.move_class (a.support ∪ b.support) v
    rw [AddMonoidHom.add_apply,
      W.row_mk M H (a+b) c (fun x hx y hy => hc x hx y (Finsupp.support_add hy)),
      W.row_mk M H a c (fun x hx y hy => hc x hx y (Finset.mem_union_left _ hy)),
      W.row_mk M H b c (fun x hx y hy => hc x hx y (Finset.mem_union_right _ hy)),
      map_add,AddMonoidHom.add_apply,map_add]

def meet (H : W.PrincipalTest) (m : ℤ) : CH X m →+ CH X m →+ CH X m :=
  QuotientAddGroup.lift (relations X m) (W.rows M H m) (by
    intro a ha
    apply AddMonoidHom.ext
    intro v
    obtain ⟨b,hb,rfl⟩ := M.move_class a.support v
    change W.row M a H m (cl m b) = 0
    rw [W.row_mk M H a b hb,W.raw_comm]
    exact W.vanish M H ha (meets_flip hb))

theorem proper_meet {a b : Cycle X} (h : Meets a.support b) :
    W.meet M H m (cl m a) (cl m b) = cl m (W.raw a b) := W.row_mk M H a b h

theorem comm (u v : CH X m) : W.meet M H m u v = W.meet M H m v u := by
  obtain ⟨a,rfl⟩ := cl_surj m u
  obtain ⟨b,hb,rfl⟩ := M.move_class a.support v
  rw [W.proper_meet M H hb, W.proper_meet M H (meets_flip hb), W.raw_comm]

theorem proper_prime {x y : X} (h : Proper x y) :
    W.meet M H m (prime m x) (prime m y) = cl m (W.pair x y) := by
  have e : Meets (gen x).support (gen y) := by
    intro s hs t ht
    rw [gen_mem x ht,gen_mem y hs]
    exact h.symm
  rw [← W.raw_gen]
  exact W.proper_meet M H e

/-- 適切な交叉での値と加法性から全ての積が一意に定まる。 -/
theorem unique (f : CH X m →+ CH X m →+ CH X m)
    (hf : ∀ x y : X, Proper x y → f (prime m x) (prime m y) = cl m (W.pair x y)) :
    f = W.meet M H m := by
  apply ext_prime
  intro x
  refine M.ext_good {x} _ _ ?_
  intro y hy
  have h := (hy x (by simp)).symm
  rw [W.proper_prime M H h,hf x y h]

theorem reduce_meet (m : ℤ) (u v : CH X 0) :
    reduce m (W.meet M H 0 u v) = W.meet M H m (reduce m u) (reduce m v) := by
  obtain ⟨a,rfl⟩ := cl_surj 0 u
  obtain ⟨b,hb,rfl⟩ := M.move_class a.support v
  rw [W.proper_meet M H hb]
  exact (W.proper_meet M H hb).symm

def table (m : ℤ) (H : W.PrincipalTest) : Table X m where
  entry x y := W.meet M H m (prime m x) (prime m y)
  swap x y := W.comm M H _ _
  principal x d hd := by
    have e : linear (fun y => W.meet M H m (prime m x) (prime m y)) =
        (W.meet M H m (prime m x)).comp (cl m) := by
      apply Finsupp.addHom_ext
      intro y n
      rw [linear_single,AddMonoidHom.comp_apply,cl_single,map_zsmul]
    rw [e,AddMonoidHom.comp_apply,cl_principal _ hd,map_zero]

theorem table_meet (m : ℤ) :
    (W.table M m H).meet = W.meet M H m := by
  apply ext_prime
  intro x
  apply ext_prime
  intro y
  exact (W.table M m H).meet_prime x y

/-- 結合律の局所入力は適切な三重交叉だけに課す。 -/
def LocalAssoc : Prop :=
  ∀ x y z : X, Proper x y → Proper y z → Proper x z → Triple x y z →
    W.raw (W.pair x y) (gen z) = W.raw (gen x) (W.pair y z)

theorem assoc_proper (A : W.LocalAssoc) (m : ℤ) {x y z : X}
    (xy : Proper x y) (yz : Proper y z) (xz : Proper x z) (h : Triple x y z) :
    W.meet M H m (W.meet M H m (prime m x) (prime m y)) (prime m z) =
    W.meet M H m (prime m x) (W.meet M H m (prime m y) (prime m z)) := by
  have k : Meets (W.pair x y).support (gen z) := by
    intro u hu v hv
    obtain ⟨a,b,e⟩ := W.pair_support hv
    rw [gen_mem z hu]
    apply Proper.symm
    intro t hvt hzt
    rw [e]
    exact h t (a.trans hvt) (b.trans hvt) hzt
  have l : Meets (gen x).support (W.pair y z) := by
    intro u hu v hv
    obtain ⟨a,b,e⟩ := W.pair_support hu
    rw [gen_mem x hv]
    apply Proper.symm
    intro t hxt hut
    rw [e,← add_assoc]
    exact h t hxt (a.trans hut) (b.trans hut)
  rw [W.proper_prime M H xy, W.proper_prime M H yz]
  exact (W.proper_meet M H k).trans
    ((congrArg (cl m) (A x y z xy yz xz h)).trans (W.proper_meet M H l).symm)

/-- 第二因子、次いで第三因子を動かす。三重交叉の移動は別途仮定しない。 -/
theorem assoc (A : W.LocalAssoc) (a b c : CH X m) :
    W.meet M H m (W.meet M H m a b) c = W.meet M H m a (W.meet M H m b c) := by
  let f := W.meet M H m
  suffices h : (f.flip c).comp (f.flip b) = f.flip (f b c) from DFunLike.congr_fun h a
  apply ext_prime
  intro x
  suffices h : (f.flip c).comp (f (prime m x)) = (f (prime m x)).comp (f.flip c) from
    DFunLike.congr_fun h b
  refine M.ext_good {x} _ _ ?_
  intro y hy
  have xy := (hy x (by simp)).symm
  obtain ⟨S,hs⟩ := triple_tests xy
  suffices h : f (f (prime m x) (prime m y)) = (f (prime m x)).comp (f (prime m y)) from
    DFunLike.congr_fun h c
  refine M.ext_good S _ _ ?_
  intro z hz
  obtain ⟨xz,yz,h⟩ := hs z hz
  exact W.assoc_proper M H A m xy yz xz h

omit [NoetherianSpace X] [FiniteDimensionalOrder X] in
theorem graded_ext {A : Type*} [AddCommGroup A] (g : CH X m →+ A) (G : AddSubgroup A)
    {a : CH X m} {i : ℕ} (ha : a ∈ degree X m i)
    (h : ∀ x : X, Order.coheight x = i → g (prime m x) ∈ G) : g a ∈ G := by
  obtain ⟨z,hz,rfl⟩ := ha
  exact support_induction (P := fun w => g (cl m w) ∈ G)
    (by rw [map_zero,map_zero];exact G.zero_mem)
    (fun u v hu hv => by rw [map_add,map_add];exact G.add_mem hu hv)
    (fun n u hu => by rw [map_zsmul,map_zsmul];exact G.zsmul_mem hu _)
    z (fun x hx => h x (hz x (Finsupp.mem_support_iff.mp hx)))

theorem graded {a b : CH X m} {i j : ℕ} (ha : a ∈ degree X m i) (hb : b ∈ degree X m j) :
    W.meet M H m a b ∈ degree X m (i+j) := by
  let f := W.meet M H m
  refine graded_ext (f.flip b) _ ha ?_
  intro x hx
  refine graded_ext (f (prime m x)) _ hb ?_
  intro y hy
  obtain ⟨v,hv,pv,ev⟩ := M.representative {x} y m
  rw [← ev]
  have hh : Meets (gen x).support v := by
    intro t ht u hu
    rw [gen_mem x hu]
    exact hv t ht x (by simp)
  change W.meet M H m (cl m (gen x)) (cl m v) ∈ _
  rw [W.proper_meet M H hh]
  have hp : Pure ((i+j : ℕ) : ℕ∞) (W.raw (gen x) v) := by
    refine support_induction (P := fun w => Pure ((i+j : ℕ) : ℕ∞) (W.raw (gen x) w))
      (by simp [Pure]) ?_ ?_ v ?_
    · intro u w hu hw
      rw [map_add]
      exact fun t ht => (supp_add ht).elim (hu t) (hw t)
    · intro n w hw
      rw [map_zsmul]
      exact fun t ht => hw t (supp_smul ht)
    · intro t ht
      rw [W.raw_gen]
      intro p hp
      rw [(W.pair_support hp).2.2,hx,pv t ht,hy,Nat.cast_add]
  exact ⟨_,fun t ht => hp t (Finsupp.mem_support_iff.mpr ht),rfl⟩

end Weights

section Unit
open CategoryTheory

theorem higher_bot {R : Type} [CommRing R] (I : Ideal R) (i : ℕ) : higher I ⊥ i = 0 := by
  letI : Module.Projective R (R ⧸ (⊥ : Ideal R)) :=
    Module.Projective.of_equiv (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).symm
  haveI : Projective (ModuleCat.of R (R ⧸ (⊥ : Ideal R))) :=
    ModuleCat.projective_of_categoryTheory_projective _
  apply Module.length_eq_zero_iff.mpr
  exact ModuleCat.subsingleton_of_isZero
    (isZero_Tor_succ_of_projective (ModuleCat R) (ModuleCat.of R (R ⧸ I))
      (ModuleCat.of R (R ⧸ (⊥ : Ideal R))) i)

theorem vanishing_self (x : X) : vanishing (specializes_refl x) =
    IsLocalRing.maximalIdeal (LocalRing x) := by
  unfold vanishing germ
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem maximal_colength {R : Type} [CommRing R] [IsLocalRing R] :
    Order.coheight (IsLocalRing.maximalIdeal R) = 1 := by
  rw [← Module.length_quotient]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_quot_maximal.mpr ⟨_,inferInstance,⟨LinearEquiv.refl R _⟩⟩

variable [IsIntegral X]

theorem vanishing_generic (x : X) : vanishing (genericPoint_specializes x) = ⊥ := by
  ext a
  change (¬ IsUnit (algebraMap (X.presheaf.stalk x) X.functionField a)) ↔ a = 0
  rw [isUnit_iff_ne_zero,not_ne_iff,
    map_eq_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)]

theorem generic_proper (x : X) : Proper x (genericPoint X) := by
  intro t h _
  rw [Curve.generic_height,add_zero]
  exact Order.coheight_anti (show t ≤ x from h)

variable [NoetherianSpace X] [FiniteDimensionalOrder X]

theorem TorBounds.generic_pair (T : TorBounds X) (x : X) :
    T.weights.pair x (genericPoint X) = gen x := by
  ext t
  by_cases e : t = x
  · subst t
    have he : AtExpected x (genericPoint X) x :=
      ⟨specializes_refl x,genericPoint_specializes x,by rw [Curve.generic_height,add_zero]⟩
    rw [T.local_number (generic_proper x) he, gen,Finsupp.single_eq_same]
    change euler (vanishing (specializes_refl x)) (vanishing (genericPoint_specializes x))
      (T.bound x) = 1
    rw [vanishing_generic,vanishing_self,euler_of_vanishing _ _ _ (higher_bot _),sup_bot_eq,
      maximal_colength]
    rfl
  · rw [gen,Finsupp.single_eq_of_ne e]
    by_contra h
    obtain ⟨ht,_,et⟩ := T.weights.pair_support (Finsupp.mem_support_iff.mpr h)
    rw [Curve.generic_height,add_zero] at et
    exact (Order.coheight_strictAnti
      (show t < x from ⟨ht,fun k => e (Specializes.antisymm ht k).eq.symm⟩)
      (Order.coheight_lt_top x)).ne et.symm

theorem TorBounds.unit (T : TorBounds X) (M : ResidualStep X) (H : T.weights.PrincipalTest)
    (a : CH X m) : T.weights.meet M H m (prime m (genericPoint X)) a = a := by
  suffices h : T.weights.meet M H m (prime m (genericPoint X)) = AddMonoidHom.id _ from
    DFunLike.congr_fun h a
  apply ext_prime
  intro x
  rw [T.weights.comm M H,T.weights.proper_prime M H (generic_proper x),T.generic_pair]
  rfl


/-- 商群そのものに可換環の構造を入れる。局所的に使うための定義。 -/
@[reducible] def TorBounds.chowRing (T : TorBounds X) (M : ResidualStep X)
    (H : T.weights.PrincipalTest) (A : T.weights.LocalAssoc) (m : ℤ) : CommRing (CH X m) where
  __ := (inferInstance : AddCommGroup (CH X m))
  one := prime m (genericPoint X)
  mul := fun a b => T.weights.meet M H m a b
  mul_assoc := T.weights.assoc M H A
  mul_comm := T.weights.comm M H
  one_mul := T.unit M H
  mul_one a := (T.weights.comm M H _ _).trans (T.unit M H a)
  zero_mul a := map_zero ((T.weights.meet M H m).flip a)
  mul_zero a := map_zero (T.weights.meet M H m a)
  left_distrib a b c := map_add (T.weights.meet M H m a) b c
  right_distrib a b c := map_add ((T.weights.meet M H m).flip c) a b

omit [IsIntegral X] in
/-- 移動方法も Tor の切断範囲も積を変えない。 -/
theorem TorBounds.choice_independent (T U : TorBounds X) (M N : ResidualStep X)
    (H : T.weights.PrincipalTest) (K : U.weights.PrincipalTest) (m : ℤ) :
    T.weights.meet M H m = U.weights.meet N K m := by
  apply U.weights.unique N K
  intro x y p
  rw [T.weights.proper_prime M H p,T.independent U]

end Unit



section Hyperplanes

/-- 局所方程式で被約な素因子を切り出す大域切断。 -/
structure PrimeSection (L : Frames X) where
  s : L.Section
  d : X
  codim : Order.coheight d = 1
  zeros : ∀ t, ¬ IsUnit (s.eqn t) ↔ d ⤳ t
  ideal : ∀ t, ∀ h : d ⤳ t, Ideal.span {s.eqn t} = vanishing h

namespace PrimeSection
variable {L : Frames X} (D : PrimeSection L)
    (dim : ∀ x y : X, y ⋖ x → Order.coheight y = Order.coheight x + 1)

theorem proper {x : X} (hx : IsUnit (D.s.eqn x)) : Proper x D.d := by
  intro t ht kt
  rw [D.codim]
  exact Order.coheight_add_one_le
    (show t < x from ⟨ht,fun k => (D.zeros x).mpr (kt.trans k) hx⟩)

variable [FiniteDimensionalOrder X]

theorem cover {x t : X} (hx : IsUnit (D.s.eqn x)) (h : AtExpected x D.d t) :
    t ⋖ x := by
  refine ⟨⟨h.1,fun k => (D.zeros x).mpr (h.2.1.trans k) hx⟩,?_⟩
  intro y hty hyx
  have hlt := Order.coheight_strictAnti hty (Order.coheight_lt_top _)
  rw [h.2.2,D.codim] at hlt
  exact hlt.not_ge (Order.coheight_add_one_le hyx)

variable [AlgebraicGeometry.IsNoetherian X]

include dim in
/-- 既存の第一 Chern 類のサイクルが、二つの閉包の局所環の交叉長を与える。 -/
theorem length_cut {x : X} (hx : IsUnit (D.s.eqn x)) :
    LengthMeet x D.d (D.s.data x hx).cycle := by
  constructor
  · intro t ht
    have h : t ⋖ x := by
      by_contra hn
      exact ht ((D.s.data x hx).away hn)
    refine ⟨h.1.le, (D.zeros t).mp ?_, by rw [dim x t h,D.codim]⟩
    intro hu
    apply ht
    rw [CutData.atPoint _ h]
    change ((colength h.1.le (D.s.eqn t)).toNat : ℤ) = 0
    simp [colength,Ideal.span_singleton_eq_top.mpr hu]
  · intro t ht kt et
    have h := D.cover hx (show AtExpected x D.d t from ⟨ht,kt,et⟩)
    rw [CutData.atPoint _ h, ← D.ideal t kt]
    exact ⟨_,(ENat.coe_toNat (colength_finite h ((D.s.data x hx).generic t h))).symm,rfl⟩

variable [IsIntegral X]

omit [FiniteDimensionalOrder X] [AlgebraicGeometry.IsNoetherian X] in
theorem generic_unit : IsUnit (D.s.eqn (genericPoint X)) := by
  by_contra hn
  have h := (D.zeros _).mp hn
  have e := (Specializes.antisymm h (genericPoint_specializes _)).eq
  have k := D.codim
  rw [e,Curve.generic_height] at k
  exact zero_ne_one k

include dim in
theorem first_generic (m : ℤ) : L.firstPrime m (genericPoint X) = prime m D.d := by
  have hp : LengthMeet D.d (genericPoint X) (gen D.d) := by
    constructor
    · intro t ht
      have e := gen_mem D.d (Finsupp.mem_support_iff.mpr ht)
      subst t
      exact ⟨specializes_refl _,genericPoint_specializes _, by rw [Curve.generic_height,add_zero]⟩
    · intro t ht _ et
      rw [Curve.generic_height,add_zero] at et
      have e : t = D.d := by
        by_contra hn
        exact (Order.coheight_strictAnti
          (show t < D.d from ⟨ht,fun k => hn (Specializes.antisymm ht k).eq.symm⟩)
          (Order.coheight_lt_top _)).ne et.symm
      subst t
      refine ⟨1,?_,by simp [gen]⟩
      change Order.coheight (vanishing (specializes_refl D.d) ⊔
        vanishing (genericPoint_specializes D.d)) = _
      rw [vanishing_self,vanishing_generic,sup_bot_eq,maximal_colength]
      rfl
  have he := (D.length_cut dim D.generic_unit).symm.unique hp
  rw [← L.firstPrime_eq m D.s D.generic_unit]
  exact congrArg (cl m) he

end PrimeSection

variable [FiniteDimensionalOrder X] [AlgebraicGeometry.IsNoetherian X] [IsIntegral X]
    (L : Frames X) (T : TorBounds X) (M : ResidualStep X) (H : T.weights.PrincipalTest)
    (dim : ∀ x y : X, y ⋖ x → Order.coheight y = Order.coheight x + 1)

/-- 各点を避ける素因子が存在し、その点の閉包との交叉で高次 Tor が消える。 -/
def PrimeSections : Prop :=
  ∀ x : X, ∃ D : PrimeSection L, IsUnit (D.s.eqn x) ∧
    ∀ t, ∀ h : AtExpected x D.d t, ∀ i, higher (vanishing h.1) (vanishing h.2.1) i = 0

include dim in
theorem TorBounds.first_prime (B : PrimeSections L) (m : ℤ) (x : X) :
    T.weights.meet M H m (L.firstPrime m (genericPoint X)) (prime m x) =
    L.firstPrime m x := by
  obtain ⟨D,hx,hv⟩ := B x
  have e := (T.lengthMeet (D.proper hx) hv).unique (D.length_cut dim hx)
  rw [D.first_generic dim, T.weights.comm, T.weights.proper_prime M H (D.proper hx),
    e,← L.firstPrime_eq m D.s hx]
  rfl

include dim M T H in
theorem TorBounds.kills (B : PrimeSections L) (m : ℤ) : Kills (L.firstPrime m) := by
  let f := T.weights.meet M H m (L.firstPrime m (genericPoint X))
  have e : linear (L.firstPrime m) = f.comp (cl m) := by
    apply Finsupp.addHom_ext
    intro x n
    rw [linear_single,AddMonoidHom.comp_apply,cl_single,map_zsmul]
    exact congrArg (fun u => n • u) (T.first_prime L M H dim B m x).symm
  intro z hz
  rw [e,AddMonoidHom.comp_apply,cl_principal m hz,map_zero]

theorem TorBounds.cap_eq (B : PrimeSections L) (m : ℤ) :
    L.cap m (T.kills L M H dim B m) =
      T.weights.meet M H m (L.firstPrime m (genericPoint X)) := by
  apply ext_prime
  intro x
  rw [Frames.cap_prime,T.first_prime L M H dim B]

end Hyperplanes

end H4.Generic.Cycles.Product.Moving
end
