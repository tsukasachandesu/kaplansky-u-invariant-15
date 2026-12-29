import H4EulerBasis
import H4EulerFormula

/-!
# 局所自明な射影束の Chow 群の射影束公式

各閉部分の一般点で超平面の冪を制限し、既存のセルによる
Noether 帰納法で整数係数の生成を証明する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Projective
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  (r : ℕ) (u : A →+ B) (h : AddMonoid.End B) (p : B →+ A)

theorem power_range (j : ℕ) (hj : j ≤ r) (x : A) : (h^j) (u x) ∈ (powers r u h).range := by
  let i : Fin (r+1) := ⟨r-j,by omega⟩
  let v := fun i : Fin (r+1) => (h^(r-i.val)).comp u
  refine ⟨Pi.single i x,(column v i x).trans ?_⟩
  dsimp only [v,AddMonoidHom.comp_apply]
  rw [show r-i.val = j from Nat.sub_sub_self hj]

variable (norm : ∀ j : ℕ, j ≤ r → ∀ x, p ((h^j) (u x)) = if j = r then x else 0)
    (surj : Function.Surjective (powers r u h))
include norm surj

theorem projective_basis : Function.Bijective (powers r u h) :=
  ⟨fun _ _ w => independent r u h p norm (congrArg (pushes r h p) w),surj⟩

theorem test_ext {x y : B} (e : ∀ i : ℕ, i ≤ r → p ((h^i) x) = p ((h^i) y)) : x = y := by
  obtain ⟨v,rfl⟩ := surj x
  obtain ⟨w,rfl⟩ := surj y
  have eq : (pushes r h p).comp (powers r u h) v = (pushes r h p).comp (powers r u h) w :=
    funext fun i => e i.val (Nat.le_of_lt_succ i.isLt)
  exact congrArg (powers r u h) (independent r u h p norm eq)
end

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

omit [CharZero k] [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X] in
private theorem generic_fiber {T : Scheme.{0}} [IsIntegral T] {j : T ⟶ B.Y}
    {x : X} (a : Fiber.Over B.f x j) : j (genericPoint T) = Flag.liftPoint B.f x := by
  obtain ⟨t,ht⟩ := (a _).mpr (Flag.projection B.f x)
  have u := (genericPoint_specializes t).map j.continuous
  rw [ht] at u
  exact (Specializes.antisymm u
    ((Flag.le_lift B.f (j (genericPoint T)) x).mpr (le_of_eq (a.image _)))).eq

section
variable {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ X) [IsClosedImmersion i]

omit [CharZero k] [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
  [Smooth B.f] [GeometricallyIntegral B.f] [IsIntegral D] in
private theorem section_qp :
    QuasiProjective (pullback.snd i B.f ≫ₘ B.f ≫ₘ p) := by
  obtain ⟨n,h,hh,e⟩ := B.qp
  exact ⟨n,pullback.snd i B.f ≫ₘ h,inferInstance,by rw [Category.assoc,e]⟩

local instance : AlgebraicGeometry.IsNoetherian (total i B.f) := by
  have := source_noetherian p B
  exact noeth (pullback.snd i B.f)

local instance : AlgebraicGeometry.IsNoetherian (fiber i B.f) :=
  noeth (pullback.fst (H4.Generic.eta D ≫ₘ i) B.f)

local instance : Flat (incl i B.f) := by
  have : Flat (H4.Generic.eta D) := H4.Generic.flatStalk D (genericPoint D)
  rw [H4.Generic.Cycles.factorization]
  infer_instance

abbrev cutOver := Work.T04.first ((frames l).pull (pullback.snd i B.f)) 0 (section_qp B i)

omit [AlgebraicGeometry.IsNoetherian X] [GeometricallyIntegral B.f] [IsIntegral D] in
theorem close_power (n : ℕ) (z : CH (total i B.f) 0) :
    closedPush (pullback.snd i B.f) 0 ((cutOver B l i ^ n) z) =
      (c₁ B 0 l ^ n) (closedPush (pullback.snd i B.f) 0 z) := by
  have := source_noetherian p B
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (Work.T04.first_closedPush B.qp (frames l) 0 _ (section_qp B i) _).trans
      (congrArg (c₁ B 0 l) ih)

variable [Infinite D.functionField] (e : projectiveSpace D.functionField r ≅ fiber i B.f)

abbrev atField :=
  ((frames l).pull (pullback.snd i B.f)).pull (incl i B.f) |>.pull e.hom

omit [AlgebraicGeometry.IsNoetherian X] [GeometricallyIntegral B.f] in
theorem restrict_power (n : ℕ) :
    let K := D.functionField
    let x := Plane.eta K r
    let h := Work.T04.first (atField B l i e) 0 (Plane.qp K r)
    resCH i B.f 0 ((cutOver B l i ^ n) (prime 0 (incl i B.f (e.hom x)))) =
      closedPush e.hom 0 ((h^n) (prime 0 x)) := by
  dsimp only
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,AddMonoid.End.one_apply,AddMonoid.End.one_apply]
    have h (y : fiber i B.f) : resCH i B.f 0 (prime 0 (incl i B.f y)) = prime 0 y := by
      change cl 0 (Low.onOpen (incl i B.f) (Finsupp.single (incl i B.f y) 1)) = _
      rw [onOpen_single]
      rfl
    rw [h]
    exact (closedPush_single _ _ _ _).symm
  | succ n ih =>
    let L := (frames l).pull (pullback.snd i B.f)
    let T := L.pull (incl i B.f)
    let v := Work.T04.first (atField B l i e) 0 (Plane.qp D.functionField r)
    have shift : (resCH i B.f 0).comp (cutOver B l i) =
        (T.cap 0 (Work.T04.kills_restrict _ L 0 (Work.T04.kills (section_qp B i) L 0))).comp
          (resCH i B.f 0) := DFunLike.ext _ _ (Work.T04.first_generic i B.f (section_qp B i) L 0)
    have move : (T.cap 0 (Work.T04.kills_restrict _ L 0 (Work.T04.kills (section_qp B i) L 0))).comp
        (closedPush e.hom 0) = (closedPush e.hom 0).comp v := by
      apply ext_prime
      intro y
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
        show closedPush e.hom 0 (prime 0 y) = prime 0 (e.hom y) from closedPush_single _ _ _ _,
        H4.Generic.Cycles.Frames.cap_prime]
      unfold v
      rw [Work.T04.first_prime]
      exact (T.closedPush_firstPrime e.hom 0 y).symm
    rw [pow_succ',pow_succ']
    exact (DFunLike.congr_fun shift _).trans ((congrArg _ ih).trans (DFunLike.congr_fun move _))
end

include c in
theorem every_fiber (N : AddSubgroup (CH B.Y 0))
    (gen : ∀ j : ℕ, j ≤ r → ∀ x : X, (c₁ B 0 l ^ j) (pullB B 0 (prime 0 x)) ∈ N)
    {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ X) [IsClosedImmersion i] :
    ∃ H, Cells (fiber i B.f) H (r+1) ∧ ∀ y ∈ H, prime 0 y ∈ reachable B.f N i := by
  let K := D.functionField
  have := source_noetherian p B
  have : Infinite D.functionField :=
    Infinite.of_injective _ (Spec.preimage (H4.Generic.eta D ≫ₘ i ≫ₘ p)).hom.injective
  let x := i (genericPoint D)
  obtain ⟨j,sq,norm⟩ := c.at_field (K:=K) (H4.Generic.eta D ≫ₘ i)
  let e : projectiveSpace K r ≅ fiber i B.f := sq.flip.isoPullback
  have : AlgebraicGeometry.IsNoetherian (fiber i B.f) :=
    noeth (pullback.fst (H4.Generic.eta D ≫ₘ i) B.f)
  let M := (reachable B.f N i).comap (closedPush e.hom 0)
  let z := Plane.eta K r
  let u := incl i B.f
  let v := pullback.snd i B.f
  have comp : e.hom ≫ₘ u ≫ₘ v = j := by
    have eq : u ≫ₘ v = pullback.snd (H4.Generic.eta D ≫ₘ i) B.f := by
      simp [u,v,H4.Generic.slice,pullback.map]
    rw [eq]
    exact sq.flip.isoPullback_hom_snd
  have q : Fiber.Normalized K r (atField B l i e) := by
    rw [← comp] at norm
    exact norm
  have t : v (u (e.hom z)) = Flag.liftPoint B.f x := by
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,comp]
    apply generic_fiber B
    apply Fiber.over_of_square sq
    intro w
    have hw : w = IsLocalRing.closedPoint D.functionField :=
      Subsingleton.elim (α := PrimeSpectrum D.functionField) _ _
    rw [hw,Scheme.Hom.comp_apply]
    exact congrArg i Scheme.fromSpecStalk_closedPoint
  have lift (n : ℕ) (hn : n ≤ r) :
      (Work.T04.first (atField B l i e) 0 (Plane.qp K r) ^ n) (prime 0 z) ∈ M := by
    let a := (cutOver B l i ^ n) (prime 0 (u (e.hom z)))
    obtain ⟨w,hw⟩ := cl_surj 0 a
    refine ⟨w,?_,?_⟩
    · change closedPush v 0 (cl 0 w) ∈ N
      have top : closedPush v 0 (prime 0 (u (e.hom z))) = pullB B 0 (prime 0 x) := by
        change closedPush v 0 _ = flatPull B.f 0 (prime 0 x)
        rw [flatPull_prime,← t]
        exact closedPush_single _ _ _ _
      rw [hw,show closedPush v 0 a = _ from close_power B l i n _,top]
      exact gen n hn x
    change resCH i B.f 0 (cl 0 w) = _
    rw [hw]
    exact restrict_power B l i e n
  refine ⟨Set.univ,Plane.face_cells K r e.hom _ (by simp),?_⟩
  intro y _
  obtain ⟨a,rfl⟩ := e.hom.surjective y
  have mem := field_span K r q M lift (prime 0 a)
  change closedPush e.hom 0 (prime 0 a) ∈ reachable B.f N i at mem
  rw [show closedPush e.hom 0 (prime 0 a) = prime 0 (e.hom a) from closedPush_single e.hom 0 _ _] at mem
  exact mem

#print axioms every_fiber

include c in
theorem generated_zero (N : AddSubgroup (CH B.Y 0))
    (gen : ∀ j : ℕ, j ≤ r → ∀ x : X, (c₁ B 0 l ^ j) (pullB B 0 (prime 0 x)) ∈ N)
    (z : CH B.Y 0) : z ∈ N := by
  obtain ⟨w,rfl⟩ := cl_surj 0 z
  exact Low.of_primes N w fun t _ =>
    from_fibers B.f N (r+1) (fun {_} _ i _ => every_fiber B l c N gen i) t

theorem reduce_power (m : ℤ) (j : ℕ) (x : X) :
    reduce m ((c₁ B 0 l ^ j) (pullB B 0 (prime 0 x))) =
      (c₁ B m l ^ j) (pullB B m (prime m x)) := by
  have := source_noetherian p B
  change reduce m ((c₁ B 0 l ^ j) (flatPull B.f 0 (prime 0 x))) =
      (c₁ B m l ^ j) (flatPull B.f m (prime m x))
  rw [flatPull_prime,flatPull_prime,← A3.hyper_eq B l 0,← A3.hyper_eq B l m,A3.power_reduce B l m]

include c in
/-- 任意の係数で底の素サイクルを引き戻し、0 から r 回まで超平面で切れば全体を生成する。 -/
theorem generated (m : ℤ) (N : AddSubgroup (CH B.Y m))
    (gen : ∀ j : ℕ, j ≤ r → ∀ x : X, (c₁ B m l ^ j) (pullB B m (prime m x)) ∈ N)
    (z : CH B.Y m) : z ∈ N := by
  obtain ⟨y,rfl⟩ := reduce_surjective m z
  exact generated_zero B l c (N.comap (reduce m)) (fun j hj x => by
    change reduce m ((c₁ B 0 l ^ j) (pullB B 0 (prime 0 x))) ∈ N
    rw [reduce_power]
    exact gen j hj x) y

include c in
theorem span (m : ℤ) : Function.Surjective (powers r (pullB B m) (c₁ B m l)) := by
  intro z
  exact generated B l c m (powers r (pullB B m) (c₁ B m l)).range
    (fun j hj x => power_range r _ _ j hj (prime m x)) z

variable [QuasiCompact p]
include c

/-- 射影束公式。F i は O(1) の (r-i) 乗に対応する。 -/
theorem basis (m : ℤ) : Function.Bijective (powers r (pullB B m) (c₁ B m l)) := by
  have := source_noetherian p B
  exact projective_basis r (pullB B m) (c₁ B m l) (sendAt m B)
    (c.projection B.qp m) (span B l c m)

/-- r+1 個の順像の一致で Chow 類を判別できる。 -/
theorem ext (m : ℤ) {x y : CH B.Y m}
    (eq : letI := source_noetherian p B
      ∀ i : ℕ, i ≤ r → sendAt m B ((c₁ B m l ^ i) x) = sendAt m B ((c₁ B m l ^ i) y)) : x = y := by
  have := source_noetherian p B
  exact test_ext r (pullB B m) (c₁ B m l) (sendAt m B)
    (c.projection B.qp m) (span B l c m) eq

#print axioms generated
#print axioms basis
#print axioms ext

end Projective
end H4.Stacks433.EulerGeometry
end
