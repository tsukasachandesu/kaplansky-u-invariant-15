import H4Eq9Transport
import H4EulerChern

/-! # 式 (9)　任意の Chow 類に対する三次作用の差を保つ基底変換 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.Work.T06 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

section
variable {G D : Type} [AddCommGroup G] [AddCommGroup D]

def target (q : ℕ → AddMonoid.End G) := 8 * q 6 ^ 3 - 21 * q 6 * q 7 + 15 * q 8

def actual (t : ℕ → AddMonoid.End G) := Todd.t (fun i => t (33+i))

theorem compare (f : G →+ D) {q t : ℕ → AddMonoid.End G} {Q T : ℕ → AddMonoid.End D}
    (hq : ∀ i x, f (q i x) = Q i (f x)) (ht : ∀ i x, f (t i x) = T i (f x)) (z : G) :
    f ((actual t - target q) z) = (actual T - target Q) (f z) := by
  have mul {Z : Type} [AddCommGroup Z] (a b : AddMonoid.End Z) (x : Z) : (a*b) x = a (b x) := rfl
  have sub {Z : Type} [AddCommGroup Z] (a b : AddMonoid.End Z) (x : Z) : (a-b) x = a x - b x := rfl
  have add {Z : Type} [AddCommGroup Z] (a b : AddMonoid.End Z) (x : Z) : (a+b) x = a x + b x := rfl
  have neg {Z : Type} [AddCommGroup Z] (a : AddMonoid.End Z) (x : Z) : (-a) x = -a x := rfl
  simp only [sub,add,neg,actual,target,Todd.t,Todd.s3,pow_succ,pow_zero,← Nat.cast_ofNat (R := AddMonoid.End G),
    ← Nat.cast_ofNat (R := AddMonoid.End D),mul,
    AddMonoid.End.one_apply,AddMonoid.End.natCast_apply,map_neg,map_sub,map_add,map_nsmul,hq,ht]
end

variable {k : Type} [Field k] [CharZero k] {V : Scheme.{0}} {p : V ⟶ Spec (.of k)}
    {A D : Source p} {L : Line A.Y} {H : Line D.Y} {S : Place p}

structure Witness {A D : Source p} (L : Line A.Y) (H : Line D.Y) (S : Place p) where
  six : Lift A S
  tangent : Lift D S
  z : CH S.X 0
  ne : (actual (tangent.op H) - target (six.op L)) z ≠ 0

variable (w : Witness L H S) (B : Source S.t) [Smooth B.f] [GeometricallyIntegral B.f]
    (U : B.Y.Opens) (inj : Function.Injective (readOpen B U))

include w inj in
theorem Witness.inhabited : Nonempty U := by
  exact nonempty_open B U w.ne inj

include w inj in
theorem Witness.advance [Nonempty U] : Nonempty (Witness L H (nextPlace B U)) := by
  obtain ⟨b,hb⟩ := w.six.advance B U
  obtain ⟨c,hc⟩ := w.tangent.advance B U
  refine ⟨⟨b,c,readOpen B U w.z,?_⟩⟩
  intro e
  apply w.ne
  apply inj
  exact (compare _ (hb L) (hc H) w.z).trans (e.trans (map_zero _).symm)

/-- Starting point of the descent, before choosing a single column. -/
theorem descend [IsIntegral V] [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian V]
    (qp : QuasiProjective p) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth D.f] [GeometricallyIntegral D.f] (no : ∀ T : Place p, Witness L H T → False) :
    actual (momAt 0 D H) = target (momAt 0 A L) := by
  let S : Place p := ⟨V,p,𝟙 _,Category.id_comp _,qp⟩
  let a : Lift A S := ⟨A,𝟙 _,IsPullback.of_id_fst⟩
  let d : Lift D S := ⟨D,𝟙 _,IsPullback.of_id_fst⟩
  apply AddMonoidHom.ext
  intro x
  by_contra h
  apply no S ⟨a,d,x,?_⟩
  change (actual (momAt 0 D (H.pull (𝟙 _))) - target (momAt 0 A (L.pull (𝟙 _)))) x ≠ 0
  rw [pull_identity,pull_identity,AddMonoidHom.sub_apply]
  exact sub_ne_zero.mpr h

#print axioms compare
#print axioms Witness.inhabited
#print axioms Witness.advance
#print axioms descend
end H4.Stacks433.Eq9
end
