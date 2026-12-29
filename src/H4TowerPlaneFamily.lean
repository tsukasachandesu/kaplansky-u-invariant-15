import H4TowerPlaneChart
import H4EulerFrame

/-! # 動く平面の普遍入射を 56 座標へ引き戻す
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini
local infixr:80 " ≫ₐₓ " => CategoryStruct.comp
namespace Axes
open Shift
variable {L : Line X} (A : Axes L) {T : Scheme.{0}}
abbrev family (X : Scheme.{0}) := AffineSpace Param X
abbrev π (X : Scheme.{0}) := (family X ↘ X)

/-- The `affCoord` interface of OpenAI's `Geo/Point/AffSpace`, without
the bundled finite-type hypothesis on test schemes.
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Geo/Point/AffSpace.lean -/
def coord {ι : Type} (r : T ⟶ AffineSpace ι X) (i : ι) := r.appTop (AffineSpace.coord X i)

theorem coord_vector {ι : Type} (r : T ⟶ X) (a : ι → Γ(T,⊤)) :
    coord (AffineSpace.homOfVector r a) = a :=
  funext (AffineSpace.homOfVector_appTop_coord r a)

theorem vector_coord {ι : Type} (r : T ⟶ AffineSpace ι X) :
    AffineSpace.homOfVector (r ≫ₐₓ (AffineSpace ι X ↘ X)) (coord r) = r :=
  AffineSpace.hom_ext (AffineSpace.homOfVector_over ..) (fun j => AffineSpace.homOfVector_appTop_coord ..)

def universal : Axes (L.pull (π X)) :=
  (A.pull (π X)).turn (AffineSpace.coord X)

def eqs : Family X 7 := Plane.row A.w A.v

theorem hits_iff (a : Param → Γ(X,⊤)) :
    A.Hits a ↔ ∀ j t, (A.turn a).eqs j t = 0 := by
  constructor
  · intro h j t
    cases j using Fin.cases with
    | zero => exact (h t).1
    | succ j => simpa only [eqs,Plane.row,Fin.cons_succ,turn] using (h t).2 j
  intro h t
  exact ⟨h 0 t, fun j => by simpa only [eqs,Plane.row,Fin.cons_succ,turn] using h j.succ t⟩

/-- The defining equations of the family commute with pullback along
any morphism, including a generic parameter. -/
theorem read_turn (a : Param → Γ(X,⊤)) (r : T ⟶ X) (j : Fin 8) (t : T) :
    EulerGeometry.read r ((A.turn a).eqs j) t =
      ((A.pull r).turn (fun i => r.appTop (a i))).eqs j t := by
  let f := (r.stalkMap t).hom
  have e : f ∘ atPoint a (r t) = atPoint (fun i => r.appTop (a i)) t :=
    funext (fun l => read_global r (a l) t)
  cases j using Fin.cases with
  | zero =>
    have h := map_short (atPoint a (r t)) (A.w (r t)) (fun l => A.x l (r t)) f
    rw [e] at h
    exact h
  | succ j =>
    simp only [eqs,Plane.row,Fin.cons_succ,turn]
    have h := map_long (atPoint a (r t)) (A.w (r t)) (fun l => A.x l (r t))
      (fun l => A.v l (r t)) f j
    rw [e] at h
    exact h

theorem read_pull (r : T ⟶ Y) (s : Y ⟶ X) :
    ((A.pull s).pull r).w = (A.pull (r ≫ₐₓ s)).w ∧
    ((A.pull s).pull r).x = (A.pull (r ≫ₐₓ s)).x ∧
    ((A.pull s).pull r).v = (A.pull (r ≫ₐₓ s)).v :=
  ⟨funext fun t => (EulerGeometry.read_comp r s A.w t).symm,
    funext fun j => funext fun t => (EulerGeometry.read_comp r s (A.x j) t).symm,
    funext fun j => funext fun t => (EulerGeometry.read_comp r s (A.v j) t).symm⟩

theorem equations_over (r : T ⟶ family X) (j : Fin 8) (t : T) :
    EulerGeometry.read r (A.universal.eqs j) t =
    ((A.pull (r ≫ₐₓ π X)).turn (coord r)).eqs j t := by
  rw [universal,read_turn]
  obtain ⟨w,x,v⟩ := A.read_pull r (π X)
  cases j using Fin.cases <;>
    simp only [eqs,Plane.row,Fin.cons_zero,Fin.cons_succ,turn,sw,sv,w,x,v,coord] <;> rfl

theorem factors {g : Y ⟶ family X} (cut : Spread.IsZeroScheme g A.universal.eqs)
    (r : T ⟶ family X) :
    (∃ h : T ⟶ Y, h ≫ₐₓ g = r) ↔ (A.pull (r ≫ₐₓ π X)).Hits (coord r) := by
  rw [cut r,hits_iff]
  exact forall_congr' fun j => forall_congr' fun t => by rw [← equations_over]; rfl

end Axes

#print axioms Axes.read_turn
#print axioms Axes.equations_over
#print axioms Axes.factors
end H4.Stacks433.Plane
end
