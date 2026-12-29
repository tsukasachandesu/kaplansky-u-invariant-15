import H4TowerPlaneShift

/-! # 普遍入射の自由な 49 座標を任意の環で指定する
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
namespace Shift
open scoped Classical
def keep (i : Ix) : Param → Prop
  | .inl (j,_) => j ≠ i
  | .inr (j,l) => ¬ (l = i ∧ j ≠ i)

instance decideKeep (i : Ix) : DecidablePred (keep i) := by
  rintro (⟨j,k⟩|⟨j,l⟩) <;> unfold keep <;> infer_instance

abbrev Free (i : Ix) := {u // keep i u}

theorem total_card : Fintype.card Param = 56 := by simp [Param,Ix]

theorem free_card (i : Ix) : Fintype.card (Free i) = 49 := by
  fin_cases i <;> decide

variable {R : Type} [CommRing R] (i : Ix)
def forget (a : Param → R) (l : Free i) := a l.val

def pack (p : (Ix → Fin 1 → R) × (Ix → Ix → R)) : Param → R
  | .inl (j,k) => p.1 j k
  | .inr (j,l) => p.2 j l

/-- Free coordinates in a chart of the universal incidence. The parameter
map uses all 56 entries, including the diagonal, which are harmless. -/
theorem solve (w : R) (x v : Ix → R) (eq : (∑ j, x j * v j) + w^2 = 0) (hi : x i = 1)
    (c : Free i → R) :
    ∃! a : Param → R,
      forget i a = c ∧ short a w x = 0 ∧ ∀ j, long a w x v j = 0 := by
  let u : Param → R := fun l => if h : keep i l then c ⟨l,h⟩ else 0
  have e (t : Free i) : u t.val = c t := dif_pos t.property
  have q : (∑ j, x j * v j) + ∑ _ : Fin 1, (1:R) * w ^ 2 = 0 := by simpa using eq
  obtain ⟨p,⟨hm,hb,hz,hy⟩,uniq⟩ := H4.Tower.Plane.chart_point (fun _ => 1) x i hi
    (m u) (b u) (fun _ => w) v q
  refine ⟨pack p,⟨?_,(zero_iff _ w x v).mpr ⟨hz,hy⟩⟩,?_⟩
  · funext t
    rw [← e t]
    rcases t with ⟨⟨j,k⟩|⟨j,l⟩,ht⟩
    · exact congrFun (hm j ht) k
    · exact hb j l ht
  rintro a ⟨h,hx⟩
  obtain ⟨z,y⟩ := (zero_iff a w x v).mp hx
  have f (t : Free i) : a t.val = u t.val := (congrFun h t).trans (e t).symm
  have w' := uniq (m a,b a)
    ⟨fun j h => funext (fun k => f ⟨.inl (j,k),h⟩),fun j l h => f ⟨.inr (j,l),h⟩,z,y⟩
  rw [← w']
  funext t
  rcases t with ⟨j,k⟩|⟨j,l⟩ <;> rfl
end Shift

#print axioms Shift.free_card
#print axioms Shift.solve
end H4.Stacks433.Plane
end
