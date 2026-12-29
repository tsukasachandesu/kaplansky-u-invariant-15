import H4EulerOrderedRecords
import H4TwoMoments

/-! # 射影空間の積上の任意の補正類の係数を点上の補正類で与える -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
open H4.Work.T09.GrNumbers.Ordered
open scoped Classical
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000
variable {n : ℕ} {d : ℤ} {p u w : Coeff}

theorem at_zero {x : Carrier (spaces 0).Y} (hx : x ∈ (moduleAt 0).M d) : x ∈ recorded 0 d := by
  let val (z : CH (spaces 0).Y 8) : ℤ := (coeff 0 [] z).val
  have eq (z : CH (spaces 0).Y 8) : coeff 0 [] z = (↑(val z) : ZMod 8) := by simp [val]
  refine ⟨fun _ => val x.1,fun _ => val x.2.1,fun _ => val x.2.2,?_⟩
  rintro (_|⟨i,l⟩) h
  · exact ⟨⟨x,by simpa using hx,eq _,eq _,eq _⟩,eq _,eq _,eq _⟩
  · have := h.1
    simp at this

theorem Valid.head_le {l : List ℕ} (h : Valid (n+1) l) : l.headD 0 ≤ 14 := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons i l => exact h.2 i (.head _)

theorem Valid.tail {l : List ℕ} (h : Valid (n+1) l) : Valid n l.tail := by
  exact ⟨by rw [List.length_tail]; have := h.1; omega,
    fun i e => h.2 _ (List.mem_of_mem_tail e)⟩

theorem point_step {l : List ℕ} (i : ℕ)
    (h : PointValue (d-i-l.tail.sum) (p l.tail) (u l.tail) (w l.tail)) :
    PointValue (d-l.sum) (place i p l) (place i u l) (place i w l) := by
  by_cases e : l.headD 0 = i
  · have E : l.sum = i + l.tail.sum := by subst i; cases l <;> simp
    simp only [place,if_pos e,E,Nat.cast_add,← sub_sub]
    exact h
  simp only [place,if_neg e]
  exact point_zero _

theorem Records.step {x : Carrier (spaces n).Y} {i : ℕ} (h : Records (d-i) x p u w) :
    Records (n:=n+1) d
      ((Work.T06.H (hOp (spaces n) 8) ^ i)
        (Work.T06.lift (Work.T06.pullB (ambient (spaces n)) 8) x))
      (place i p) (place i u) (place i w) := by
  intro l hl
  obtain ⟨v,e,f,g⟩ := h _ hl.tail
  refine ⟨point_step i v,?_⟩
  rw [Two.Cuts.cut_power]
  simp only [Work.T06.lift,AddMonoidHom.mk'_apply,
    map_add,map_nsmul,coeff_power l hl.head_le,e,f,g,place_first,place_second,place,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,apply_ite (Int.cast (R:=ZMod 8)),
    Int.cast_zero,nsmul_eq_mul,and_self]

#print axioms Records.step

/-- 各指数列の係数は同じ重みの点の補正類から同時に得られる。 -/
theorem expansion {x : Carrier (spaces n).Y} (hx : x ∈ (moduleAt n).M d) :
    ∃ p u w : Coeff, Records d x p u w := by
  induction n generalizing d with
  | zero => exact at_zero hx
  | succ n ih =>
    refine Recovery.projective_generated (ambient (spaces n)) (hyper (spaces n))
      (atlas (spaces n)) (recorded (n+1) d) ?_ hx
    intro i _ y hy
    obtain ⟨p,u,w,h⟩ := ih (d:=d-i) (x:=y) hy
    exact ⟨_,_,_,Records.step (d:=d) (i:=i) h⟩

theorem six_expansion {x : Carrier six.Y} (hx : x ∈ (moduleAt 6).M 2) :
    ∃ p u w : Coeff, Records (n:=6) 2 x p u w :=
  expansion hx

#print axioms expansion
#print axioms six_expansion

end H4.Stacks433.EulerGeometry.Lines
end
