import H4EulerOrderedCoordinate
import H4EulerOrderedStep

/-!
# 六直線の補正係数の出所

各指数列の三つの係数を、指定された次数の点上の一つの補正類から得る。
この段階では、その特性数についての整除性を仮定しない。
-/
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

abbrev moduleAt (n : ℕ) := corrected (H4.Stacks433.B.canonical (spaces n).p)

def PointValue (d : ℤ) (a b c : ℤ) : Prop :=
  ∃ z ∈ (moduleAt 0).M d, coeff 0 [] z.1 = ↑a ∧
    coeff 0 [] z.2.1 = ↑b ∧ coeff 0 [] z.2.2 = ↑c

theorem point_zero (d : ℤ) : PointValue d 0 0 0 := by
  exact ⟨0,((moduleAt 0).M d).zero_mem,by simp⟩

theorem PointValue.add {a b c f g h : ℤ} (v : PointValue d a b c) (w : PointValue d f g h) :
    PointValue d (a+f) (b+g) (c+h) := by
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := v
  obtain ⟨y,hy,g₁,g₂,g₃⟩ := w
  exact ⟨x+y,((moduleAt 0).M d).add_mem hx hy,by simp [h₁,h₂,h₃,g₁,g₂,g₃]⟩

theorem PointValue.neg {a b c : ℤ} (v : PointValue d a b c) : PointValue d (-a) (-b) (-c) := by
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := v
  exact ⟨-x,((moduleAt 0).M d).neg_mem hx,by simp [h₁,h₂,h₃]⟩

def Valid (n : ℕ) (l : List ℕ) : Prop := l.length ≤ n ∧ ∀ i ∈ l, i ≤ 14

def Records (d : ℤ) (x : Carrier (spaces n).Y) (p u w : Coeff) : Prop :=
  ∀ l, Valid n l → PointValue (d - l.sum) (p l) (u l) (w l) ∧
    coeff n l x.1 = ↑(p l) ∧
    coeff n l x.2.1 = ↑(first p u l) ∧
    coeff n l x.2.2 = ↑(second p u w l)

theorem records_zero (n : ℕ) (d : ℤ) : Records (n:=n) d 0 0 0 0 := by
  intro l _
  exact ⟨point_zero _,by simp [first_zero,second_zero]⟩

variable {x y : Carrier (spaces n).Y}

theorem Records.add {a b c : Coeff} (h : Records d x p u w) (g : Records d y a b c) :
    Records d (x+y) (p+a) (u+b) (w+c) := by
  intro l hl
  obtain ⟨v,h₁,h₂,h₃⟩ := h l hl
  obtain ⟨v',g₁,g₂,g₃⟩ := g l hl
  exact ⟨v.add v',by simp [first_add,second_add,h₁,h₂,h₃,g₁,g₂,g₃]⟩

theorem Records.neg (h : Records d x p u w) : Records d (-x) (-p) (-u) (-w) := by
  intro l hl
  obtain ⟨v,h₁,h₂,h₃⟩ := h l hl
  have e := first_add p u (-p) (-u) l
  have f := second_add p u w (-p) (-u) (-w) l
  rw [add_neg_cancel,add_neg_cancel,first_zero] at e
  rw [add_neg_cancel,add_neg_cancel,add_neg_cancel,second_zero] at f
  exact ⟨v.neg,by simp [h₁,h₂,h₃,eq_neg_of_add_eq_zero_right e.symm,
    eq_neg_of_add_eq_zero_right f.symm]⟩

def recorded (n : ℕ) (d : ℤ) : AddSubgroup (Carrier (spaces n).Y) where
  carrier := {z | ∃ p u w, Records d z p u w}
  zero_mem' := ⟨_,_,_,records_zero n d⟩
  add_mem' := by
    rintro _ _ ⟨p,u,w,h⟩ ⟨a,b,c,g⟩
    exact ⟨_,_,_,h.add g⟩
  neg_mem' := by
    rintro _ ⟨p,u,w,h⟩
    exact ⟨_,_,_,h.neg⟩

#print axioms recorded

end H4.Stacks433.EulerGeometry.Lines
end
