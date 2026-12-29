import H4Eq9Sections

/-! # 式 (9)　既存の列を除いた普遍列と双対行 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.LM H4.LM.Bertini H4.Stacks433.Homogeneous
open H4.Stacks433.EulerGeometry H4.Stacks433.A3
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {X Y : Scheme.{0}} {I : Type} [Fintype I]

abbrev Vec (X : Scheme.{0}) := Family X 14

def project (a b : I → Vec X) (v : Vec X) : Vec X :=
  fun j x => v j x - ∑ i, a i j x * Polar.form (b i) v x

theorem form_project (a b : I → Vec X) (v w : Vec X) (x : X) :
    Polar.form w (project a b v) x = Polar.form w v x -
      ∑ i, Polar.form w (a i) x * Polar.form (b i) v x := by
  simp only [project,Polar.form,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem project_regular {L : I → Line X} {H : Line X} {a b : I → Vec X} {v : Vec X}
    (ha : ∀ i j, (L i).IsSection (a i j)) (hb : ∀ i j, (dual (L i)).IsSection (b i j))
    (hv : ∀ j, H.IsSection (v j)) (j : Fin 15) : H.IsSection (project a b v j) := by
  exact section_sub (hv j) (Polar.sum_sections (a := fun i => a i j * Polar.form (b i) v)
    fun i => section_cancel (ha i j) (Polar.regular (hb i) hv))

theorem project_boundary (a b : I → Vec X) {v : Vec X} (hv : Spans v) (x : X)
    (h : ¬ ∃ j, IsUnit (project a b v j x)) : ∃ i, IsUnit (Polar.form (b i) v x) := by
  obtain ⟨j,hj⟩ := hv x
  let z := ∑ i, a i j x * Polar.form (b i) v x
  have e : IsUnit (project a b v j x + z) := by unfold project; rwa [sub_add_cancel]
  have u : IsUnit z := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add e).resolve_left (fun v => h ⟨j,v⟩)
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum u
  exact ⟨i,isUnit_of_mul_isUnit_right hi⟩

structure Rows (X : Scheme.{0}) (I : Type) [DecidableEq I] where
  L : I → Line X
  a : I → Vec X
  b : I → Vec X
  col : ∀ i j, (L i).IsSection (a i j)
  row : ∀ i j, (dual (L i)).IsSection (b i j)
  pair : ∀ i j x, Polar.form (b i) (a j) x = if i = j then 1 else 0

namespace Rows
variable [DecidableEq I]
variable (F : Rows X I)

def pull (g : Y ⟶ X) : Rows Y I where
  L i := (F.L i).pull g
  a i := Homogeneous.read g (F.a i)
  b i := Homogeneous.read g (F.b i)
  col i j := section_read (F.col i j) g
  row i j := section_read (F.row i j) g
  pair := by
    intro i j x
    rw [← Polar.form_base]
    change (g.stalkMap x).hom (Polar.form (F.b i) (F.a j) (g x)) = _
    rw [F.pair]; split <;> simp

theorem perp (v : Vec X) (i : I) (x : X) :
    Polar.form (F.b i) (project F.a F.b v) x = 0 := by
  rw [form_project]
  simp [F.pair]

theorem scalar (x : X) (u v : Vec X) : Polar.form u v x = Polar.form v u x := by
  simp only [Polar.form,mul_comm]

def flip : Rows X I where
  L i := dual (F.L i)
  a := F.b
  b := F.a
  col := F.row
  row := by
    intro i j
    have h : dual (dual (F.L i)) = F.L i := by simp [dual]
    rw [h]; exact F.col i j
  pair := by
    intro i j x
    rw [scalar,F.pair]; simp only [eq_comm]

#print axioms form_project
#print axioms project_regular
#print axioms project_boundary
#print axioms pull
#print axioms perp
#print axioms flip

end Rows
end H4.Stacks433.Eq9
end
