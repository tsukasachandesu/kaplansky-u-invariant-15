import H4Eq9Tests
import H4Eq9DirMatrix

/-! # 式 (9)　等方な六列から十二列へ。双対行の補正も切断として構成する。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix H4.Generic.Cycles
open H4.LM H4.LM.Bertini H4.Stacks433.A3 H4.Stacks433.EulerGeometry
open H4.Stacks433.Eq9Dir
namespace H4.Stacks433.Eq9.Rows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X : Scheme.{0}} {I : Type} [DecidableEq I] (F : Rows X I)

def cols (x : X) : Matrix (Fin 15) I (LocalRing x) := Matrix.of fun j i => F.a i j x
def rows (x : X) : Matrix I (Fin 15) (LocalRing x) := Matrix.of fun i j => F.b i j x

theorem left (x : X) : F.rows x * F.cols x = 1 := by
  ext i j; rw [Matrix.one_apply]; exact F.pair i j x

variable (d : ∀ x : X, Fin 15 → (LocalRing x)ˣ)
    (hd : ∀ (x : X) j, GermAt x (fun z => (d z j).val) ∧ GermAt x (fun z => ((d z j)⁻¹).val))

theorem times {L : Line X} {a b : Values X} (h : L.IsSection a) (g : ∀ x, GermAt x b) :
    L.IsSection (a*b) := by
  intro x
  refine Eq.mp (congrArg (GermAt x) ?_) ((h x).mul (g x))
  funext z; simp only [Pi.mul_apply]; ring

def partner (i : I) : Vec X := fun j x => extW (d x) (F.rows x) j i
def innerRow (i : I) : Vec X := fun j x => extd (d x) (F.cols x) i j

include hd in
theorem partner_regular (i : I) (j : Fin 15) :
    (dual (F.L i)).IsSection (F.partner d i j) := by
  have e : F.partner d i j = F.b i j * (fun z => ((d z j)⁻¹).val) := by
    funext x
    simp only [partner,extW,Matrix.diagonal_mul,transpose_apply,rows,of_apply,Pi.mul_apply,mul_comm]
  rw [e]
  exact times (F.row i j) (fun x => (hd x j).2)

include hd in
theorem inner_regular (i : I) (j : Fin 15) :
    (F.L i).IsSection (F.innerRow d i j) := by
  have e : F.innerRow d i j = F.a i j * (fun z => (d z j).val) := by
    funext x
    simp only [innerRow,extd,Matrix.mul_diagonal,transpose_apply,cols,of_apply,Pi.mul_apply]
  rw [e]
  exact times (F.col i j) (fun x => (hd x j).1)

variable [Fintype I]

def corrected (i : I) : Vec X := fun j x =>
  extB (F.rows x) (extW (d x) (F.rows x)) (extd (d x) (F.cols x)) i j

include hd in
theorem corrected_regular (i : I) (j : Fin 15) :
    (dual (F.L i)).IsSection (F.corrected d i j) := by
  have e : F.corrected d i j = project (F.innerRow d) (F.partner d) (F.b i) j := by
    funext x
    simp only [corrected,extB,Matrix.sub_apply,Matrix.mul_apply,project,innerRow,partner,Polar.form,
      rows,of_apply,mul_comm]
  rw [e]
  exact project_regular (F.inner_regular d hd) (F.partner_regular d hd) (F.row i) j

def twelve (hd : ∀ (x : X) j, GermAt x (fun z => (d z j).val) ∧ GermAt x (fun z => ((d z j)⁻¹).val))
    (iso : ∀ x, extd (d x) (F.cols x) * F.cols x = 0) : Rows X (I ⊕ I) where
  L := Sum.elim F.L (fun i => dual (F.L i))
  a := Sum.elim F.a (F.partner d)
  b := Sum.elim (F.corrected d) (F.innerRow d)
  col := by
    rintro (i | i)
    · exact F.col i
    · exact F.partner_regular d hd i
  row := by
    rintro (i | i)
    · exact F.corrected_regular d hd i
    · change ∀ j, (dual (dual (F.L i))).IsSection _
      rw [show dual (dual (F.L i)) = F.L i by simp [dual]]
      exact F.inner_regular d hd i
  pair := by
    rintro (i | i) (j | j) x <;> simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false]
    · have e := congrArg (fun m => m i j) (extB_A (D := d x) (iso x) (F.left x))
      rw [Matrix.one_apply] at e; exact e
    · exact congrArg (fun m => m i j) (extB_W (D := d x) (F.left x))
    · exact congrArg (fun m => m i j) (iso x)
    · have e := congrArg (fun m => m i j) (extd_W (D := d x) (F.left x))
      rw [Matrix.one_apply] at e; exact e

#print axioms left
#print axioms times
#print axioms partner_regular
#print axioms inner_regular
#print axioms corrected_regular
#print axioms twelve

end H4.Stacks433.Eq9.Rows
end
