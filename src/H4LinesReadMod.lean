import H4LinesPolynomial
import H4EulerGroundEven

/-! # 六直線上の整数多項式の係数を既存の法 8 の試験に照合する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Stacks433.Two H4.FlagTests
open H4.Stacks433.Two.Ground.Split
variable {n d : ℕ}

theorem pick_mod (A : Tuple n) (i : ℕ) (x : CH (more A).Y 0) :
    pick A 8 i (reduce 8 x) = reduce 8 (pick A 0 i x) := by
  have := source_noetherian _ (ambient A)
  rw [pick,pick,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,hOp,hOp,
    ← reduce_line_power (ambient A) (hyper A) 8]
  exact properPush_reduce _ _ _ _

theorem coordinates_mod (n : ℕ) (a : List ℕ) (x : CH (spaces n).Y 0) :
    coordinates 8 n a (reduce 8 x) = reduce 8 (coordinates 0 n a x) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [coordinates,coordinates,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
    exact (congrArg (coordinates 8 n a.tail) (pick_mod (spaces n) (a.headD 0) x)).trans
      (ih a.tail _)

theorem coordinate_coeff (n : ℕ) (a : List ℕ) (ha : a.sum ≤ d)
    (x : CH (spaces n).Y 0) :
    MvPolynomial.coeff (Vieta.exponents n a) (coordinatePoly n d x) =
      genericCoeff pt (coordinates 0 n a x) := by
  induction n generalizing a d with
  | zero =>
    rw [coordinatePoly,Vieta.exponents,MvPolynomial.coeff_zero_C]
    rfl
  | succ n ih =>
    have b : a.headD 0 + a.tail.sum = a.sum := by cases a <;> simp
    rw [coordinatePoly,Vieta.first_coeff _ _ _ (by omega),coordinates,AddMonoidHom.comp_apply]
    exact ih a.tail (by omega) _

theorem coeff_mod (a : List ℕ) (ha : a.sum ≤ d) (x : CH Gr.scheme 0) :
    coeff 6 a (reduce 8 (extendGr d x)) =
      ((MvPolynomial.coeff (Vieta.exponents 6 a) (readPoly d x) : ℤ) : ZMod 8) := by
  rw [coeff,AddMonoidHom.comp_apply,coordinates_mod,modEight_reduce,readPoly,
    coordinate_coeff 6 a ha]

/-- 商束の Chern 類の積を survey と同じ指数列で読み取る。 -/
theorem coeff_word (l : List ℕ) (hd : l.sum+l.length < 10)
    (a : List ℕ) (ha : a.sum ≤ l.sum+l.length) :
    coeff 6 a (reduce 8 (extendGr (l.sum+l.length) (listWord Universal.U l))) =
      ((MvPolynomial.coeff (Vieta.exponents 6 a) (Vieta.wordPoly l) : ℤ) : ZMod 8) := by
  rw [coeff_mod a ha,read_word l hd]

#check coeff_word
#print axioms coeff_mod
#print axioms coeff_word
end H4.Stacks433.EulerGeometry.Lines.Rays
end
