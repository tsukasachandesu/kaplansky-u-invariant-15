import H4LinesExtract
import H4LinesQuotient

/-! # Gr から来た整数 Chow 類の係数を六変数の整数多項式で読む -/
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

/-- 各段で超平面の余分な冪を掛けて押し出し、最後に点の整数係数を取る。 -/
def coordinatePoly : (n : ℕ) → ℕ → CH (spaces n).Y 0 → MvPolynomial (Fin n) ℤ
  | 0, _, x => MvPolynomial.C (genericCoeff pt x)
  | n+1, d, x => ∑ r ∈ Finset.range (d+1),
      MvPolynomial.rename Fin.succ (coordinatePoly n (d-r) (pick (spaces n) 0 r x)) *
        MvPolynomial.X 0 ^ r

theorem eval_form (n : ℕ) (v : Fin n → ℚ) (d : ℕ) (x : CH (spaces n).Y 0) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℚ) v (coordinatePoly n d x) = measure n v d x := by
  induction n generalizing d with
  | zero =>
    rw [coordinatePoly,MvPolynomial.eval₂Hom_C,measure]
    rfl
  | succ n ih =>
    rw [coordinatePoly,map_sum,measure_succ]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul,map_pow,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_rename,ih,mul_comm]
    rfl

def readPoly (d : ℕ) (x : CH Gr.scheme 0) : Vieta.Poly :=
  coordinatePoly 6 d (extendGr d x)

theorem read_eval (v : Fin 6 → ℚ) (d : ℕ) (x : CH Gr.scheme 0) :
    Vieta.plug v (readPoly d x) = sample v d x :=
  eval_form 6 v d (extendGr d x)

def signedPoly (k : ℕ) : Vieta.Poly :=
  (-1 : Vieta.Poly)^k * ∑ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard k,
    ∏ i ∈ s, MvPolynomial.X i

theorem plug_signed (v : Fin 6 → ℚ) (k : ℕ) :
    Vieta.plug v (signedPoly k) = Vieta.signed v k := by
  simp only [signedPoly,Vieta.signed,Vieta.elementary_eq_sum,Vieta.plug,
    map_mul,map_pow,map_neg,map_one,map_sum,map_prod,MvPolynomial.eval₂Hom_X']

variable {d : ℕ} {x : CH Gr.scheme 0}

theorem read_C (hx : x ∈ degree Gr.scheme 0 d) (k : ℕ) (hd : d+k < 10) :
    readPoly (d+k) (C k x) = signedPoly k * readPoly d x := by
  apply Vieta.integral_ext
  intro v hv
  rw [map_mul,read_eval,read_eval,plug_signed,sample_C v hv hx k hd]

theorem read_Q (hx : x ∈ degree Gr.scheme 0 d) (k : ℕ) (hd : d+k < 10) :
    readPoly (d+k) (Universal.U k x) = Vieta.completePoly k * readPoly d x := by
  apply Vieta.integral_ext
  intro v hv
  rw [map_mul,read_eval,read_eval,Vieta.plug_complete,sample_Q v hv hx k hd]

theorem read_word (l : List ℕ) (hd : l.sum+l.length < 10) :
    readPoly (l.sum+l.length) (listWord Universal.U l) = Vieta.wordPoly l := by
  apply Vieta.integral_ext
  intro v hv
  rw [read_eval,sample_word v hv l hd,Vieta.plug_word]

theorem all_weights (v : Fin 6 → ℚ) (l : List ℕ) (hd : l.sum+l.length < 10) :
    sample v (l.sum+l.length) (listWord Universal.U l) =
      (l.map (fun i => Vieta.complete v (i+1))).prod := by
  rw [← read_eval,read_word l hd,Vieta.plug_word]

theorem sub_weights (v : Fin 6 → ℚ) (k : ℕ) (hk : k < 10) :
    sample v k (C k unitGr) = Vieta.signed v k := by
  have h := read_C unit_degree k (by omega)
  rw [Nat.zero_add] at h
  rw [← read_eval,h,map_mul,plug_signed,read_eval,sample,unit_product]
  exact (congrArg (Vieta.signed v k * ·) (measure_base 6 v)).trans (mul_one _)

#check read_Q
#check read_word
#check sub_weights
#print axioms read_C
#print axioms read_Q
#print axioms read_word
#print axioms all_weights
#print axioms sub_weights
end H4.Stacks433.EulerGeometry.Lines.Rays
end
