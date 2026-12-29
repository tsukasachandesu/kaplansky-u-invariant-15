import H4Work06ToddNormal
import H4VirtualTangent

/-!
# 滑らかな因子の包含に対する仮想接束の補正項

法束の双対ではなく、K 群での負の直線束を用いる。
c(−L) = 1 / (1 + c₁(L) X) から両方の補正項を求める。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

section
open PowerSeries
variable {R : Type} [Ring R]

def inverseLine (a : R) : ℕ → R :=
  Todd.virtual (fun _ => 0) (fun i => if i = 1 then a else 0)

theorem inverseLine_eq (a : R) (i : ℕ) : inverseLine a i = (-a)^i := by
  induction i with
  | zero => rw [pow_zero]; exact Todd.virtual_zero _ _
  | succ n ih =>
    let l : ℕ → R := fun i => if i = 1 then a else 0
    have eq : Todd.totalSix l = 1 + PowerSeries.C a * X^1 := by
      ext j
      rw [Todd.totalSix,coeff_mk,map_add,coeff_one,coeff_C_mul_X_pow]
      unfold l
      split_ifs <;> simp_all
    have e := congrArg (coeff (n+1)) (Todd.whitney (fun _ => 0) l)
    rw [eq,mul_add,mul_one,← mul_assoc,map_add,coeff_mul_X_pow,coeff_mul_C,
      Todd.totalSix,coeff_mk,if_neg n.succ_ne_zero,ite_self] at e
    change inverseLine a (n+1) + inverseLine a n * a = 0 at e
    rw [pow_succ,← ih,mul_neg]
    exact eq_neg_of_add_eq_zero_left e

theorem inverseLine_todd (a : R) :
    Todd.t (inverseLine a) = a^3 ∧ Todd.t2 (inverseLine a) = 4*a^6 := by
  simp only [Todd.t,Todd.t2,Todd.s3,Todd.pairCubes,inverseLine_eq]
  constructor <;> noncomm_ring

end

variable [Infinite k]

/-- i : D → W の補正順像の三成分。閉埋め込みには一般のノルム公式は要らない。 -/
def divisorPush (l : Line W.Y) (c : Component p W) : Carrier W.Y :=
  letI := c.closed
  let b := inverseLine (c₁ c.D 8 (l.pull c.i))
  let r := properPush c.i (divisorCriterion_closed c.i) 8
  let z := prime 8 (genericPoint c.D.Y)
  (r z, r (Todd.t b z), r (Todd.t2 b z))

theorem divisorPush_eq (l : Line W.Y) (c : Component p W) :
    letI := c.closed
    let a := c₁ c.D 8 (l.pull c.i)
    let z := prime 8 (genericPoint c.D.Y)
    divisorPush l c = (prime 8 (point c),closedPush c.i 8 ((a^3) z),
      (4 : ℕ) • closedPush c.i 8 ((a^6) z)) := by
  have := c.closed
  let a := c₁ c.D 8 (l.pull c.i)
  let z := prime 8 (genericPoint c.D.Y)
  have e : closedPush c.i 8 z = prime 8 (point c) := closedPush_single _ _ _ _
  have q : (4 * a^6 : AddMonoid.End _) z = (4 : ℕ) • (a^6) z := by
    rw [show (4 : AddMonoid.End (CH c.D.Y 8)) = 1+1+1+1 by norm_num]
    change (a^6) z + (a^6) z + (a^6) z + (a^6) z = _
    abel
  simp only [divisorPush,properPush_eq_closedPush]
  change (closedPush c.i 8 z,closedPush c.i 8 (Todd.t (inverseLine a) z),
    closedPush c.i 8 (Todd.t2 (inverseLine a) z)) = _
  rw [(inverseLine_todd a).1,(inverseLine_todd a).2,e,q,map_nsmul]

#print axioms inverseLine_todd
#print axioms divisorPush_eq
end H4.Work.T06
end
