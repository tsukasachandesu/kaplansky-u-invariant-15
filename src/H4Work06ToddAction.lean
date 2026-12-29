import H4Work06ToddCut
import H4Work06ToddIntersection
import H4VirtualTangent

/-!
# 三成分の Chow 群上で補正した第一 Chern 作用を実現する

次数 d の出力には c₁ は d−1、t は d+3 の入力を使う。各次数を
独立に記録するので、順像の定義に Chow 群の環構造や次数射影を要しない。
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

abbrev Graded (X : Scheme.{0}) := ℤ → Carrier X

def lift {X Y : Scheme.{0}} (r : CH X 8 →+ CH Y 8) : Carrier X →+ Carrier Y :=
  AddMonoidHom.mk' (fun z => (r z.1,r z.2.1,r z.2.2)) (by intros; simp)

def param (X : Scheme.{0}) : AddMonoid.End (Graded X) :=
  AddMonoidHom.mk' (fun z d => (0,(z (d+3)).1,(z (d+3)).2.1)) (by
    intros; funext d; simp)

def step {X : Scheme.{0}} (b : AddMonoid.End (CH X 8)) : AddMonoid.End (Graded X) :=
  AddMonoidHom.mk' (fun z d => lift b (z (d-1))) (by intros; funext d; simp)

theorem lift_apply {X Y : Scheme.{0}} (r : CH X 8 →+ CH Y 8) (z : Carrier X) :
    lift r z = (r z.1,r z.2.1,r z.2.2) := rfl

theorem lift_v {X Y : Scheme.{0}} (r : CH X 8 →+ CH Y 8) (z : Carrier X) :
    lift r (timesV X z) = timesV Y (lift r z) := by
  change (r 0,r ((-2 : ℤ) • z.1),r ((-2 : ℤ) • z.2.1)) =
    (0,(-2 : ℤ) • r z.1,(-2 : ℤ) • r z.2.1)
  rw [map_zero,map_zsmul,map_zsmul]

theorem step_commute {X : Scheme.{0}} (b : AddMonoid.End (CH X 8)) :
    Commute (param X) (step b) := by
  apply AddMonoidHom.ext
  intro z
  funext d
  change (0,b (z (d+3-1)).1,b (z (d+3-1)).2.1) =
    (b 0,b (z (d-1+3)).1,b (z (d-1+3)).2.1)
  rw [map_zero,show d+3-1 = d-1+3 by omega]

variable [Infinite k]

def gens (W : Source p) : Set (AddMonoid.End (Graded W.Y)) :=
  insert (param W.Y) (Set.range (fun a => step (c₁ W 8 a)))

def ops (W : Source p) := Subring.closure (gens W)

instance comm_ops (W : Source p) : IsMulCommutative (ops W) := by
  apply Subring.isMulCommutative_closure
  rintro _ (rfl | ⟨a,rfl⟩) _ (rfl | ⟨b,rfl⟩)
  · rfl
  · exact step_commute _
  · exact (step_commute _).symm
  · have := source_noetherian p W
    have h := first_commute W.qp 8 a b
    have eq (x : CH W.Y 8) : c₁ W 8 a (c₁ W 8 b x) = c₁ W 8 b (c₁ W 8 a x) :=
      DFunLike.congr_fun h.eq x
    apply AddMonoidHom.ext
    intro z
    funext d
    exact Prod.ext (eq _) (Prod.ext (eq _) (eq _))

open scoped IsMulCommutative

def U (W : Source p) : ops W := ⟨param W.Y,Subring.subset_closure (Set.mem_insert _ _)⟩
def C (W : Source p) (a : Line W.Y) : ops W :=
  ⟨step (c₁ W 8 a),Subring.subset_closure (Set.mem_insert_of_mem _ ⟨a,rfl⟩)⟩

theorem C_tensor (a b : Line W.Y) : C W (a.tensor b) = C W a + C W b := by
  have := source_noetherian p W
  have e : c₁ W 8 (a.tensor b) = c₁ W 8 a + c₁ W 8 b := first_tensor a W.qp 8 b
  apply Subtype.ext
  change step (c₁ W 8 (a.tensor b)) = step (c₁ W 8 a) + step (c₁ W 8 b)
  rw [e]
  rfl

theorem eight (W : Source p) : (8 : ops W) = 0 := by
  have e (z : CH W.Y 8) : (8 : ℕ) • z = 0 := by
    rw [← natCast_zsmul]; exact multiple_zero 8 z
  change (8 : ops W) = 0
  rw [show (8 : ops W) = (8 : ℕ) • (1 : ops W) by simp]
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro z
  funext d
  change (8 : ℕ) • (z d) = 0
  exact Prod.ext (e _) (Prod.ext (e _) (e _))

theorem cube (W : Source p) : U W ^ 3 = 0 := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro z
  funext d
  rfl

variable [IsIntegral P] (D : ChernData p)

def fundamental (W : Source p) : Carrier W.Y :=
  let z := prime 8 (genericPoint W.Y)
  (z,Todd.t (D.cap W) z,Todd.t2 (D.cap W) z)

def start (W : Source p) : Graded W.Y :=
  fun d => if codim W = d then fundamental D W else 0

def send (W : Source p) := lift (properPush W.f (D.descend W) 8)

def push (W : Source p) (d : ℤ) : ops W →+ Carrier P :=
  AddMonoidHom.mk' (fun r => send D W (r.val (start D W) d)) (by
    intro a b
    exact map_add (send D W) _ _)

theorem shift (W : Source p) (d : ℤ) (z : ops W) :
    push D W d (_root_.Kaplansky.Twist.v (U W) * z) =
    timesV P (push D W (d+3) z) := by
  rw [_root_.Kaplansky.Twist.v,neg_mul,mul_assoc,two_mul,map_neg,map_add]
  rw [← show (lift _ _) = timesV P (push D W (d+3) z) from
    lift_v (properPush W.f (D.descend W) 8) (z.val (start D W) (d+3))]
  let y := z.val (start D W) (d+3)
  let a : Carrier W.Y := (0,y.1,y.2.1)
  change -(send D W a + send D W a) = send D W (timesV W.Y y)
  rw [← map_add,← map_neg]
  apply congrArg (send D W)
  change -(a+a) = (0,(-2 : ℤ) • y.1,(-2 : ℤ) • y.2.1)
  simp [a,two_smul]

variable [LocallyOfFiniteType p]

theorem basic (W : Source p) : send D W (fundamental D W) = (corrected D.terms).gen W := by
  have h : W.degree = (residueDegree W.f (genericPoint W.Y) : ℤ) := by
    rw [Source.degree]
    split
    · rfl
    · rename_i hn
      have e : residueDegree W.f (genericPoint W.Y) = 0 :=
        not_ne_iff.mp (fun ne => hn (ResidueHeight.height_image p W.f _ ne).symm)
      rw [e,Nat.cast_zero]
  refine Prod.ext ?_ rfl
  change properPush W.f (D.descend W) 8 (prime _ _) = W.degree • prime 8 W.image
  rw [h]
  exact properPush_single W.f (D.descend W) 8 _

def raw (W : Source p) : Raw (corrected D.terms) W where
  R := ops W
  u := U W
  eight := eight W
  cube := cube W
  c := C W
  tensor := C_tensor
  push := push D W
  shift := shift D W
  unit d := by
    change send D W (start D W d) = _
    rw [start]
    split <;> [exact basic D W; exact map_zero _]

#print axioms raw
end H4.Work.T06
end
