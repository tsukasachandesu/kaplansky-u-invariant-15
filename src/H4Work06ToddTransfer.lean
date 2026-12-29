import H4Work06ToddSections
import H4Work06ToddSum
import H4SeedProducts

/-!
# 補正順像の合成と作用の係数

接束の Whitney 和を入力にして、順像の合成に必要な三成分を計算する。
t との可換性で一次項と二次項を一意に切り出す。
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

variable {X Y : Scheme.{0}}

def tau (a : ℕ → AddMonoid.End (CH X 8)) : AddMonoid.End (Carrier X) :=
  AddMonoidHom.mk' (fun z =>
    (z.1,z.2.1 + Todd.t a z.1,z.2.2 + Todd.t a z.2.1 + Todd.t2 a z.1))
    (by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
      exact Prod.ext rfl (Prod.ext (by dsimp; abel) (by dsimp; abel)))

theorem tau_mul (a b : ℕ → AddMonoid.End (CH X 8))
    (ha : a 0 = 1) (hb : b 0 = 1) (aa : ∀ i j, Commute (a i) (a j))
    (ab : ∀ i j, Commute (a i) (b j)) (bb : ∀ i j, Commute (b i) (b j))
    (z : Carrier X) :
    tau a (tau b z) = tau (whitneySum a b) z := by
  obtain ⟨h1,h2⟩ := multiplicative a b ha hb aa ab bb
  have e (z : Carrier X) (c : ℕ → AddMonoid.End (CH X 8)) : tau c z =
      (z.1,z.2.1 + Todd.t c z.1,z.2.2 + Todd.t c z.2.1 + Todd.t2 c z.1) := rfl
  rw [e,e,e,h1,h2]
  change (z.1,z.2.1 + Todd.t b z.1 + Todd.t a z.1,
    z.2.2 + Todd.t b z.2.1 + Todd.t2 b z.1 + Todd.t a (z.2.1 + Todd.t b z.1) +
      Todd.t2 a z.1) =
    (z.1,z.2.1 + (Todd.t a z.1 + Todd.t b z.1),
     z.2.2 + (Todd.t a z.2.1 + Todd.t b z.2.1) +
       (Todd.t2 a z.1 + Todd.t a (Todd.t b z.1) + Todd.t2 b z.1))
  rw [map_add]
  exact Prod.ext rfl (Prod.ext (by dsimp; abel) (by dsimp; abel))

theorem tau_move (r : CH X 8 →+ CH Y 8) (a : ℕ → AddMonoid.End (CH X 8))
    (b : ℕ → AddMonoid.End (CH Y 8)) (h : ∀ i z, r (a i z) = b i (r z))
    (z : Carrier X) : lift r (tau a z) = tau b (lift r z) := by
  change (r z.1,r (z.2.1 + Todd.t a z.1),
    r (z.2.2 + Todd.t a z.2.1 + Todd.t2 a z.1)) = _
  rw [map_add,map_add,map_add,(Todd.commute _ _ _ h _).1,(Todd.commute _ _ _ h _).1,
    (Todd.commute _ _ _ h _).2]
  rfl

def correctedPush (D : ChernData p) (W : Source p) : Carrier W.Y →+ Carrier P :=
  (send D W).comp (tau (D.cap W))

def constTerm (X : Scheme.{0}) : CH X 8 →+ Carrier X :=
  AddMonoidHom.mk' (fun x => (x,0,0)) (by intros; simp)

theorem tau_one (D : ChernData p) (W : Source p) :
    tau (D.cap W) (constTerm W.Y (prime 8 (genericPoint W.Y))) = fundamental D W := by
  let z := prime 8 (genericPoint W.Y)
  change (z,0 + Todd.t (D.cap W) z,0 + Todd.t (D.cap W) 0 + Todd.t2 (D.cap W) z) = _
  rw [map_zero,zero_add,zero_add,zero_add]
  rfl

def timesT (z : Carrier X) : Carrier X := (0,z.1,z.2.1)

theorem lift_t (r : CH X 8 →+ CH Y 8) (z : Carrier X) :
    lift r (timesT z) = timesT (lift r z) := by
  simp only [lift_apply,timesT,map_zero]

theorem tau_t (a : ℕ → AddMonoid.End (CH X 8)) (z : Carrier X) :
    tau a (timesT z) = timesT (tau a z) := by
  change (0,z.1 + Todd.t a 0,z.2.1 + Todd.t a z.1 + Todd.t2 a 0) = _
  rw [map_zero,map_zero,add_zero,add_zero]
  rfl

theorem H_pow_t (b : AddMonoid.End (CH X 8)) (n : ℕ) (z : Carrier X) :
    (H b ^ n) (timesT z) = timesT ((H b ^ n) z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change H b ((H b ^ n) (timesT z)) = timesT (H b ((H b ^ n) z))
    rw [ih]
    let w := (H b ^ n) z
    change (b 0,b w.1 + (b^4) 0,b w.2.1 + (b^4) w.1 + (4 : ℕ) • (b^7) 0) = _
    rw [map_zero,map_zero,map_zero,smul_zero,add_zero,add_zero]
    rfl

def linear (F : AddMonoid.End (Carrier X)) : AddMonoid.End (CH X 8) :=
  AddMonoidHom.mk' (fun x => (F (constTerm X x)).2.1) (by intros; simp)

def quadratic (F : AddMonoid.End (Carrier X)) : AddMonoid.End (CH X 8) :=
  AddMonoidHom.mk' (fun x => (F (constTerm X x)).2.2) (by intros; simp)

theorem coefficients (F : AddMonoid.End (Carrier X)) (q : AddMonoid.End (CH X 0))
    (ht : ∀ z, F (timesT z) = timesT (F z))
    (hq : ∀ x, (F (constTerm X x)).1 = mod8End q x) :
    multiply q (linear F) (quadratic F) = F := by
  apply AddMonoidHom.ext
  rintro ⟨x,y,z⟩
  have decomp : (x,y,z) = constTerm X x + timesT (constTerm X y) +
      timesT (timesT (constTerm X z)) := by simp [constTerm,timesT]
  conv => rhs; rw [decomp,map_add,map_add,ht,ht,ht]
  let g := fun x => F (constTerm X x)
  change (mod8End q x,mod8End q y + (g x).2.1,mod8End q z + (g y).2.1 + (g x).2.2) =
    ((g x).1 + 0 + 0,(g x).2.1 + (g y).1 + 0,(g x).2.2 + (g y).2.1 + (g z).1)
  simp only [g,hq,add_zero]
  exact Prod.ext rfl (Prod.ext (by dsimp; abel) (by dsimp; abel))

#print axioms tau_mul
#print axioms coefficients
end H4.Work.T06
end
