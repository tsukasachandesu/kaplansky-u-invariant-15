import H4EulerEnvelopeRecover

/-! # 標準射影束から射影閉包への写像 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
variable {k : Type} [Field k] {m n r : ℕ} {X Y S T Z D : Scheme.{0}}
open H4.Work.T05.OnFiber.Compactification
namespace Packet
attribute [local instance] Packet.noeth Packet.reduced MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] (z : Packet K n)
variable {u : S ⟶ z.Y} (c : z.Chart r u)

abbrev zeroChart (K : Type) [Field K] (r : ℕ) : Spec (.of (Segre.RingAt (m:=r) K 0)) ⟶
    projectiveSpace K r := Segre.chart (m:=r) K 0

theorem zero_dense (K : Type) [Field K] (r : ℕ) :
    IsSchemeTheoreticallyDominant (zeroChart K r) := by
  let k := Segre.make (i:=(0 : Fin (r+1))) (m:=r) (𝟙 (Spec (.of K))) (fun _ => 1) rfl
  have : Nonempty (Spec (.of (Segre.RingAt (m:=r) K 0))) := ⟨k (genericPoint _)⟩
  have : IsDominant (zeroChart K r) :=
    ⟨(zeroChart K r).isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant _

theorem point_base : pointAt z ≫ₘ incl (n:=n) K 0 ≫ₘ projectiveMap K n = z.π ≫ₘ z.field :=
  Segre.make_base _ _ _

theorem make_on_open (x : T ⟶ S) (f : T ⟶ z.Y) (base : f = x ≫ₘ u)
    (b : T ⟶ projectiveSpace K r) [Flat b]
    (g : T ⟶ projectiveSpace K n)
    (hg : g ≫ₘ projectiveMap K n = f ≫ₘ z.field)
    (w : Same (mix c.A x (std b)) (std g)) :
    ∃ t : T ⟶ closure z, t ≫ₘ projective z = f ∧ t ≫ₘ homogeneous z = g := by
  let j := pullback.fst b (zeroChart K r)
  let k := pullback.snd b (zeroChart K r)
  have jk : j ≫ₘ b = k ≫ₘ zeroChart K r := pullback.condition
  have := zero_dense K r
  have : IsSchemeTheoreticallyDominant j := by unfold j; infer_instance
  let a := Segre.coord (m:=r) (k:=K) (i:=0) k
  let y := j ≫ₘ x
  let d := (c.A.map y.appTop.hom) *ᵥ (fun l : Fin r => a l.succ)
  obtain ⟨v,⟨hv,ev⟩,_⟩ := c.realizes y (fun l : Fin r => a l.succ)
  have hf : v ≫ₘ z.π = j ≫ₘ f := by rw [base,← Category.assoc]; exact hv
  apply dense_lift z f g hg j v hf
  apply hom_ext
  · rw [Category.assoc j g,hg,Category.assoc v,Category.assoc (pointAt z) (incl (n:=n) K 0)]
    rw [point_base,← Category.assoc,hf,Category.assoc]
  have ww := w.base j
  rw [mix_read,std_read,std_read,jk] at ww
  have ha := mix_same c.A y (chart_row (k:=K) (n:=r) (j:=0) k)
  change Same _ (mix c.A y (row a)) at ha
  rw [mix_row] at ha
  have eq : Fin.cons (a 0) d = here (n:=n) (j:=0) (v ≫ₘ pointAt z) := by
    funext i
    cases i using Fin.cases with
    | zero => exact (Segre.coord_self k).trans (Segre.coord_self (v ≫ₘ pointAt z)).symm
    | succ i =>
      rw [Fin.cons_succ,point_read]
      exact (congrFun ev i).symm
  rw [← Category.assoc]
  refine (chart_row (k:=K) (n:=n) (j:=0) (v ≫ₘ pointAt z)).trans ?_
  change Same (row (here (n:=n) (j:=0) (v ≫ₘ pointAt z))) _
  rw [← eq]
  exact ha.symm.trans ww

theorem make :
    let b := pullback.fst (projectiveMap K r) (u ≫ₘ z.field)
    let d := pullback.snd (projectiveMap K r) (u ≫ₘ z.field)
    ∃ t : pullback (projectiveMap K r) (u ≫ₘ z.field) ⟶ closure z,
      t ≫ₘ projective z = d ≫ₘ u ∧
      Same (mix c.A d (std b)) (std (t ≫ₘ homogeneous z)) := by
  intro b d
  let f := d ≫ₘ u
  have h := mix_regular c.A d (std_regular b)
  have gen := mix_spans c.A d c.L c.left (std_spans b)
  obtain ⟨g,⟨hg,w⟩,_⟩ := classify (f ≫ₘ z.field) h gen
  have : Flat b := by unfold b; infer_instance
  obtain ⟨t,ht,et⟩ := make_on_open z c d f rfl b g hg w
  exact ⟨t,ht,by rw [et]; exact w⟩

#print axioms zero_dense
#print axioms make

end Packet

end H4.Stacks433.EulerGeometry.Envelope
end
