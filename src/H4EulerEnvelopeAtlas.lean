import H4EulerEnvelopeMake

/-! # 射影閉包が階数 r + 1 の射影束であること -/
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

theorem frame_coordinates [IsOpenImmersion u] :
    let p := pullback.fst (projective z) u
    let q := pullback.snd (projective z) u
    let L := (Work.T04.asLine (O1 z)).pull p
    let s := mix c.L q (std (p ≫ₘ homogeneous z))
    (∀ i, L.IsSection (s i)) ∧ Spans s ∧ Represents q s := by
  let p := pullback.fst (projective z) u
  let q := pullback.snd (projective z) u
  have eq : p ≫ₘ projective z = q ≫ₘ u := pullback.condition
  let g := p ≫ₘ homogeneous z
  let s := mix c.L q (std g)
  have recov : Same (mix c.A q s) (std g) := recover z c p q eq
  refine ⟨?_,?_,?_⟩
  · apply mix_regular
    intro j
    have h := section_read (std_regular (homogeneous z) j) p
    change (Work.T04.asLine (O1 z) |>.pull p).IsSection (Homogeneous.read p (std (homogeneous z)) j) at h
    rw [std_read] at h
    exact h
  · apply mix_units c.A q
    intro t
    obtain ⟨j,hj⟩ := std_spans g t
    exact ⟨j,(recov.unit j t).mpr hj⟩
  intro R f L v sec gen
  let w := u ≫ₘ z.field
  let b := pullback.fst (projectiveMap K r) w
  let d := pullback.snd (projectiveMap K r) w
  obtain ⟨t,ht,ct⟩ := make z c
  obtain ⟨l,⟨hl,cl⟩,_⟩ := classify (f ≫ₘ w) sec gen
  let j := pullback.lift l f hl
  have jb : j ≫ₘ b = l := pullback.lift_fst ..
  have jd : j ≫ₘ d = f := pullback.lift_snd ..
  have ef : (j ≫ₘ t) ≫ₘ projective z = f ≫ₘ u := by
    rw [Category.assoc,ht,← Category.assoc]
    exact congrArg (· ≫ₘ u) jd
  let m := pullback.lift (j ≫ₘ t) f ef
  have mp : m ≫ₘ p = j ≫ₘ t := pullback.lift_fst ..
  have mq : m ≫ₘ q = f := pullback.lift_snd ..
  have cm : Same v (Homogeneous.read m s) := by
    have h := mix_same c.L d ct
    rw [mix_inverse c.A d c.L c.left] at h
    have hj := h.base j
    change Same (Homogeneous.read j (std b)) _ at hj
    rw [std_read,jb,mix_read,jd,std_read] at hj
    change Same v (Homogeneous.read m (mix c.L q (std (p ≫ₘ homogeneous z))))
    rw [mix_read,mq,std_read,← Category.assoc,mp,Category.assoc]
    exact cl.trans hj
  refine ⟨m,⟨mq,cm⟩,?_⟩
  rintro a ⟨ha,ca⟩
  refine pullback.hom_ext ?_ (ha.trans mq.symm)
  have sameBase : (a ≫ₘ p) ≫ₘ projective z = (m ≫ₘ p) ≫ₘ projective z := by
    rw [Category.assoc,Category.assoc,eq,← Category.assoc,← Category.assoc,ha,mq]
  apply proj_ext z sameBase
  apply hom_ext
  · rw [Category.assoc (a ≫ₘ p),Category.assoc (m ≫ₘ p),proj_base,
      ← Category.assoc (a ≫ₘ p),sameBase,Category.assoc (m ≫ₘ p)]
  have ea := recov.base a
  have em := recov.base m
  rw [mix_read,std_read,ha] at ea
  rw [mix_read,std_read,mq] at em
  rw [Category.assoc,Category.assoc]
  exact ea.symm.trans ((mix_same c.A f (ca.symm.trans cm)).trans em)

theorem in_frame [IsOpenImmersion u] (C : z.Chart r u) :
    InFrame (pullback.snd (projective z) u)
      ((Work.T04.asLine (O1 z)).pull (pullback.fst (projective z) u)) r :=
  ⟨_,frame_coordinates z C⟩

theorem charts (𝒰 : Scheme.OpenCover.{0} z.Y) (h : ∀ i, z.Chart r (𝒰.f i)) :
    Fiber.Charts z.field (projective z) (Work.T06.frames (Work.T04.asLine (O1 z))) r := by
  apply Homogeneous.charts _ _ _ 𝒰
  intro i
  exact in_frame z (h i)

#print axioms frame_coordinates
#print axioms charts

end Packet

end H4.Stacks433.EulerGeometry.Envelope
end
