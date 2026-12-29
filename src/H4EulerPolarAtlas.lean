import H4EulerPolarFrame

/-! # 直交条件の表現と射影束の局所自明化 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T06
open H4.Stacks433.Homogeneous
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry.Polar
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {n : ℕ} {X D Y T : Scheme.{0}}
    {π : D ⟶ X} {x : Family X n} {y : Family D n}

structure Incidence (π : D ⟶ X) (x : Family X n) (y : Family D n) : Prop where
  zero : form (Homogeneous.read π x) y = 0
  lift : ∀ (T : Scheme.{0}) (f : T ⟶ X) (L : Line T) (v : Family T n),
    (∀ i, L.IsSection (v i)) → Spans v → form (Homogeneous.read f x) v = 0 →
    ∃! g : T ⟶ D, (g ≫ₘ π) = f ∧ Homogeneous.Same v (Homogeneous.read g y)

theorem Incidence.base (h : Incidence π x y) (u : Y ⟶ X) :
    Incidence (pullback.snd π u) (Homogeneous.read u x)
      (Homogeneous.read (pullback.fst π u) y) := by
  let a := pullback.fst π u
  let b := pullback.snd π u
  have eq : a ≫ₘ π = b ≫ₘ u := pullback.condition
  constructor
  · rw [← Homogeneous.read_comp,← eq,Homogeneous.read_comp]
    exact zero_base h.zero _
  intro T f L v hv gv z
  rw [← Homogeneous.read_comp] at z
  obtain ⟨j,⟨hj,he⟩,uniq⟩ := h.lift T (f ≫ₘ u) L v hv gv z
  let g := pullback.lift j f hj
  have ga : g ≫ₘ a = j := pullback.lift_fst ..
  have gb : g ≫ₘ b = f := pullback.lift_snd ..
  refine ⟨g,⟨gb,?_⟩,?_⟩
  · rw [← Homogeneous.read_comp,ga]
    exact he
  rintro w ⟨bw,hw⟩
  apply pullback.hom_ext
  · rw [ga]
    apply uniq
    rw [Category.assoc,eq,← Category.assoc,bw,Homogeneous.read_comp]
    exact ⟨rfl,hw⟩
  exact bw.trans gb.symm

theorem rotate_form (x y : Family X n) (e : Equiv.Perm (Fin (n+1))) :
    form (x ∘ e) (y ∘ e) = form x y := by
  funext t
  exact Equiv.sum_comp e fun i => x i t * y i t

theorem Incidence.permute (h : Incidence π x y) (e : Equiv.Perm (Fin (n+1))) :
    Incidence π (x ∘ e) (y ∘ e) := by
  constructor
  · change form ((Homogeneous.read π x) ∘ e) (y ∘ e) = _
    rw [rotate_form,h.zero]
  intro T f L v hv gv z
  have span : Spans (v ∘ e.symm) := by
    intro t
    obtain ⟨i,hi⟩ := gv t
    exact ⟨e i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hi⟩
  have eq : form (Homogeneous.read f x) (v ∘ e.symm) = 0 := by
    rw [← rotate_form _ _ e,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    exact z
  obtain ⟨g,⟨hg,he⟩,uniq⟩ := h.lift T f L _ (fun i => hv (e.symm i)) span eq
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro t
    obtain ⟨a,ha⟩ := he t
    exact ⟨a,fun i => by simpa only [Homogeneous.read,Function.comp_apply,Equiv.symm_apply_apply] using ha (e i)⟩
  rintro w ⟨hw,hv⟩
  apply uniq
  refine ⟨hw,fun t => ?_⟩
  obtain ⟨a,ha⟩ := hv t
  refine ⟨a,fun i => ?_⟩
  have u := ha (e.symm i)
  change _ = a.val * Homogeneous.read w y (e (e.symm i)) t at u
  rw [Equiv.apply_symm_apply] at u
  exact u

section
variable {x : Family X (n+1)} {y : Family D (n+1)} {L : Line X} {M : Line D}

theorem Incidence.frame (h : Incidence π x y)
    (hx : ∀ i, L.IsSection (x i)) (unit : ∀ t, IsUnit (x 0 t))
    (hy : ∀ i, M.IsSection (y i)) (span : Spans y) : InFrame π M n := by
  have u {T : Scheme.{0}} (f : T ⟶ X) (t : T) : IsUnit (Homogeneous.read f x 0 t) :=
    (unit _).map (f.stalkMap t).hom
  refine ⟨Head.rest y,fun i => hy i.succ,rest_spans (u π) span h.zero,?_⟩
  intro T f N v hv gv
  let a := Homogeneous.read f x
  let s := fill a v
  have sec : ∀ i, ((L.pull f).tensor N).IsSection (s i) :=
    fill_regular (x := a) (fun i => section_read (hx i) f) hv
  obtain ⟨g,⟨hg,he⟩,uniq⟩ := h.lift T f _ s sec (fill_spans (u f) gv) (fill_zero a v)
  refine ⟨g,⟨hg,(rest_fill (u f) v).symm.trans (Head.rest_same he)⟩,?_⟩
  rintro j ⟨hj,hv⟩
  have z : form a (Homogeneous.read j y) = 0 := by
    have t := zero_base h.zero j
    rw [← Homogeneous.read_comp,hj] at t
    exact t
  apply uniq
  exact ⟨hj,(fill_same a hv).trans (recover (u f) z)⟩

open H4.Work.T04.Hyperplane

theorem Incidence.charts {k : Type} [Field k] (p : X ⟶ Spec (.of k)) (h : Incidence π x y)
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hy : ∀ i, M.IsSection (y i)) (gy : Spans y) :
    Fiber.Charts p π (frames M) n := by
  obtain ⟨f,⟨_,eq⟩,_⟩ := classify p hx gx
  let U := patch f
  let 𝒰 := X.openCoverOfIsOpenCover U (by
    apply top_unique
    intro t _
    obtain ⟨i,hi⟩ := gx t
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,(nonvanishing f i t).mp ((eq.unit i t).mp hi)⟩)
  apply Homogeneous.charts _ _ _ 𝒰
  intro (i : Fin (n+1+1))
  let u := (U i).ι
  let e := Equiv.swap 0 i
  let v := pullback.fst π u
  have span : Spans ((Homogeneous.read v y) ∘ e) := by
    intro t
    obtain ⟨j,hj⟩ := gy.base v t
    exact ⟨e.symm j,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hj⟩
  refine ((h.base u).permute e).frame (L := L.pull u)
    (fun j => section_read (hx (e j)) u) ?_ (fun j => section_read (hy (e j)) v) span
  intro t
  rw [Function.comp_apply,show e 0 = i by simp [e]]
  exact (((eq.unit i (u t)).mpr ((nonvanishing f i (u t)).mpr t.property))).map (u.stalkMap t).hom

#print axioms Incidence.frame
#print axioms Incidence.charts
end

end H4.Stacks433.EulerGeometry.Polar
end
