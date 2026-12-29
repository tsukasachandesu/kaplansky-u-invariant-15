import H4Eq10Choice
import H4TowerPlaneZero
import H4EulerPolarFrame

/-! # 平面・指定点・割線の方程式と任意の添字を持つ零スキーム -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open Spread

abbrev PlaneIndex := Fin 8 ⊕ Fin 4
abbrev PointIndex := Short ⊕ Fin 4
def planeId : PlaneIndex → Axis := Sum.elim az ay
def pointId : PointIndex → Axis := Sum.elim (keep 0) ax

abbrev planeEq (a : Axis → Values X) := a ∘ planeId
abbrev pointEq (a : Axis → Values X) := a ∘ pointId

theorem section_scale (p : X ⟶ Spec (.of k)) (r : k) {b : Values X} (h : L.IsSection b) :
    L.IsSection (fun t => κ p t r * b t) := by
  intro x
  obtain ⟨U,hx,u,hu⟩ := h x
  refine ⟨U,hx,scalars p U r * u,fun t ht => ?_⟩
  simp only [map_mul,hu t ht,mul_assoc]
  exact congrArg (· * _) (DFunLike.congr_fun (Transverse.germ_scalars p U t ht) r)

theorem section_sub {s t : Values X} (hs : L.IsSection s) (ht : L.IsSection t) :
    L.IsSection (s-t) := by
  have g := Polar.sum_sections (a := fun i : Bool => if i then s else -t)
    (L := L) (by rintro (_ | _); exact Polar.negative ht; exact hs)
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] at g
  rw [sub_eq_add_neg]
  exact g

theorem Grid.lines_regular (h : Grid p L d a) (c : Fin 3 → k) (j : Fin 3) :
    L.IsSection (lines p a c j) :=
  section_sub (h.regular (ax j.succ)) (section_scale p (c j) (h.regular (ax 0)))

theorem Grid.secant_regular (h : Grid p L d a) (c : Fin 3 → k) (l : Compare) :
    L.IsSection (secant p a c l) := by
  rcases l with l|l
  · exact h.regular (keep 0 l)
  exact h.lines_regular c l

theorem zero_list [CharZero k] {ι : Type} [Fintype ι] (p : X ⟶ Spec (.of k))
    (hu : ∀ j, L.IsSection (a j)) (gen : ∀ z, ∃ j, IsUnit (a j z))
    (s : ι → Values X) (hs : ∀ j, L.IsSection (s j)) :
    ∃ (T : Scheme.{0}) (g : T ⟶ X), IsClosedImmersion g ∧ IsZeroScheme g s := by
  classical
  let e : Fin 16 ≃ Axis := (Fintype.equivFinOfCardEq (by simp [Axis])).symm
  let b := (Fintype.equivFin ι).symm
  have sp : Spans (a ∘ e : Family X 15) := by
    intro z
    obtain ⟨j,hj⟩ := gen z
    exact ⟨e.symm j,by simpa using hj⟩
  obtain ⟨T,g,hg,eq⟩ := Plane.all_cuts p (fun j => hu (e j)) sp (s:=s ∘ b)
    (fun j => hs (b j))
  refine ⟨T,g,hg,?_⟩
  intro S r
  rw [eq]
  refine ⟨fun h j => ?_,fun h l => h (b l)⟩
  obtain ⟨l,rfl⟩ := b.surjective j
  exact h l

theorem pole_indices {A : Type} {t : Axis → A} (P : A → Prop) :
    (∀ i, i ≠ ay 0 → P (t i)) ↔ ∀ l, P (t (pointId l)) := by
  constructor
  · rintro h ((l|l)|l) <;> apply h <;> simp [pointId,keep,ax,ay,az]
  intro h j ne
  rcases j with j|j|l
  · exact h (.inr j)
  · cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ l => exact h (.inl (.inr l))
  · exact h (.inl (.inl l))

theorem Marked.scheme (h : Marked a i) : IsZeroScheme i (pointEq a) := by
  intro T r
  rw [h,forall_comm (α:=PointIndex)]
  exact forall_congr' fun t => pole_indices (t:=fun j => (r.stalkMap t).hom (a j (r t))) (· = 0)

theorem closed_of_equations [CharZero k] [Mono i] (h : Grid p L d a) (m : Marked a i) :
    IsClosedImmersion i := by
  obtain ⟨Z,g,hg,hz⟩ := zero_list p h.regular h.spans (pointEq a) (fun l => h.regular (pointId l))
  obtain ⟨r,hr⟩ := (hz i).mpr (fun l t => m.scheme.zero l t)
  obtain ⟨s,hs⟩ := (m.scheme g).mpr (fun l t => hz.zero l t)
  have : IsIso r := ⟨s,(cancel_mono i).mp (by rw [Category.assoc,hs,hr,Category.id_comp]),
    (cancel_mono g).mp (by rw [Category.assoc,hr,hs,Category.id_comp])⟩
  rw [← hr]
  infer_instance

#print axioms closed_of_equations
end H4.Stacks433.Eq10
end
