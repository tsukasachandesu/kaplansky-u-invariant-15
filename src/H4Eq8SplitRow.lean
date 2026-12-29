import H4Eq8Sweep

/-! # Split coordinate rows over the trivial projective line

The two distinguished coordinates give a retraction. Properness and the
generic point show they span everywhere on the target, even at the boundary.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open Homogeneous H4.Generic.Cycles H4.LM.LogModel

abbrev scalarRow (v : Fin (n+1) → L) : Family (Spec (.of L)) n :=
  Homogeneous.row (fun i => (Scheme.ΓSpecIso (.of L)).inv.hom (v i))

theorem Reads.same {v : Fin (n+1) → L} {g : Spec (.of L) ⟶ projectiveSpace k n}
    (hr : Reads v g) : Homogeneous.Same (scalarRow v) (std g) := by
  intro t
  let i := Work.T04.Hyperplane.idx g t
  have hm : ⊤ ≤ g ⁻¹ᵁ window k i := by
    intro u _
    rw [Subsingleton.elim u t]
    exact idx_in g t
  obtain ⟨hi,he⟩ := hr i hm
  let φ := ((Spec (.of L)).presheaf.germ ⊤ t trivial).hom.comp (Scheme.ΓSpecIso (.of L)).inv.hom
  refine ⟨((isUnit_iff_ne_zero.mpr hi).map φ).unit,fun l => ?_⟩
  have h : φ (v l / v i) = std g l t := by
    rw [← he l]
    unfold φ atPoint
    rw [RingHom.comp_apply,CommRingCat.hom_comp, RingHom.comp_apply,CommRingCat.inv_hom_apply]
    exact std_germ g t (U := ⊤) trivial hm l
  change φ (v l) = φ (v i) * _
  rw [← h,← map_mul,mul_div_cancel₀ _ hi]

structure SplitRow (S : Scheme.{0}) (n : ℕ) where
  pick : Fin 2 → Fin (n+1)
  side : Fin (n+1) → Fin 2
  retract : ∀ i, side (pick i) = i
  c : Fin (n+1) → Γ(S,⊤)
  unit : ∀ i, c (pick i) = 1

namespace SplitRow
variable (R : SplitRow S n) {T : Scheme.{0}}

def expand (f : X ⟶ S) (s : Family X 1) : Family X n :=
  fun l z => (f.stalkMap z).hom (S.presheaf.germ ⊤ (f z) trivial (R.c l)) * s (R.side l) z

theorem pick_eq (f : X ⟶ S) (s : Family X 1) (i : Fin 2) : R.expand f s (R.pick i) = s i := by
  funext z
  simp only [expand,R.unit,map_one,one_mul,R.retract]

theorem spans (f : X ⟶ S) {s : Family X 1} (hs : Spans s) : Spans (R.expand f s) := by
  intro z
  obtain ⟨i,h⟩ := hs z
  exact ⟨R.pick i,by rw [R.pick_eq]; exact h⟩

theorem sections (f : X ⟶ S) {s : Family X 1} {a : Line X} (hs : ∀ i, a.IsSection (s i)) :
    ∀ l, a.IsSection (R.expand f s l) := by
  intro l z
  have hc : GermAt (f z) (fun y => S.presheaf.germ ⊤ y trivial (R.c l)) :=
    ⟨⊤,trivial,R.c l,fun _ _ => rfl⟩
  simp only [expand,mul_assoc]
  exact (GermAt.pull f hc).mul (hs _ z)

theorem natural (f : X ⟶ S) (s : Family X 1) (g : T ⟶ X) :
    Homogeneous.read g (R.expand f s) = R.expand (g ≫ₘ f) (Homogeneous.read g s) := by
  funext i z
  unfold Homogeneous.read expand
  rw [map_mul,Scheme.Hom.stalkMap_comp]
  rfl

theorem congr (f : X ⟶ S) {s t : Family X 1} (h : Homogeneous.Same s t) :
    Homogeneous.Same (R.expand f s) (R.expand f t) := by
  intro z
  obtain ⟨u,e⟩ := h z
  refine ⟨u,fun l => ?_⟩
  rw [expand,expand,e,mul_left_comm]

theorem at_field (x : Spec (.of L) ⟶ S) (u : Fin 2 → L) :
    R.expand x (scalarRow u) = scalarRow (fun l => atPoint x ⊤ le_top (R.c l) * u (R.side l)) := by
  funext l t
  simp only [expand,scalarRow,Homogeneous.row,atPoint]
  rw [← germ_pull x (U := ⊤) (V := ⊤) le_top t trivial, map_mul, map_mul,
    CommRingCat.hom_comp, RingHom.comp_apply,CommRingCat.inv_hom_apply]

theorem lines (f : X ⟶ S) (a : S ⟶ Spec (.of k)) (g : X ⟶ projectiveSpace k 1)
    (z : Spec (.of L) ⟶ X) (u : Fin 2 → L) (hu : Reads u (z ≫ₘ g))
    (b : Spec (.of L) ⟶ projectiveSpace k n) (e : z ≫ₘ f ≫ₘ a = b ≫ₘ projectiveMap k n)
    (hv : Reads (fun l => atPoint (z ≫ₘ f) ⊤ le_top (R.c l) * u (R.side l)) b) :
    ∃ j : X ⟶ projectiveSpace k n, j ≫ₘ projectiveMap k n = f ≫ₘ a ∧ z ≫ₘ j = b ∧
      Homogeneous.Same (fun i => std j (R.pick i)) (std g) := by
  obtain ⟨j,⟨ej,hj⟩,-⟩ := classify (f ≫ₘ a) (R.sections f (std_regular g)) (R.spans f (std_spans g))
  refine ⟨j,ej,Homogeneous.hom_ext (by rw [Category.assoc,ej,e]) ?_,?_⟩
  · have h := hj.base z
    rw [R.natural,std_read,std_read] at h
    have h' := R.congr (z ≫ₘ f) hu.same
    rw [R.at_field] at h'
    exact h.symm.trans (h'.symm.trans hv.same)
  · intro t
    obtain ⟨v,hv⟩ := hj.symm t
    refine ⟨v,fun i => ?_⟩
    exact (hv (R.pick i)).trans (by rw [R.pick_eq])

end SplitRow

/-- An actual point of a split row detects a change of the two chosen frames. -/
theorem Reads.rescale {v : Fin (n+1) → L} {b : Spec (.of L) ⟶ projectiveSpace k n}
    (h : Reads v b) {c : L} (hc : c ≠ 0) : Reads (fun i => v i / c) b := by
  intro i hi
  obtain ⟨e,hv⟩ := h i hi
  exact ⟨div_ne_zero e hc,fun j => (hv j).trans (div_div_div_cancel_right₀ hc _ _).symm⟩

theorem split_iso [IsIntegral Y] {a : S ⟶ Spec (.of k)} {f : X ⟶ S}
    {g : X ⟶ projectiveSpace k 1} (h : IsPullback f g a (projectiveMap k 1)) [IsProper f]
    (q : Y ⟶ S) [IsSeparated q] (j : X ⟶ Y) (e : j ≫ₘ q = f)
    (η : X) (hj : j η = genericPoint Y) {s : Family Y 1} {l : Line Y}
    (sec : ∀ i, l.IsSection (s i)) (hs : Homogeneous.Same (Homogeneous.read j s) (std g)) :
    IsIso j := by
  have : IsProper (j ≫ₘ q) := e.symm ▸ (inferInstance : IsProper f)
  have := IsProper.of_comp j q
  have surj : Surjective j := by
    constructor
    intro y
    exact (genericPoint_specializes y).mem_closed j.isClosedMap.isClosed_range ⟨η,hj⟩
  have gen : Spans s := by
    intro y
    obtain ⟨z,rfl⟩ := surj.surj y
    obtain ⟨i,hi⟩ := std_spans g z
    obtain ⟨u,hu⟩ := hs z
    refine ⟨i,(isUnit_map_iff (j.stalkMap z).hom _).mp ?_⟩
    change IsUnit (Homogeneous.read j s i z)
    rw [hu]; exact u.isUnit.mul hi
  obtain ⟨r,⟨er,hr⟩,-⟩ := classify (q ≫ₘ a) sec gen
  have w : j ≫ₘ r = g := by
    apply Homogeneous.hom_ext
    · rw [Category.assoc,er,← Category.assoc,e,h.w]
    have hd := hr.base j
    rw [std_read] at hd
    exact hd.symm.trans hs
  let b := h.lift q r er.symm
  have eq : b ≫ₘ f = q := h.lift_fst ..
  have eg : b ≫ₘ g = r := h.lift_snd ..
  have re : j ≫ₘ b = 𝟙 X := h.hom_ext (by rw [Category.assoc,eq,e,Category.id_comp])
    (by rw [Category.assoc,eg,w,Category.id_comp])
  have : IsSeparated (b ≫ₘ f) := by rw [eq]; infer_instance
  have := IsSeparated.of_comp b f
  have : IsClosedImmersion (j ≫ₘ b) := by rw [re]; infer_instance
  have := IsClosedImmersion.of_comp j b
  exact isIso_of_isClosedImmersion_of_surjective j

#print axioms Reads.same
#print axioms SplitRow.lines
#print axioms Reads.rescale
#print axioms split_iso
end H4.LM.Corrected.Pencil.Diagonal
end
