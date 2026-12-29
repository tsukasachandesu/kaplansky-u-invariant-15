import H4A4Line

/-! # 局所模型の商を全空間に降ろす -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

open H4.LM (GermAt)
open scoped Classical
namespace Raw
variable {g : Y ⟶ X} {r : Z ⟶ X} {L : Line Y} (a : Direction p g L)

theorem regular_chart (x y : Y) (hy : y ∈ L.chart x) :
    (ofDirection a).Regular (L.frame x) y := by
  intro i hi
  have h : GermAt y (fun z => (ofDirection a).value i z * ((L.frame y z)⁻¹).val) := by
    rcases i with _|⟨O,f⟩
    · exact a.regular y
    obtain ⟨V,hv,e,b,hb⟩ := a.localForm O f y hi
    refine ⟨V,hv,b,fun z hz => ?_⟩
    dsimp only
    rw [eval _ f z (e hz)]
    exact hb z hz
  have e := h.mul (L.regular y x y (L.mem y) hy).1
  simp only [Pi.div_apply,div_eq_mul_inv,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left] at e
  exact e

theorem extend_units (u : Y ⟶ Z) [IsOpenImmersion u] (s : H4.LM.Frames Y) :
    ∃ t : H4.LM.Frames Z, ∀ y, Units.map (u.stalkMap y).hom.toMonoidHom (t (u y)) = s y := by
  have atPoint (z : Z) : ∃ l : (LocalRing z)ˣ, ∀ y (h : u y = z),
      Units.map (u.stalkMap y).hom.toMonoidHom (h.symm ▸ l) = s y := by
    by_cases hz : z ∈ Set.range u
    · obtain ⟨x,rfl⟩ := hz
      refine ⟨Units.map (inv (u.stalkMap x)).hom.toMonoidHom (s x),fun y h => ?_⟩
      have hy : y = x := u.injective h
      subst y
      apply Units.ext
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id (u.stalkMap x)))
        (s x).val
    exact ⟨1,fun y h => (hz ⟨y,h⟩).elim⟩
  choose t ht using atPoint
  exact ⟨t,fun y => ht _ y rfl⟩

theorem regular_image (u : Y ⟶ Z) [IsOpenImmersion u] (w : u ≫ₘ r = g)
    {b : Raw p r} (h : ∀ y, (ofDirection a).Match b u y) (x : Y) :
    ∃ V : Z.Opens, u x ∈ V ∧ ∃ t : H4.LM.Frames Z, ∀ z ∈ V, b.Regular t z := by
  subst g
  choose c hc using h
  obtain ⟨t,ht⟩ := extend_units u (fun y => (c y)⁻¹ * L.frame x y)
  refine ⟨u ''ᵁ L.chart x,⟨x,L.mem x,rfl⟩,t,?_⟩
  rintro _ ⟨y,hy,rfl⟩ i hi
  apply germ_descend u
  have reg := regular_chart a x y hy i hi
  apply germ_congr reg ⊤ trivial
  intro z _
  have e : (u.stalkMap z).hom ((t (u z))⁻¹).val =
      ((L.frame x z)⁻¹ * c z).val := by
    change (Units.map (u.stalkMap z).hom.toMonoidHom (t (u z))⁻¹).val = _
    rw [map_inv,ht,mul_inv_rev,inv_inv]
  dsimp only
  rw [map_mul,e,hc,Units.val_mul]
  ring

theorem spanning_image (u : Y ⟶ Z) (w : u ≫ₘ r = g) {b : Raw p r}
    (x : Y) (h : (ofDirection a).Match b u x) :
    ∃ i, r (u x) ∈ domain i ∧ IsUnit (b.value i (u x)) := by
  subst g
  obtain ⟨c,hc⟩ := h
  have gen : ∃ i, r (u x) ∈ domain i ∧ IsUnit ((ofDirection a).value i x) := by
    rcases a.onto x with h|⟨O,f,hx,hf⟩
    · exact ⟨none,trivial,h⟩
    · exact ⟨some ⟨O,f⟩,hx,by rw [eval _ f x hx]; exact hf⟩
  obtain ⟨i,hi,h⟩ := gen
  rw [hc] at h
  exact ⟨i,hi,(isUnit_map_iff (u.stalkMap x).hom _).mp (isUnit_of_mul_isUnit_right h)⟩

theorem fits {M : Line Z} {b : Direction p r M} {u : Y ⟶ Z}
    (h : ∀ y, (ofDirection a).Match (ofDirection b) u y) : Fits a b u := by
  intro y
  obtain ⟨c,hc⟩ := h y
  refine ⟨c,hc none,fun O f hy hu => ?_⟩
  have e := hc (some ⟨O,f⟩)
  rw [eval _ f y hy,eval _ f _ hu] at e
  exact e
end Raw

namespace Atlas
variable {q : P ⟶ Spec (.of k)} {i : P ⟶ X} {𝒰 : P.OpenCover.{0}}
    [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀] (A : Atlas p q i 𝒰 n)

theorem covers (z : A.total) : ∃ a, ∃ x : (A.piece a).space, A.chart a x = z :=
  A.glue.cover.exists_eq z

theorem quotient : ∃ L : Line A.total, ∃ b : Direction p A.base L,
    ∀ a, Fits (A.piece a).d b (A.chart a) := by
  obtain ⟨d,hd⟩ := A.raw_exists
  have gen : d.Spanning := by
    intro z
    obtain ⟨a,x,rfl⟩ := A.covers z
    exact Raw.spanning_image _ _ (A.chart_base a) x (hd a x)
  have reg (z : A.total) : ∃ V : A.total.Opens, z ∈ V ∧ ∃ t : H4.LM.Frames A.total,
      ∀ x ∈ V, d.Regular t x := by
    obtain ⟨a,x,rfl⟩ := A.covers z
    exact Raw.regular_image _ _ (A.chart_base a) (hd a) x
  obtain ⟨L,b,rfl⟩ := d.to_direction gen reg
  exact ⟨L,b,fun a => Raw.fits _ (hd a)⟩

end Atlas
#print axioms Atlas.quotient

end H4.Stacks433.Cotangent
end
