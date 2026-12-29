import H4A7Target

/-! # A7　エタール射に沿う微分基底と Segre 作用の一致 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Hironaka
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
open H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A7
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k]

section
variable {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)} {U : X.Opens} {n : ℕ}
    (f : Y ⟶ X) [Etale f]

private def pullChart (c : EtaleChart p U n) : EtaleChart (f ≫ₘ p) (f ⁻¹ᵁ U) n where
  map := morphismRestrict f U ≫ₘ c.map
  comp_struct := by
    rw [Category.assoc,c.comp_struct,← Category.assoc,morphismRestrict_ι,Category.assoc]
  isEtale := by
    have : Etale c.map := c.isEtale
    have : Etale (morphismRestrict f U) := by infer_instance
    infer_instance

private theorem pull_coord (c : EtaleChart p U n) (j : Fin n) :
    (pullChart f c).coord j = f.app U (c.coord j) := by
  have top : U.topIso.hom ≫ₘ f.app U = (f ∣_ U).appTop ≫ₘ (f ⁻¹ᵁ U).topIso.hom := by
    rw [Scheme.Opens.topIso_hom,Scheme.Opens.topIso_hom,morphismRestrict_appTop,
      Category.assoc,← Functor.map_comp]
    rw [f.naturality]
    congr 2
  rw [EtaleChart.coord_def,EtaleChart.coord_def,pullChart,
    Scheme.Hom.comp_appTop,CommRingCat.comp_apply,← CommRingCat.comp_apply,← top]
  rfl

theorem etale_cover [Smooth p] {q : Y ⟶ Spec (.of k)} (e : f ≫ₘ p = q) :
    MatchedCover p q f := by
  subst q
  intro y
  obtain ⟨V,m,hx,hu,⟨c⟩⟩ := exists_etaleChart p (f y)
  have hy : y ∈ f ⁻¹ᵁ V := hx
  obtain ⟨W,hw,hy',a⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hy
  refine ⟨m,⟨of_etale hu c,of_etale hw ((pullChart f c).restrict a),a,?_⟩,hy'⟩
  intro j
  change ((pullChart f c).restrict a).coord j = f.appLE V W a (c.coord j)
  rw [EtaleChart.coord_restrict,pull_coord]
  rfl

theorem etale_height [Smooth p] [IsIntegral X] [IsIntegral Y]
    {q : Y ⟶ Spec (.of k)} [Smooth q] (e : f ≫ₘ p = q) :
    (Order.height (genericPoint Y)).toNat = (Order.height (genericPoint X)).toNat := by
  let y := genericPoint Y
  obtain ⟨m,c,hy⟩ := etale_cover f e y
  obtain ⟨a,ha⟩ := covered q y
  obtain ⟨b,hb⟩ := covered p (f y)
  exact (a.rank_eq c.G y ha hy).trans (c.F.rank_eq b (f y) (c.sub hy) hb)

end

variable [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

omit [IsIntegral P] in
theorem etale_source {W Y : Source p} (g : Y.Y ⟶ W.Y) [IsProper g] [Etale g]
    (e : g ≫ₘ W.f = Y.f) : movedSource M g e = A5.sourceMoment M Y := by
  have h : g ≫ₘ (W.f ≫ₘ p) = Y.f ≫ₘ p := by rw [← Category.assoc,e]
  have base : g ≫ₘ (W.f ≫ₘ p) = (Y.f ≫ₘ p) ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    change _ = _ ≫ₘ Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id,Category.comp_id,h]
  obtain ⟨c⟩ := compare_models (j:=g) (M W).1 (M Y).1 base (by simp) (etale_cover g h)
  have dim : Y.dim = W.dim := etale_height g h
  funext d
  rw [movedSource,← dim]
  exact compare_moved g e _ _ c _

theorem etale_target (W : Source p) [Etale W.f] :
    A5.sourceMoment M W = targetMoment M W := by
  have base : W.f ≫ₘ p = (W.f ≫ₘ p) ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    change _ = _ ≫ₘ Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id,Category.comp_id]
  obtain ⟨c⟩ := compare_models (j:=𝟙 W.Y) (M W).2 (M W).1 base (by simp) (etale_cover W.f rfl)
  have dim : W.dim = (Order.height (genericPoint P)).toNat := etale_height (p:=p) W.f rfl
  funext d
  have eq := compare_moved (Y:=W) (W:=W) (𝟙 W.Y) (Category.id_comp _) _ _ c (W.dim+d)
  rw [target_moved] at eq
  rw [dim] at eq
  change baseMoment (M W).1.space projections (M W).1.hyperplane (W.dim+d) = _
  rw [dim]
  exact eq.symm

#print axioms etale_source
#print axioms etale_target
end H4.Stacks433.A7
end
