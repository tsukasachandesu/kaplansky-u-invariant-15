import H4EulerSpreadImage

/-! # 拡大体上の余接商の像とパラメータの零点 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka H4.Stacks433.Cotangent H4.Stacks433.Cotangent.ClosedLift
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    {d : Y ⟶ X} [IsPreimmersion d] [Flat d]
    {s : P ⟶ Spec (.of k)} {t : V ⟶ Spec (.of K)} {i : P ⟶ X} {e : V ⟶ Y} {j : V ⟶ P}
open scoped Classical
variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Image A B d j)

theorem represents_over (A : Projectivization p s i) {g : T ⟶ X} {L : Line T}
    (a : Direction p g L) (f : T ⟶ P) (h : f ≫ₘ i = g) :
    ∃! u : T ⟶ A.space.Y, u ≫ₘ A.space.f = f ∧ Fits a A.quotient u := by
  subst g
  exact A.universal T f L a

theorem relative_values {g : T ⟶ Y} {L : Line T}
    (a : Direction p (g ≫ₘ d) L) (v : Direction q g L)
    (sc : v.scalar = a.scalar)
    (h : ∀ z (x : LocalRing (g z)), value (a.d z) (back d (g z) x) = value (v.d z) x) :
    ∀ l : Test X, (Raw.ofDirection a).value l = (Raw.ofDirection v).value (liftTest d l) := by
  rintro (_|⟨U,f⟩)
  · exact sc.symm
  funext z
  by_cases hz : d (g z) ∈ U
  · rw [liftTest,Raw.eval (g:=g ≫ₘ d) _ f z hz,Raw.eval (Raw.ofDirection v) (d.app U f) z hz]
    exact eval_base d h U f z hz
  have h₁ : (g ≫ₘ d) z ∉ U := hz
  have h₂ : g z ∉ d ⁻¹ᵁ U := hz
  simp only [liftTest,Raw.value,dif_neg h₁,dif_neg h₂]

omit [IsPreimmersion d] [Flat d] in
theorem total_matches {f : T ⟶ V} {L : Line T}
    (a : Direction p ((f ≫ₘ e) ≫ₘ d) L) (v : Direction q (f ≫ₘ e) L)
    (hv : ∀ l : Test X, (Raw.ofDirection a).value l = (Raw.ofDirection v).value (liftTest d l))
    {u : T ⟶ B.space.Y} (hu : u ≫ₘ B.space.f = f) (hv' : Fits v B.quotient u) :
    Fits a A.quotient (u ≫ₘ C.r) := by
  apply Raw.fits
  intro z
  obtain ⟨l,hl⟩ := Raw.from_fits (show u ≫ₘ B.space.f ≫ₘ e = f ≫ₘ e by rw [← Category.assoc,hu]) hv' z
  obtain ⟨m,hm⟩ := C.coords (u z)
  refine ⟨l * Units.map (u.stalkMap z).hom.toMonoidHom m,fun test => ?_⟩
  rw [hv,hl,hm,map_mul,Units.val_mul,mul_assoc,Scheme.Hom.stalkMap_comp]
  rfl

variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (b : Parameters k φ ι)
include base in
theorem Image.factor (f : T ⟶ V) {L : Line T}
    (a : Direction p ((f ≫ₘ e) ≫ₘ d) L)
    (h : ∀ z l, onField d q (a.d z) (b.val l) = 0)
    (r : T ⟶ A.space.Y) (hr : r ≫ₘ A.space.f = f ≫ₘ j) (ha : Fits a A.quotient r) :
    ∃ u : T ⟶ B.space.Y, u ≫ₘ B.space.f = f ∧ u ≫ₘ C.r = r := by
  obtain ⟨v,sc,hv⟩ := descend_direction d base b a h
  obtain ⟨u,⟨hu,hv'⟩,_⟩ := B.universal _ _ _ v
  have H := total_matches C a v (relative_values a v sc hv) hu hv'
  have eq : (f ≫ₘ j) ≫ₘ i = (f ≫ₘ e) ≫ₘ d := by rw [Category.assoc,Category.assoc,C.comm]
  refine ⟨u,hu,(represents_over A a _ eq).unique ⟨?_,H⟩ ⟨hr,ha⟩⟩
  rw [Category.assoc,C.proj,← Category.assoc,hu]

#print axioms Image.factor


theorem field_test (d : Y ⟶ X) [IsPreimmersion d] [Flat d]
    (q : Y ⟶ Spec (.of K)) (y : Y) (c : K) :
    ∃ l : Test X,
      (∀ {Z : Scheme.{0}} {g : Z ⟶ Y} {L : Line Z} (v : Direction p (g ≫ₘ d) L)
        (z : Z), g z = y → (Raw.ofDirection v).value l z = onField d q (v.d z) c) ∧
      (∀ {Z : Scheme.{0}} {g : Z ⟶ Y} {L : Line Z} (v : Direction q g L)
        (z : Z), g z = y → (Raw.ofDirection v).value (liftTest d l) z = 0) := by
  obtain ⟨U,hU,a,h⟩ := X.presheaf.exists_germ_eq (back d y (stalkAlgebraMap K q y c))
  refine ⟨some ⟨U,a⟩,?_,?_⟩
  · intro Z g L v z hz
    subst y
    rw [Raw.eval (Raw.ofDirection v) a z hU]
    change value (v.d z) (X.presheaf.germ U (d (g z)) hU a) = _
    rw [h]
    rfl
  intro Z g L v z hz
  subst y
  rw [liftTest,Raw.eval (Raw.ofDirection v) (d.app U a) z hU]
  change value (v.d z) (Y.presheaf.germ (d ⁻¹ᵁ U) (g z) hU (d.app U a)) = 0
  rw [← d.germ_stalkMap_apply U (g z) hU a,h,map_back,relative_const]

theorem Image.field_zero (f : T ⟶ V) {L : Line T}
    (a : Direction p ((f ≫ₘ e) ≫ₘ d) L) (u : T ⟶ B.space.Y)
    (hu : u ≫ₘ B.space.f = f) (ha : Fits a A.quotient (u ≫ₘ C.r)) (z : T) (c : K) :
    onField d q (a.d z) c = 0 := by
  obtain ⟨l,h₁,h₂⟩ := field_test (p:=p) d q ((f ≫ₘ e) z) c
  have h : (u ≫ₘ C.r) ≫ₘ A.space.f ≫ₘ i = (f ≫ₘ e) ≫ₘ d := by
    rw [← Category.assoc,Category.assoc u C.r,C.proj,← Category.assoc u,hu,
        Category.assoc,Category.assoc,C.comm]
  obtain ⟨m,hm⟩ := Raw.from_fits h ha z
  obtain ⟨a₀,ha₀⟩ := C.coords (u z)
  have eq : (B.space.f ≫ₘ e) (u z) = (f ≫ₘ e) z :=
    congrArg (fun f : T ⟶ V => e (f z)) hu
  have hz := h₂ B.quotient _ eq
  rw [ha₀,Units.mul_right_eq_zero] at hz
  rw [← h₁ a z rfl,hm,Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
  change m.val * u.stalkMap z (C.r.stalkMap (u z) _) = 0
  exact (congrArg (fun x => m.val * u.stalkMap z x) hz).trans (by rw [map_zero,mul_zero])

#print axioms Image.field_zero

end H4.Stacks433.EulerGeometry.Spread
end
