import H4Work06ToddSquare

/-!
# ファイバー積の接方向を局所環の無限小肥厚で記述する

二重数環を含む任意の冪零核の全射を許す。W 側の変形を与えると B 側の
変形を選べる。両方の変形が P 上で一致すれば積の変形は一意に定まる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM
open IsLocalRing
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {R A : CommRingCat.{0}} (u : R ⟶ A)
    (onto : Function.Surjective u.hom) (nil : IsNilpotent (RingHom.ker u.hom))

include onto nil in
private theorem lift_ring {C D : CommRingCat.{0}} (φ : C ⟶ D) (smooth : φ.hom.FormallySmooth)
    (a : D ⟶ A) (b : C ⟶ R) (eq : (φ ≫ a) = (b ≫ u)) :
    ∃ s : D ⟶ R, (s ≫ u) = a ∧ (φ ≫ s) = b := by
  let := φ.hom.toAlgebra
  let := b.hom.toAlgebra
  let := (b ≫ u).hom.toAlgebra
  have : Algebra.FormallySmooth C D := smooth
  let ρ : R →ₐ[C] A := ⟨u.hom,fun _ => rfl⟩
  let t : D →ₐ[C] A := ⟨a.hom,fun x => congrArg (fun h : C ⟶ A => h.hom x) eq⟩
  let s := Algebra.FormallySmooth.liftOfSurjective t ρ onto nil
  refine ⟨CommRingCat.ofHom s.toRingHom,?_,?_⟩
  · ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply t ρ onto nil x
  · ext x
    exact s.commutes x

variable [IsLocalRing R] [IsLocalRing A]

include onto nil in
theorem lift_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    (x : Spec A ⟶ X) (y : Spec R ⟶ Y) (e : (x ≫ f) = (Spec.map u ≫ y)) :
    ∃ w : Spec R ⟶ X, (Spec.map u ≫ w) = x ∧ (w ≫ f) = y := by
  have : IsLocalHom u.hom := IsLocalHom.of_surjective _ onto
  let t := x (closedPoint A)
  have eq : y (closedPoint R) = f t := by
    have h := congrArg (fun g : Spec A ⟶ Y => g (closedPoint A)) e
    simpa only [Scheme.Hom.comp_apply,Spec_closedPoint] using h.symm
  let a : X.presheaf.stalk t ⟶ A := Scheme.stalkClosedPointTo x
  have ea : (Spec.map a ≫ X.fromSpecStalk t) = x := Scheme.Spec_stalkClosedPointTo_fromSpecStalk x
  obtain ⟨b,eb⟩ : ∃ b : Y.presheaf.stalk (f t) ⟶ R, (Spec.map b ≫ Y.fromSpecStalk _) = y := by
    rw [← eq]
    exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk y⟩
  have h : (f.stalkMap t ≫ a) = (b ≫ u) := by
    apply Spec.map_inj.mp
    apply (cancel_mono (Y.fromSpecStalk (f t))).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc,ea,eb,e]
  have hs : (f.stalkMap t).hom.FormallySmooth :=
    Scheme.Hom.mem_smoothLocus.mp (by rw [f.smoothLocus_eq_top]; trivial)
  obtain ⟨s,sa,sb⟩ := lift_ring u onto nil _ hs a b h
  refine ⟨Spec.map s ≫ X.fromSpecStalk t,?_,?_⟩
  · rw [← Category.assoc,← Spec.map_comp,sa,ea]
  · rw [Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc,← Spec.map_comp,sb,eb]

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (B W : Source p) [Smooth B.f]

include onto nil in
theorem tangent_square (z : Spec A ⟶ pullback W.f B.f)
    (v : Spec R ⟶ W.Y) (hv : (Spec.map u ≫ v) = (z ≫ pullback.fst W.f B.f)) :
    (∃ w : Spec R ⟶ B.Y, (Spec.map u ≫ w) = (z ≫ pullback.snd W.f B.f) ∧
       (w ≫ B.f) = (v ≫ W.f)) ∧
    ∀ w : Spec R ⟶ B.Y, (Spec.map u ≫ w) = (z ≫ pullback.snd W.f B.f) →
      (w ≫ B.f) = (v ≫ W.f) →
      ∃! l : Spec R ⟶ pullback W.f B.f, (Spec.map u ≫ l) = z ∧
        (l ≫ pullback.fst W.f B.f) = v ∧ (l ≫ pullback.snd W.f B.f) = w := by
  constructor
  · apply lift_smooth u onto nil B.f
    rw [Category.assoc,← pullback.condition,← Category.assoc,← hv,Category.assoc]
  · intro w hw e
    refine ⟨pullback.lift v w e.symm,⟨?_,pullback.lift_fst ..,pullback.lift_snd ..⟩,?_⟩
    · apply pullback.hom_ext <;> simp [hv,hw]
    · rintro l ⟨_,hl,hr⟩
      apply pullback.hom_ext <;> simp [hl,hr]

#print axioms lift_smooth
#print axioms tangent_square
end H4.Work.T06
end
