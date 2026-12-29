import H4ProjectiveCharts
import H4Cycles

/-! # 射影空間からの O(1) の引き戻しと斉次座標の切断 -/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.ProjectiveBaseChange
namespace H4.Work.T04.Hyperplane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {m : ℕ} {X : Scheme.{0}}
  (f : X ⟶ projectiveSpace k m) {i j : Fin (m+1)} {U V : X.Opens}

def patch (i : Fin (m+1)) : X.Opens := f ⁻¹ᵁ (Segre.chart k i).opensRange

theorem exists_chart (x : X) : ∃ i, x ∈ patch f i := by
  obtain ⟨i,u,hu⟩ := (chartOpenCover k m).exists_eq (f x)
  exact ⟨i,u,hu⟩

def lift (h : U ≤ patch f i) : U.toScheme ⟶ Spec (.of (Segre.RingAt k i)) :=
  IsOpenImmersion.lift (Segre.chart k i) (U.ι ≫ f)
    (by rintro _ ⟨x,rfl⟩; exact h x.2)

@[reassoc] theorem lift_chart (h : U ≤ patch f i) :
    lift f h ≫ Segre.chart k i = U.ι ≫ f := IsOpenImmersion.lift_fac ..

def coeff (h : U ≤ patch f i) (l : Fin (m+1)) : Γ(X,U) :=
  U.topIso.hom (Segre.coord (lift f h) l)

@[simp] theorem self (h : U ≤ patch f i) : coeff f h i = 1 := by
  simp [coeff]

theorem change (a : U ≤ patch f i) (b : U ≤ patch f j) (l : Fin (m+1)) :
    coeff f a l = coeff f a j * coeff f b l := by
  unfold coeff
  rw [Segre.transition (lift f a) (lift f b) ((lift_chart f a).trans (lift_chart f b).symm) l,map_mul]

theorem res (h : U ≤ patch f i) (p : V ≤ U) (l : Fin (m+1)) :
    X.presheaf.map (homOfLE p).op (coeff f h l) = coeff f (p.trans h) l := by
  have e : lift f (p.trans h) = X.homOfLE p ≫ lift f h := by
    apply (cancel_mono (Segre.chart k i)).mp
    rw [lift_chart,Category.assoc,lift_chart,← Category.assoc,Scheme.homOfLE_ι]
  unfold coeff
  rw [e,Segre.coord_comp,Scheme.homOfLE_appTop,Scheme.Opens.topIso_hom,Scheme.Opens.topIso_hom]
  rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,← Functor.map_comp,← Functor.map_comp]
  congr 2

theorem basic (h : U ≤ patch f i) (l : Fin (m+1)) :
    X.basicOpen (coeff f h l) = U ⊓ patch f l := by
  have b := Segre.chart_preimage (lift f h) l
  rw [lift_chart,Scheme.Hom.comp_preimage] at b
  rw [← U.ι_image_basicOpen_topIso_inv,coeff]
  simp only [← CommRingCat.comp_apply,Iso.hom_inv_id,CommRingCat.id_apply,← b]
  ext x
  change (∃ y : U, f y.val ∈ (Segre.chart k l).opensRange ∧ y.val = x) ↔ x ∈ U ∧ x ∈ patch f l
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩
  · rintro ⟨hx,hy⟩; exact ⟨⟨x,hx⟩,hy,rfl⟩


theorem at_point {x : X} (hx : x ∈ V) (a : U ≤ patch f i) (p : V ≤ U) (l : Fin (m+1)) :
    X.presheaf.germ V x hx (coeff f (p.trans a) l) =
      X.presheaf.germ U x (p hx) (coeff f a l) := by
  rw [← res]
  exact X.presheaf.germ_res_apply (homOfLE p) x hx _

def idx (x : X) := (exists_chart f x).choose
abbrev chartAt (x : X) := patch f (idx f x)

def unit (x y : X) : Γ(X,chartAt f x ⊓ chartAt f y)ˣ := by
  let a : chartAt f x ⊓ chartAt f y ≤ patch f (idx f x) := inf_le_left
  let b : chartAt f x ⊓ chartAt f y ≤ patch f (idx f y) := inf_le_right
  exact ⟨coeff f a (idx f y),coeff f b (idx f x),
    (change f a b _).symm.trans (self f a),(change f b a _).symm.trans (self f b)⟩

theorem coord_change (x y z : X) (hx : z ∈ chartAt f x) (hy : z ∈ chartAt f y) (l : Fin (m+1)) :
    X.presheaf.germ (chartAt f x) z hx (coeff f (i:=idx f x) le_rfl l) =
      X.presheaf.germ (chartAt f x ⊓ chartAt f y) z ⟨hx,hy⟩ (unit f x y).val *
      X.presheaf.germ (chartAt f y) z hy (coeff f (i:=idx f y) le_rfl l) := by
  let a : chartAt f x ⊓ chartAt f y ≤ patch f (idx f x) := inf_le_left
  let b : chartAt f x ⊓ chartAt f y ≤ patch f (idx f y) := inf_le_right
  have h : z ∈ chartAt f x ⊓ chartAt f y := ⟨hx,hy⟩
  rw [← at_point f h le_rfl a,← at_point f h le_rfl b,change f a b l,map_mul]
  rfl

def bundle : H4.Generic.Cycles.Frames X where
  U := chartAt f
  mem x := (exists_chart f x).choose_spec
  transition := unit f
  cocycle x y w z hx hy hw := by
    let a : chartAt f x ⊓ chartAt f w ≤ patch f (idx f x) := inf_le_left
    let b : chartAt f y ⊓ chartAt f w ≤ patch f (idx f y) := inf_le_left
    refine Eq.trans (congrArg (_ * ·) (at_point f (show z ∈ chartAt f y ⊓ chartAt f w from
      ⟨hy,hw⟩) le_rfl b (idx f w))) ?_
    exact (coord_change f x y z hx hy (idx f w)).symm.trans
      (at_point f (show z ∈ chartAt f x ⊓ chartAt f w from ⟨hx,hw⟩) le_rfl a _).symm

def sectionAt (l : Fin (m+1)) : (bundle f).Section where
  coord x := coeff f (i:=idx f x) le_rfl l
  change x y z hx hy := coord_change f x y z hx hy l

theorem nonvanishing (l : Fin (m+1)) (x : X) :
    IsUnit ((sectionAt f l).eqn x) ↔ x ∈ patch f l := by
  have h : x ∈ patch f (idx f x) := (exists_chart f x).choose_spec
  change IsUnit (X.presheaf.germ (chartAt f x) x h (coeff f (i:=idx f x) le_rfl l)) ↔ _
  refine Iff.trans (X.mem_basicOpen (coeff f (i:=idx f x) le_rfl l) x h).symm ?_
  rw [basic]
  exact and_iff_right h

#print axioms bundle
#print axioms nonvanishing
end H4.Work.T04.Hyperplane
end
