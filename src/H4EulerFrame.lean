import H4A4Smooth

/-! # 局所自明化と射影束上の微分の基底 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 底のエタール座標にファイバーのアフィン座標を付け加える
-/
section
open Hironaka
namespace Affine
abbrev Idx (n : ℕ) := ULift.{0} (Fin n)
abbrev space (m : ℕ) (S : Scheme.{0}) := AffineSpace (Idx m) S
abbrev base (m : ℕ) (S : Scheme.{0}) := (space m S ↘ S)
abbrev x (m : ℕ) (S : Scheme.{0}) (i : Fin m) :=
  AffineSpace.coord (n:=Idx m) S (ULift.up i)

variable (m r : ℕ) (S : Scheme.{0})

def combine : space r (space m S) ⟶ space (m+r) S :=
  AffineSpace.homOfVector (base r (space m S) ≫ₘ base m S) fun i =>
    Fin.append (fun j => (base r (space m S)).appTop (x m S j)) (x r (space m S)) i.down

def separate : space (m+r) S ⟶ space r (space m S) :=
  AffineSpace.homOfVector
    (AffineSpace.homOfVector (base (m+r) S) (fun i : Idx m => x (m+r) S (Fin.castAdd r i.down)))
    fun i => x (m+r) S (Fin.natAdd m i.down)

theorem combine_base : (combine m r S ≫ₘ base (m+r) S) =
    base r (space m S) ≫ₘ base m S := AffineSpace.homOfVector_over ..

theorem combine_left (i : Fin m) :
    (combine m r S).appTop (x (m+r) S (Fin.castAdd r i)) =
    (base r (space m S)).appTop (x m S i) := by
  rw [combine,x,AffineSpace.homOfVector_appTop_coord]
  exact Fin.append_left _ _ _

theorem combine_right (i : Fin r) :
    (combine m r S).appTop (x (m+r) S (Fin.natAdd m i)) = x r (space m S) i := by
  rw [combine,x,AffineSpace.homOfVector_appTop_coord]
  exact Fin.append_right _ _ _

theorem separate_base : (separate m r S ≫ₘ base r (space m S)) =
    AffineSpace.homOfVector (base (m+r) S) (fun i : Idx m => x (m+r) S (Fin.castAdd r i.down)) :=
  AffineSpace.homOfVector_over ..

theorem separate_left (i : Fin m) :
    (separate m r S ≫ₘ base r (space m S)).appTop (x m S i) = x (m+r) S (Fin.castAdd r i) := by
  rw [separate_base,x,AffineSpace.homOfVector_appTop_coord]

theorem separate_right (i : Fin r) :
    (separate m r S).appTop (x r (space m S) i) = x (m+r) S (Fin.natAdd m i) := by
  rw [separate,x,AffineSpace.homOfVector_appTop_coord]

instance : IsIso (combine m r S) := by
  refine ⟨separate m r S,?_,?_⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc,separate_base,Category.id_comp]
      apply AffineSpace.hom_ext
      · rw [Category.assoc,AffineSpace.homOfVector_over,combine_base]
      · rintro ⟨i⟩
        rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
          AffineSpace.homOfVector_appTop_coord,combine_left]
    · rintro ⟨i⟩
      change (combine m r S ≫ₘ separate m r S).appTop (x r (space m S) i) = _
      rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,separate_right,combine_right]
      simp
  · apply AffineSpace.hom_ext
    · rw [Category.assoc,combine_base,← Category.assoc,separate_base,
        AffineSpace.homOfVector_over,Category.id_comp]
    · rintro ⟨i⟩
      change (separate m r S ≫ₘ combine m r S).appTop (x (m+r) S i) = _
      rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
      cases i using Fin.addCases with
      | left i =>
        rw [combine_left,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,separate_left]
        simp
      | right i =>
        rw [combine_right,separate_right]
        simp

variable {X Y : Scheme.{0}}

theorem open_top (U : X.Opens) (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    U.ι.appLE U ⊤ e = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
  congr 1

theorem open_pull (f : Y ⟶ X) {U : X.Opens} {W : Y.Opens}
    (s : W.toScheme ⟶ U.toScheme) (e : (s ≫ₘ U.ι) = (W.ι ≫ₘ f))
    (a : W ≤ f ⁻¹ᵁ U) :
    (U.topIso.inv ≫ₘ s.appTop) = (f.appLE U W a ≫ₘ W.topIso.inv) := by
  have t : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.property
  have w : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := fun z _ => z.property
  rw [← open_top _ t,← open_top _ w,Scheme.Hom.appLE_comp_appLE]
  have h : (⊤ : W.toScheme.Opens) ≤ s ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have r : s.appTop = s.appLE ⊤ ⊤ h := s.app_eq_appLE
  rw [r,Scheme.Hom.appLE_comp_appLE]
  simp only [e]

variable {k : Type} [Field k] {p : X ⟶ Spec (.of k)} {U : X.Opens}
    {m r : ℕ} (G : EtaleChart p U m)
    {f : Y ⟶ X} {W : Y.Opens} (s : W.toScheme ⟶ U.toScheme)
    (e : (s ≫ₘ U.ι) = (W.ι ≫ₘ f)) (z : Fin r → Γ(W.toScheme,⊤))

abbrev lift := AffineSpace.homOfVector s (fun i : Idx r => z i.down)

def product (e : (s ≫ₘ U.ι) = (W.ι ≫ₘ f)) (z : Fin r → Γ(W.toScheme,⊤))
    [IsIso (lift s z)] : EtaleChart (f ≫ₘ p) W (m+r) where
  map := lift s z ≫ₘ AffineSpace.map (Idx r) G.map ≫ₘ combine m r (Spec (.of k))
  comp_struct := by
    change (_ ≫ₘ _ ≫ₘ _) ≫ₘ base (m+r) _ = _
    rw [Category.assoc,Category.assoc,combine_base,← Category.assoc (AffineSpace.map _ _),
      AffineSpace.map_over,Category.assoc,G.comp_struct,← Category.assoc (lift s z),
      AffineSpace.homOfVector_over,← Category.assoc,e,Category.assoc]
  isEtale := by
    have : Etale (AffineSpace.map (Idx r) G.map) :=
      MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n:=Idx r) G.map).flip G.isEtale
    infer_instance

variable [IsIso (lift s z)]

theorem product_right (i : Fin r) :
    (product G s e z).coord (Fin.natAdd m i) = W.topIso.hom (z i) := by
  change W.topIso.hom ((lift s z ≫ₘ AffineSpace.map (Idx r) G.map ≫ₘ
    combine m r (Spec (.of k))).appTop (x (m+r) _ (Fin.natAdd m i))) = _
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,CommRingCat.comp_apply,
    combine_right,x,AffineSpace.map_appTop_coord,lift,AffineSpace.homOfVector_appTop_coord]

theorem product_left (a : W ≤ f ⁻¹ᵁ U) (i : Fin m) :
    (product G s e z).coord (Fin.castAdd r i) = f.appLE U W a (G.coord i) := by
  let P := Spec (.of k)
  have eq : (lift s z ≫ₘ AffineSpace.map (Idx r) G.map ≫ₘ base r (space m P)) = s ≫ₘ G.map := by
    rw [AffineSpace.map_over,← Category.assoc,lift,AffineSpace.homOfVector_over]
  change W.topIso.hom ((lift s z ≫ₘ AffineSpace.map (Idx r) G.map ≫ₘ
    combine m r P).appTop (x (m+r) P (Fin.castAdd r i))) = _
  have w : (lift s z ≫ₘ AffineSpace.map (Idx r) G.map ≫ₘ combine m r P).appTop
      (x (m+r) P (Fin.castAdd r i)) = s.appTop (G.map.appTop (x m P i)) := by
    rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,← eq]
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
    rw [combine_left m r P i]
  rw [w]
  have q : (s.appTop ≫ₘ W.topIso.hom) = (U.topIso.hom ≫ₘ f.appLE U W a) := by
    rw [← cancel_epi U.topIso.inv,← Category.assoc,open_pull f s e a,Category.assoc,Iso.inv_hom_id,
      Category.comp_id,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rw [← CommRingCat.comp_apply,q,CommRingCat.comp_apply]
  rfl

end Affine

end

/- ## 射影束の自明化と底の座標を同じアフィン開に制限する
-/
section
open Hironaka Work.T04.Hyperplane
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {m r : ℕ}

structure Trivialization (p : X ⟶ Spec (.of k)) (f : Y ⟶ X) (l : Line Y) (r : ℕ) where
  U : X.Opens
  affine : IsAffineOpen U
  dim : ℕ
  coordinates : EtaleChart p U dim
  B : Scheme.{0}
  j : B ⟶ Y
  a : B ⟶ projectiveSpace k r
  b : B ⟶ U.toScheme
  along : IsPullback j b f U.ι
  fiber : IsPullback a b (projectiveMap k r) (U.ι ≫ₘ p)
  change : Cycles.Frames.FrameChange ((frames l).pull j)
    ((bundle (𝟙 (projectiveSpace k r))).pull a)

namespace Trivialization

instance (C : Trivialization p f l r) : IsOpenImmersion C.j :=
  MorphismProperty.of_isPullback C.along.flip inferInstance

theorem restrict_etale [Smooth p] {T : Scheme.{0}} (i : T ⟶ X) [IsOpenImmersion i]
    (x : X) (h : x ∈ Set.range i) :
    ∃ (U : X.Opens) (m : ℕ), x ∈ U ∧ IsAffineOpen U ∧ Nonempty (EtaleChart p U m) ∧
      Set.range U.ι ⊆ Set.range i := by
  obtain ⟨V,m,hx,_,⟨c⟩⟩ := exists_etaleChart p x
  have hy : x ∈ V ⊓ i.opensRange := ⟨hx,h⟩
  obtain ⟨U,ha,hu,le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hy
  let t := X.homOfLE (le.trans inf_le_left)
  refine ⟨U,m,hu,ha,⟨⟨t ≫ₘ c.map,?_,?_⟩⟩,?_⟩
  · rw [Category.assoc,c.comp_struct,← Category.assoc]
    exact congrArg (· ≫ₘ p) (X.homOfLE_ι _)
  · have := c.isEtale
    infer_instance
  · rintro _ ⟨z,rfl⟩
    exact (le z.property).2

theorem exists_at [Smooth p] (c : Fiber.Charts p f (frames l) r) (x : X) :
    ∃ C : Trivialization p f l r, x ∈ C.U := by
  obtain ⟨𝒰,h⟩ := c
  obtain ⟨i,z,hz⟩ := 𝒰.exists_eq x
  obtain ⟨U,m,hx,ha,⟨G⟩,le⟩ := restrict_etale (p:=p) (𝒰.f i) x ⟨z,hz⟩
  let u := IsOpenImmersion.lift (𝒰.f i) U.ι le
  have hu : (u ≫ₘ 𝒰.f i) = U.ι := IsOpenImmersion.lift_fac ..
  let t := 𝒰.f i ≫ₘ p
  let a := pullback.fst (projectiveMap k r) (U.ι ≫ₘ p)
  let b := pullback.snd (projectiveMap k r) (U.ι ≫ₘ p)
  have outer : IsPullback a b (projectiveMap k r) (U.ι ≫ₘ p) := .of_hasPullback _ _
  have out : IsPullback a b (projectiveMap k r) (u ≫ₘ t) := by
    unfold t
    rw [← Category.assoc,hu]
    exact outer
  have small := IsPullback.of_hasPullback (projectiveMap k r) t
  obtain ⟨d,ed,top⟩ : ∃ d, (d ≫ₘ pullback.fst (projectiveMap k r) t) = a ∧
      IsPullback d b (pullback.snd (projectiveMap k r) t) u :=
    ⟨_,small.lift_fst _ _ _,out.of_right' small⟩
  obtain ⟨j,sq,⟨chg⟩⟩ := h i
  have pb := top.paste_horiz sq
  rw [hu] at pb
  obtain ⟨e⟩ := Work.T09.Direct.pull_change d chg
  have ep : ((bundle (𝟙 (projectiveSpace k r))).pull (pullback.fst (projectiveMap k r) t)).pull d =
      (bundle (𝟙 (projectiveSpace k r))).pull a := by rw [← ed]; rfl
  rw [ep] at e
  exact ⟨⟨U,ha,m,G,_,d ≫ₘ j,a,b,pb,outer,e⟩,hx⟩

end Trivialization

end

/- ## 射影束の標準開を底の上のアフィン空間として記述する
-/
section
namespace Affine
open H4.LM.Segre
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {U B T : Scheme.{0}} {r : ℕ} (p : U ⟶ Spec (.of k))
    (i : Fin (r+1))

def row : Fin (r+1) → Γ(space r U,⊤) := i.insertNth (α:=fun _ => Γ(space r U,⊤)) 1 (x r U)

def chartMap : space r U ⟶ Spec (.of (RingAt k i)) :=
  make (base r U ≫ₘ p) (row (U:=U) i) (Fin.insertNth_apply_same ..)

theorem chartMap_coord (j : Fin r) :
    coord (chartMap p i) (i.succAbove j) = x r U j := by
  rw [chartMap,coord_make,row,Fin.insertNth_apply_succAbove]

theorem chartSquare : IsPullback (chartMap p i) (base r U) (chart k i ≫ₘ projectiveMap k r) p := by
  have e : (chartMap p i ≫ₘ chart k i ≫ₘ projectiveMap k r) = base r U ≫ₘ p := make_base ..
  refine IsPullback.mk' e ?_ ?_
  · intro T a b h g
    apply AffineSpace.hom_ext g
    rintro ⟨j⟩
    have w := congrArg (fun u => coord u (i.succAbove j)) h
    simpa only [coord_comp,chartMap_coord,x] using w
  · intro T a b h
    let l := AffineSpace.homOfVector b (fun j : Idx r => coord a (i.succAbove j.down))
    have hl : (l ≫ₘ base r U) = b := AffineSpace.homOfVector_over ..
    refine ⟨l,chart_ext ?_ ?_,hl⟩
    · rw [Category.assoc,e,← Category.assoc,hl,h]
    · intro j
      cases j using Fin.succAboveCases i with
      | x => rw [coord_self,coord_self]
      | p j =>
        unfold l
        rw [coord_comp,chartMap_coord,x,AffineSpace.homOfVector_appTop_coord]

variable {p} {a : B ⟶ projectiveSpace k r} {b : B ⟶ U}
    (sq : IsPullback a b (projectiveMap k r) p)

def into (sq : IsPullback a b (projectiveMap k r) p) : space r U ⟶ B :=
  sq.lift (chartMap p i ≫ₘ chart k i) (base r U) (by rw [Category.assoc,(chartSquare p i).w])

theorem into_proj : (into i sq ≫ₘ a) = chartMap p i ≫ₘ chart k i := sq.lift_fst ..
theorem into_base : (into i sq ≫ₘ b) = base r U := sq.lift_snd ..

theorem into_square : IsPullback (chartMap p i) (into i sq) (chart k i) a := by
  have s : IsPullback (chartMap p i) (into i sq ≫ₘ b) (chart k i ≫ₘ projectiveMap k r) p := by
    rw [into_base]
    exact chartSquare p i
  exact (s.flip.of_right (into_proj i sq) sq.flip).flip

instance into_open : IsOpenImmersion (into i sq) :=
  MorphismProperty.of_isPullback (into_square i sq) inferInstance

theorem through (t : T ⟶ B) (q : T ⟶ Spec (.of (RingAt k i))) (e : (q ≫ₘ chart k i) = t ≫ₘ a) :
    ∃ v : T ⟶ space r U, (v ≫ₘ into i sq) = t ∧ (v ≫ₘ chartMap p i) = q := by
  let h := into_square i sq
  exact ⟨h.lift q t e,h.lift_snd ..,h.lift_fst ..⟩
end Affine

end

/- ## 射影束上の底方向とファイバー方向の微分基底
-/
section
open Hironaka Work.T04.Hyperplane
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {m r : ℕ}

namespace Trivialization
open H4.LM.Segre
attribute [local instance] MvPolynomial.gradedAlgebra
variable (C : Trivialization p f l r) (i : Fin (r+1))

abbrev inclusion := Affine.into i C.fiber ≫ₘ C.j
abbrev W : Y.Opens := (C.inclusion i).opensRange
abbrev toAffine := (C.inclusion i).isoOpensRange.inv
abbrev toB := C.toAffine i ≫ₘ Affine.into i C.fiber
abbrev toU := C.toAffine i ≫ₘ Affine.base r C.U.toScheme
abbrev toRing := C.toAffine i ≫ₘ Affine.chartMap (C.U.ι ≫ₘ p) i

theorem toB_j : (C.toB i ≫ₘ C.j) = (C.W i).ι :=
  Scheme.Hom.isoOpensRange_inv_comp (C.inclusion i)

theorem toB_a : (C.toB i ≫ₘ C.a) = C.toRing i ≫ₘ chart k i := by
  unfold toB toRing
  rw [Category.assoc,Affine.into_proj,Category.assoc]

theorem toU_base : (C.toU i ≫ₘ C.U.ι) = (C.W i).ι ≫ₘ f := by
  have h : C.toU i = C.toB i ≫ₘ C.b := by
    unfold toU toB
    rw [Category.assoc,Affine.into_base]
  rw [h,Category.assoc,← C.along.w,← Category.assoc,C.toB_j]

theorem inside : C.W i ≤ f ⁻¹ᵁ C.U := by
  intro y hy
  let z : (C.W i).toScheme := ⟨y,hy⟩
  change ((C.W i).ι ≫ₘ f) z ∈ C.U
  rw [← C.toU_base]
  exact (C.toU i z).property

def z (j : Fin r) : Γ((C.W i).toScheme,⊤) := coord (C.toRing i) (i.succAbove j)

theorem lift_eq : Affine.lift (C.toU i) (C.z i) = C.toAffine i := by
  apply AffineSpace.hom_ext
  · rw [Affine.lift,AffineSpace.homOfVector_over]
  · rintro ⟨j⟩
    rw [Affine.lift,AffineSpace.homOfVector_appTop_coord]
    change coord (C.toRing i) (i.succAbove j) = _
    rw [toRing,coord_comp,Affine.chartMap_coord]

instance iso_lift : IsIso (Affine.lift (C.toU i) (C.z i)) := by
  rw [C.lift_eq]
  infer_instance

theorem isAffine : IsAffineOpen (C.W i) := by
  have : IsAffine C.U.toScheme := C.affine
  exact IsAffine.of_isIso (C.toAffine i)

def etale : EtaleChart (f ≫ₘ p) (C.W i) (C.dim + r) :=
  Affine.product C.coordinates (C.toU i) (C.toU_base i) (C.z i)

def frame : Cotangent.Frame (f ≫ₘ p) (C.dim + r) :=
  Cotangent.of_etale (C.isAffine i) (C.etale i)

theorem left (j : Fin C.dim) :
    (C.frame i).a (Fin.castAdd r j) = f.appLE C.U (C.W i) (C.inside i) (C.coordinates.coord j) :=
  Affine.product_left _ _ _ _ _ j

theorem right (j : Fin r) :
    (C.frame i).a (Fin.natAdd C.dim j) = (C.W i).topIso.hom (C.z i j) :=
  Affine.product_right _ _ _ _ j

theorem point_in_chart (y : Y) (h : f y ∈ C.U) : ∃ i : Fin (r+1), y ∈ C.W i := by
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback C.along y ⟨f y,h⟩ rfl
  obtain ⟨j,hj⟩ := exists_chart C.a t
  obtain ⟨q,hq⟩ := hj
  obtain ⟨v,_,hv⟩ := Scheme.exists_preimage_of_isPullback (Affine.into_square j C.fiber) q t hq
  exact ⟨j,v,by rw [inclusion,Scheme.Hom.comp_apply,hv,ht]⟩

theorem frames_at [Smooth p] (c : Fiber.Charts p f (frames l) r) (y : Y) :
    ∃ (C : Trivialization p f l r) (i : Fin (r+1)), y ∈ (C.frame i).V := by
  obtain ⟨C,hC⟩ := exists_at c (f y)
  obtain ⟨i,hi⟩ := C.point_in_chart y hC
  exact ⟨C,i,hi⟩

end Trivialization

end

end H4.Stacks433.EulerGeometry
