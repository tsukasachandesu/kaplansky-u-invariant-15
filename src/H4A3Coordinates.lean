import H4A3Projective
import H4Work05SpanFlat
import H4FlagFrameCommute

/-! # 斉次座標を使った相対射影空間の普遍性

各茎で同じ単元倍となる座標を同一視する。既約性や被約性は仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line projectiveSpace projectiveMap)
open H4.LM.Bertini (Values)
open H4.LM.Segre H4.Work.T04.Hyperplane
namespace H4.Stacks433.Homogeneous
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1250000

variable {k : Type} [Field k] {n : ℕ} {X Y T : Scheme.{0}}
abbrev Family (X : Scheme.{0}) (n : ℕ) := Fin (n+1) → Values X

def read (f : X ⟶ Y) (s : Family Y n) : Family X n :=
  fun i x => (f.stalkMap x).hom (s i (f x))

theorem read_comp (f : T ⟶ X) (g : X ⟶ Y) (s : Family Y n) :
    read (f ≫ₘ g) s = read f (read g s) := by
  funext i x
  unfold read
  rw [Scheme.Hom.stalkMap_comp]
  rfl

theorem read_id (s : Family X n) : read (𝟙 X) s = s := by
  funext i x
  unfold read
  rw [Scheme.Hom.stalkMap_id]
  rfl

def Spans (s : Family X n) : Prop := ∀ x, ∃ i, IsUnit (s i x)

def Same (s t : Family X n) : Prop :=
  ∀ x : X, ∃ u : (LocalRing x)ˣ, ∀ i, s i x = u.val * t i x

variable {s t v : Family X n}

theorem Same.refl (s : Family X n) : Same s s :=
  fun _ => ⟨1,fun _ => (one_mul _).symm⟩

theorem Same.symm (h : Same s t) : Same t s := by
  intro x
  obtain ⟨u,hu⟩ := h x
  exact ⟨u⁻¹,fun i => by rw [hu,Units.inv_mul_cancel_left]⟩

theorem Same.trans (h : Same s t) (e : Same t v) : Same s v := by
  intro x
  obtain ⟨u,hu⟩ := h x
  obtain ⟨w,hw⟩ := e x
  exact ⟨u*w,fun i => by rw [hu,hw,Units.val_mul,mul_assoc]⟩

theorem Same.base (h : Same s t) (f : T ⟶ X) : Same (read f s) (read f t) := by
  intro x
  obtain ⟨u,hu⟩ := h (f x)
  refine ⟨Units.map (f.stalkMap x).hom u,fun i => ?_⟩
  rw [read,hu,map_mul]
  rfl

theorem Spans.base (h : Spans s) (f : T ⟶ X) : Spans (read f s) := by
  intro x
  obtain ⟨i,hi⟩ := h (f x)
  exact ⟨i,hi.map (f.stalkMap x).hom⟩

theorem Same.unit (h : Same s t) (i : Fin (n+1)) (x : X) :
    IsUnit (s i x) ↔ IsUnit (t i x) := by
  obtain ⟨u,hu⟩ := h x
  rw [hu]
  exact ⟨isUnit_of_mul_isUnit_right,fun h => u.isUnit.mul h⟩

theorem Same.localize (𝒰 : X.OpenCover.{0})
    (h : ∀ i, Same (read (𝒰.f i) s) (read (𝒰.f i) t)) : Same s t := by
  intro x
  obtain ⟨i,y,rfl⟩ := 𝒰.exists_eq x
  obtain ⟨a,e⟩ := h i y
  let r := (𝒰.f i).stalkMap y
  refine ⟨Units.map (inv r).hom a,fun j => ?_⟩
  have w (b : LocalRing (𝒰.f i y)) : (inv r).hom (r.hom b) = b :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id r)) b
  have d : r.hom (s j (𝒰.f i y)) = a.val * r.hom (t j (𝒰.f i y)) := e j
  have z := congrArg (inv r).hom d
  rw [w,map_mul,w] at z
  exact z

def std (f : X ⟶ projectiveSpace k n) : Family X n :=
  fun i => (sectionAt f i).eqn

theorem std_spans (f : X ⟶ projectiveSpace k n) : Spans (std f) := by
  intro x
  obtain ⟨i,h⟩ := exists_chart f x
  exact ⟨i,(nonvanishing f i x).mpr h⟩

theorem std_read (r : T ⟶ X) (f : X ⟶ projectiveSpace k n) :
    read r (std f) = std (r ≫ₘ f) := by
  funext i x
  have hx : r x ∈ chartAt f (r x) := (exists_chart f (r x)).choose_spec
  change (r.stalkMap x).hom (X.presheaf.germ _ _ hx
    (coeff f (i:=idx f (r x)) le_rfl i)) = _
  rw [Scheme.Hom.germ_stalkMap_apply,Work.T05.OnFiber.Compactification.coeff_pull]
  rfl

def row (a : Fin (n+1) → Γ(X,⊤)) : Family X n :=
  fun i x => X.presheaf.germ ⊤ x trivial (a i)

theorem chart_row {j : Fin (n+1)} (a : X ⟶ Spec (.of (RingAt k j))) :
    Same (std (a ≫ₘ chart k j)) (row (coord a)) := by
  let f := a ≫ₘ chart k j
  have c : (⊤ : X.Opens) ≤ patch f j := fun x _ => ⟨a x,rfl⟩
  have e : lift f c = (⊤ : X.Opens).ι ≫ₘ a := by
    apply (cancel_mono (chart k j)).mp
    rw [lift_chart,Category.assoc]
  have ec (i : Fin (n+1)) : coeff f c i = coord a i := by
    rw [coeff,e,coord_comp]
    rw [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_hom,← CommRingCat.comp_apply,← Functor.map_comp]
    exact congrArg (fun z : ⊤ ⟶ (⊤ : X.Opens) => X.presheaf.map z.op (coord a i))
      (Subsingleton.elim _ (𝟙 _)) |>.trans (by simp)
  intro x
  have hx : x ∈ chartAt f x := (exists_chart f x).choose_spec
  have u := (nonvanishing f j x).mpr (c (show x ∈ (⊤ : X.Opens) from trivial))
  refine ⟨u.unit,fun i => ?_⟩
  let d : chartAt f x ≤ patch f (idx f x) := le_rfl
  change X.presheaf.germ _ x hx (coeff f d i) =
    X.presheaf.germ _ x hx (coeff f d j) * X.presheaf.germ ⊤ x trivial (coord a i)
  rw [change f d (le_top.trans c) i,map_mul,at_point f hx c le_top,ec]

theorem hom_ext {f g : X ⟶ projectiveSpace k n}
    (hb : f ≫ₘ projectiveMap k n = g ≫ₘ projectiveMap k n)
    (h : Same (std f) (std g)) : f = g := by
  let U (i : Fin (n+1)) := patch f i
  let 𝒰 := X.openCoverOfIsOpenCover U (by
    apply top_unique
    exact fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (exists_chart f x))
  apply 𝒰.hom_ext
  intro i
  have e : U i ≤ patch g i := fun x hx =>
    (nonvanishing g i x).mp ((h.unit i x).mp ((nonvanishing f i x).mpr hx))
  let a := lift f (show U i ≤ patch f i from le_rfl)
  let b := lift g e
  have ha : a ≫ₘ chart k i = (U i).ι ≫ₘ f := lift_chart ..
  have hg : b ≫ₘ chart k i = (U i).ι ≫ₘ g := lift_chart ..
  change (U i).ι ≫ₘ f = (U i).ι ≫ₘ g
  rw [← ha,← hg]
  apply chart_eq
  · rw [← Category.assoc,← Category.assoc,ha,hg,Category.assoc,Category.assoc,hb]
  have w := h.base (U i).ι
  rw [std_read,std_read,← ha,← hg] at w
  have z := (chart_row a).symm.trans (w.trans (chart_row b))
  intro l
  rw [coord_self,one_mul]
  apply TopCat.Presheaf.section_ext (U i).toScheme.sheaf
  intro x hx
  obtain ⟨u,hu⟩ := z x
  have one := hu i
  simp only [row,coord_self,map_one,mul_one] at one
  have eq := hu l
  rw [← one,one_mul] at eq
  exact eq

#print axioms hom_ext

theorem realize_row (p : X ⟶ Spec (.of k)) (a : Fin (n+1) → Γ(X,⊤))
    {j : Fin (n+1)} (hj : IsUnit (a j)) :
    ∃ f : X ⟶ projectiveSpace k n, f ≫ₘ projectiveMap k n = p ∧ Same (row a) (std f) := by
  let u := hj.unit
  let b := fun i => a i * (u⁻¹).val
  have e : b j = 1 := u.mul_inv
  let g := make p b e
  refine ⟨g ≫ₘ chart k j,by rw [Category.assoc]; exact make_base ..,?_⟩
  apply Same.trans _ (chart_row g).symm
  intro x
  refine ⟨Units.map (X.presheaf.germ ⊤ x trivial).hom u,fun i => ?_⟩
  have ec : coord g i = b i := coord_make .. 
  change X.presheaf.germ ⊤ x trivial (a i) =
    X.presheaf.germ ⊤ x trivial u.val * X.presheaf.germ ⊤ x trivial (coord g i)
  rw [ec,← map_mul,show u.val * b i = a i by
    unfold b; rw [mul_left_comm,Units.mul_inv, mul_one]]

theorem realize_locally (p : X ⟶ Spec (.of k)) {L : Line X}
    (sec : ∀ i, L.IsSection (s i)) (gen : Spans s) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ f : U.toScheme ⟶ projectiveSpace k n,
      f ≫ₘ projectiveMap k n = U.ι ≫ₘ p ∧ Same (read U.ι s) (std f) := by
  choose a ha using fun i => Work.T06.coordinates L (sec i)
  obtain ⟨j,hj⟩ := gen x
  let U := X.basicOpen ((a j).coord x)
  have e : U ≤ L.chart x := X.basicOpen_le _
  have hx : x ∈ U := by
    apply (X.mem_basicOpen _ x (L.mem x)).mpr
    rw [ha]
    exact hj.mul (Units.isUnit _)
  have b : ⊤ ≤ U.ι ⁻¹ᵁ L.chart x := fun y _ => e y.property
  let v : Fin (n+1) → Γ(U.toScheme,⊤) :=
    fun i => U.ι.appLE (L.chart x) ⊤ b ((a i).coord x)
  have hv (i : Fin (n+1)) (y : U.toScheme) :
      row v i y = (U.ι.stalkMap y).hom
        (X.presheaf.germ _ (U.ι y) (e y.property) ((a i).coord x)) := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact U.toScheme.presheaf.germ_res_apply (homOfLE b) y trivial _
  have hu : IsUnit (v j) := by
    apply U.toScheme.toRingedSpace.isUnit_of_isUnit_germ
    intro y _
    change IsUnit (row v j y)
    rw [hv]
    exact ((X.mem_basicOpen _ (U.ι y) (e y.property)).mp y.property).map _
  obtain ⟨f,hf,he⟩ := realize_row (U.ι ≫ₘ p) v hu
  refine ⟨U,hx,f,hf,Same.trans ?_ he⟩
  intro y
  refine ⟨Units.map (U.ι.stalkMap y).hom (L.frame x (U.ι y)),fun i => ?_⟩
  rw [hv,ha]
  change _ = (U.ι.stalkMap y).hom (L.frame x (U.ι y)).val * _
  rw [← map_mul,mul_left_comm,Units.mul_inv,mul_one]
  rfl

/-- 任意のスキーム上で、共通零点のない切断から一意的な射を作る。 -/
theorem classify (p : X ⟶ Spec (.of k)) {L : Line X}
    (sec : ∀ i, L.IsSection (s i)) (gen : Spans s) :
    ∃! f : X ⟶ projectiveSpace k n, f ≫ₘ projectiveMap k n = p ∧ Same s (std f) := by
  choose U hx g hg hs using realize_locally p sec gen
  let 𝒰 := X.openCoverOfIsOpenCover U (by
    apply top_unique
    exact fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩)
  have w (x y : X) :
      pullback.fst ((U x).ι) ((U y).ι) ≫ₘ g x =
      pullback.snd ((U x).ι) ((U y).ι) ≫ₘ g y := by
    apply hom_ext
    · rw [Category.assoc,Category.assoc,hg,hg,pullback.condition_assoc]
    have l := (hs x).base (pullback.fst (U x).ι (U y).ι)
    have r := (hs y).base (pullback.snd (U x).ι (U y).ι)
    rw [← read_comp,pullback.condition,std_read] at l
    rw [← read_comp,std_read] at r
    exact l.symm.trans r
  let f := 𝒰.glueMorphisms g w
  have hf (x : X) : (U x).ι ≫ₘ f = g x := 𝒰.ι_glueMorphisms _ _ x
  have base : f ≫ₘ projectiveMap k n = p := by
    apply 𝒰.hom_ext
    intro x
    change (U x).ι ≫ₘ f ≫ₘ _ = (U x).ι ≫ₘ p
    rw [← Category.assoc,hf,hg]
  have eq : Same s (std f) := by
    apply Same.localize 𝒰
    intro x
    change Same (read (U x).ι s) (read (U x).ι (std f))
    rw [std_read,hf]
    exact hs x
  exact ⟨f,⟨base,eq⟩,fun _ a => hom_ext (a.1.trans base.symm) (a.2.symm.trans eq)⟩

#print axioms classify

end H4.Stacks433.Homogeneous
end
