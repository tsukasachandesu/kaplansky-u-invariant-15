import H4EulerSections

/-! # 同じファイバーに属する二点を結ぶ直線 -/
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

/- ## 体に値を取る点での切断の値
-/
section
open H4.LM.Bertini Homogeneous
variable {K : Type} [Field K] {T Y Z : Scheme.{0}}

abbrev S (K : Type) [Field K] := Spec (CommRingCat.of K)
abbrev pt (K : Type) [Field K] : S K := default

def constAt (g : T ⟶ S K) (t : T) : K →+* LocalRing t :=
  (T.presheaf.germ ⊤ t trivial).hom.comp (Segre.read g)

def constant (g : T ⟶ S K) (a : K) : Values T := globalValue (Segre.read g a)

theorem constant_apply (g : T ⟶ S K) (a : K) (t : T) :
    constant g a t = constAt g t a := rfl

theorem constant_pull (f : Z ⟶ T) (g : T ⟶ S K) (a : K) :
    read f (constant g a) = constant (f ≫ₘ g) a := by
  funext t
  rw [constant,constant,read_global,Segre.read_comp]

theorem constAt_bijective (K : Type) [Field K] :
    Function.Bijective (constAt (𝟙 (S K)) (pt K)) := by
  refine ⟨(constAt (𝟙 (S K)) (pt K)).injective,?_⟩
  intro a
  obtain ⟨U,h,b,e⟩ := (S K).presheaf.exists_germ_eq a
  have he : U = ⊤ := top_unique fun t _ => by rw [Subsingleton.elim t (pt K)]; exact h
  subst U
  obtain ⟨c,hc⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2 b
  have e' : Segre.read (𝟙 (S K)) c = b := by
    unfold Segre.read
    rw [Scheme.Hom.id_appTop,Category.comp_id]
    exact hc
  exact ⟨c,by rw [constAt,RingHom.comp_apply,e',e]⟩

def fieldIso (K : Type) [Field K] : K ≃+* LocalRing (pt K) :=
  RingEquiv.ofBijective _ (constAt_bijective K)

def atPoint (u : S K ⟶ Y) : Values Y →+* K :=
  (fieldIso K).symm.toRingHom.comp ((u.stalkMap (pt K)).hom.comp (Pi.evalRingHom _ (u (pt K))))

theorem point_value (u : S K ⟶ Y) (a : Values Y) :
    fieldIso K (atPoint u a) = read u a (pt K) :=
  (fieldIso K).apply_symm_apply _

theorem point_unit (u : S K ⟶ Y) (a : Values Y) :
    atPoint u a ≠ 0 ↔ IsUnit (a (u (pt K))) := by
  rw [← read_unit u a (pt K),spec_field_unit,← point_value]
  exact (map_ne_zero_iff _ (fieldIso K).injective).symm

theorem point_comp (u : S K ⟶ T) (v : T ⟶ Y) (a : Values Y) :
    atPoint u (read v a) = atPoint (u ≫ₘ v) a := by
  apply (fieldIso K).injective
  rw [point_value,point_value,read_comp]
  rfl

theorem point_constant {u : S K ⟶ Y} {g : Y ⟶ S K} (h : (u ≫ₘ g) = 𝟙 (S K)) (a : K) :
    atPoint u (constant g a) = a := by
  apply (fieldIso K).injective
  rw [point_value,constant_pull,h]
  rfl

theorem point_same {n : ℕ} (u : S K ⟶ Y) (v : S K ⟶ Z)
    (a : Family Y n) (b : Family Z n) (c : K) (hc : c ≠ 0)
    (e : ∀ i, atPoint u (a i) = c * atPoint v (b i)) :
    Same (Homogeneous.read u a) (Homogeneous.read v b) := by
  intro z
  rw [Subsingleton.elim z (pt K)]
  refine ⟨Units.map (fieldIso K).toMonoidHom (Units.mk0 c hc),fun i => ?_⟩
  have h := congrArg (fieldIso K) (e i)
  rw [point_value,map_mul,point_value] at h
  exact h

theorem point_of_same {n : ℕ} (u : S K ⟶ Y) (v : S K ⟶ Z)
    (a : Family Y n) (b : Family Z n)
    (e : Same (Homogeneous.read u a) (Homogeneous.read v b)) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, atPoint u (a i) = c * atPoint v (b i) := by
  obtain ⟨c,hc⟩ := e (pt K)
  refine ⟨(fieldIso K).symm c.val,c.isUnit.map (fieldIso K).symm |>.ne_zero,fun i => ?_⟩
  apply (fieldIso K).injective
  rw [point_value,map_mul,RingEquiv.apply_symm_apply,point_value]
  exact hc i

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {r : ℕ}
namespace Trivialization
variable (C : Trivialization p f l r)

theorem point_spans (a : S K ⟶ Y) (h : f (a (pt K)) ∈ C.U) :
    ∃ i, atPoint a (C.row i) ≠ 0 := by
  obtain ⟨i,hi⟩ := C.point_in_chart (a (pt K)) h
  exact ⟨i,(point_unit _ _).2 (C.row_pivot i hi).1⟩

theorem same_point {a b : S K ⟶ Y} (e : (a ≫ₘ f) = b ≫ₘ f)
    (ha : f (a (pt K)) ∈ C.U) (c : K) (hc : c ≠ 0)
    (h : ∀ i, atPoint a (C.row i) = c * atPoint b (C.row i)) : a = b :=
  C.eq_of_row e (fun t => by rw [Subsingleton.elim t (pt K)]; exact ha)
    (point_same _ _ _ _ c hc h)

theorem independent {a b : S K ⟶ Y} (e : (a ≫ₘ f) = b ≫ₘ f)
    (ha : f (a (pt K)) ∈ C.U) (ne : a ≠ b) :
    ∃ i j, atPoint a (C.row i) * atPoint b (C.row j) ≠
      atPoint a (C.row j) * atPoint b (C.row i) := by
  obtain ⟨i,hi⟩ := C.point_spans a ha
  have hb : f (b (pt K)) ∈ C.U := by rw [← Scheme.Hom.comp_apply,← e]; exact ha
  obtain ⟨j,hj⟩ := C.point_spans b hb
  by_contra! h
  apply ne
  have nz : atPoint a (C.row j) ≠ 0 :=
    left_ne_zero_of_mul (by rw [← h i j]; exact mul_ne_zero hi hj :
      atPoint a (C.row j) * atPoint b (C.row i) ≠ 0)
  apply C.same_point e ha _ (div_ne_zero nz hj)
  intro t
  rw [div_mul_eq_mul_div,eq_div_iff hj,h]

theorem point_relative (a : S K ⟶ Y) {i : Fin (r+1)} (h : a (pt K) ∈ C.W i) (j : Fin r) :
    atPoint a (C.row (i.succAbove j)) = atPoint a (C.row i) * atPoint a (C.relative i j) := by
  apply (fieldIso K).injective
  rw [map_mul,point_value,point_value,point_value]
  unfold read
  rw [(C.row_pivot i h).2 j,map_mul]

end Trivialization

end

/- ## 射影直線上の二点と両端の値による切断の補間
-/
section
open H4.LM.Bertini Homogeneous
namespace LineTest
variable {K : Type} [Field K]

abbrev A (K : Type) [Field K] := Affine.space 1 (S K)
abbrev p (K : Type) [Field K] := Affine.base 1 (S K)
abbrev X (K : Type) [Field K] := Affine.x 1 (S K) 0
abbrev s (K : Type) [Field K] := std (𝟙 (P K))

def origin (K : Type) [Field K] : S K ⟶ A K :=
  AffineSpace.homOfVector (𝟙 _) (fun _ => 0)

theorem origin_base : (origin K ≫ₘ p K) = 𝟙 _ := AffineSpace.homOfVector_over ..
theorem origin_zero : (origin K).appTop (X K) = 0 := AffineSpace.homOfVector_appTop_coord ..

def affineRow (K : Type) [Field K] : Fin (1+1) → Γ(A K,⊤) := ![1,X K]

def chart (K : Type) [Field K] : A K ⟶ P K :=
  (realize_row (p K) (affineRow K) (j:=0) isUnit_one).choose

theorem chart_base : (chart K ≫ₘ π K) = p K :=
  (realize_row (p K) (affineRow K) (j:=0) isUnit_one).choose_spec.1

theorem affine_coords (z : A K) : IsUnit (read (chart K) (s K 0) z) ∧
    read (chart K) (s K 1) z = globalValue (X K) z * read (chart K) (s K 0) z := by
  have e : Same (Homogeneous.read (chart K) (s K)) (row (affineRow K)) := by
    rw [s,std_read,Category.comp_id]
    exact (realize_row (p K) (affineRow K) (j:=0) isUnit_one).choose_spec.2.symm
  obtain ⟨c,hc⟩ := e z
  have hz : read (chart K) (s K 0) z = c.val := by
    change Homogeneous.read (chart K) (s K) 0 z = _
    rw [hc]
    change _ * (A K).presheaf.germ ⊤ z trivial 1 = _
    rw [map_one,mul_one]
  rw [hz,mul_comm]
  exact ⟨c.isUnit,hc 1⟩

def start (K : Type) [Field K] := origin K ≫ₘ chart K

theorem start_base : (start K ≫ₘ π K) = 𝟙 _ := by
  rw [start,Category.assoc,chart_base,origin_base]

theorem start_first : atPoint (start K) (s K 0) ≠ 0 := by
  rw [start,← point_comp,point_unit]
  exact (affine_coords _).1

theorem start_last : atPoint (start K) (s K 1) = 0 := by
  have e : read (chart K) (s K 1) = globalValue (X K) * read (chart K) (s K 0) :=
    funext fun z => (affine_coords z).2
  have h : atPoint (origin K) (globalValue (X K)) = 0 := by
    apply (fieldIso K).injective
    rw [point_value,read_global,origin_zero,globalValue,map_zero,map_zero]
  rw [start,← point_comp,e,map_mul,h,zero_mul]

def farRow (K : Type) [Field K] : Fin (1+1) → Γ(S K,⊤) := ![0,1]

def finish (K : Type) [Field K] : S K ⟶ P K :=
  (realize_row (𝟙 (S K)) (farRow K) (j:=1) isUnit_one).choose

theorem finish_base : (finish K ≫ₘ π K) = 𝟙 _ :=
  (realize_row (𝟙 (S K)) (farRow K) (j:=1) isUnit_one).choose_spec.1

theorem finish_coords :
    atPoint (finish K) (s K 0) = 0 ∧ atPoint (finish K) (s K 1) ≠ 0 := by
  have e : Same (Homogeneous.read (finish K) (s K)) (row (farRow K)) := by
    rw [s,std_read,Category.comp_id]
    exact (realize_row (𝟙 (S K)) (farRow K) (j:=1) isUnit_one).choose_spec.2.symm
  obtain ⟨c,hc⟩ := e (pt K)
  constructor
  · apply (fieldIso K).injective
    rw [point_value,map_zero]
    change Homogeneous.read (finish K) (s K) 0 (pt K) = _
    rw [hc]
    change _ * (S K).presheaf.germ ⊤ (pt K) trivial 0 = _
    rw [map_zero,mul_zero]
  · rw [point_unit,← read_unit (finish K) _ (pt K)]
    change IsUnit (Homogeneous.read (finish K) (s K) 1 (pt K))
    rw [hc]
    change IsUnit (_ * (S K).presheaf.germ ⊤ (pt K) trivial 1)
    rw [map_one,mul_one]
    exact c.isUnit

theorem two_values [Infinite K] {a : Values (P K)} (e : SectionLaw (H K) a)
    (h : atPoint (start K) a = 0) (g : atPoint (finish K) a = 0) : a = 0 := by
  have ne : start K (pt K) ≠ finish K (pt K) := by
    intro eq
    have t := (point_unit (start K) (s K 0)).1 start_first
    rw [eq] at t
    exact (point_unit _ _).2 t finish_coords.1
  exact two_points a e _ _ ne
    (section_point _ _ start_base (pt K)).2 (section_point _ _ finish_base (pt K)).2
    (fun u => (point_unit _ _).2 u h) (fun u => (point_unit _ _).2 u g)

def linear (a b : K) : Values (P K) :=
  constant (π K) a * s K 0 + constant (π K) b * s K 1

theorem linear_start (a b : K) :
    atPoint (start K) (linear a b) = a * atPoint (start K) (s K 0) := by
  rw [linear,map_add,map_mul,map_mul,point_constant start_base,start_last,mul_zero,add_zero]

theorem linear_finish (a b : K) :
    atPoint (finish K) (linear a b) = b * atPoint (finish K) (s K 1) := by
  rw [linear,map_add,map_mul,map_mul,point_constant finish_base,point_constant finish_base,
    finish_coords.1,mul_zero,zero_add]

theorem s_law (i : Fin (1+1)) : SectionLaw (H K) (s K i) :=
  fun _ _ h => (Work.T04.Hyperplane.sectionAt _ i).at_generic h

theorem linear_law (a b : K) : SectionLaw (H K) (linear a b) :=
  ((s_law 0).scalar (Segre.read (π K) a)).plus ((s_law 1).scalar (Segre.read (π K) b))

theorem interpolate [Infinite K] {v : Values (P K)} (e : SectionLaw (H K) v) :
    v = linear (atPoint (start K) v / atPoint (start K) (s K 0))
      (atPoint (finish K) v / atPoint (finish K) (s K 1)) := by
  apply sub_eq_zero.mp
  apply two_values (e.minus (linear_law _ _))
  · rw [map_sub,linear_start,div_mul_cancel₀ _ start_first,sub_self]
  · rw [map_sub,linear_finish,div_mul_cancel₀ _ finish_coords.2,sub_self]

theorem linear_chart (a b : K) (x : A K) :
    read (chart K) (linear a b) x =
      (constant (p K) a x + globalValue (X K) x * constant (p K) b x) * read (chart K) (s K 0) x := by
  have eq (t : K) : read (chart K) (constant (π K) t) x = constant (p K) t x := by
    rw [constant_pull,chart_base]
  change (chart K |>.stalkMap x).hom (_ * _ + _ * _) = _
  rw [map_add,map_mul,map_mul]
  change read (chart K) (constant (π K) a) x * read (chart K) (s K 0) x +
    read (chart K) (constant (π K) b) x * read (chart K) (s K 1) x = _
  rw [eq,eq,(affine_coords x).2]
  ring

end LineTest

end

/- ## 一つのファイバーの異なる二点を結ぶ射影直線
-/
section
open H4.LM.Bertini Homogeneous
namespace LineTest
variable {K : Type} [Field K]

private theorem add_section {Z : Scheme.{0}} {L : Line Z} {a b : Values Z}
    (h : L.IsSection a) (g : L.IsSection b) : L.IsSection (a+b) := by
  intro x
  obtain ⟨U,hx,u,hu⟩ := h x
  obtain ⟨V,hy,v,hv⟩ := g x
  refine ⟨U ⊓ V,⟨hx,hy⟩,Z.presheaf.map (homOfLE inf_le_left).op u +
    Z.presheaf.map (homOfLE inf_le_right).op v,fun z hz => ?_⟩
  rw [map_add,Z.presheaf.germ_res_apply,Z.presheaf.germ_res_apply,hu,hv]
  exact (add_mul _ _ _).symm

private theorem mul_section {Z : Scheme.{0}} {L : Line Z} {a : Values Z}
    (h : L.IsSection a) (b : Γ(Z,⊤)) : L.IsSection (globalValue b * a) := by
  intro x
  have e : GermAt x (globalValue b) := ⟨⊤,trivial,b,fun _ _ => rfl⟩
  simpa only [Pi.mul_apply,mul_assoc] using e.mul (h x)

theorem linear_regular (a b : K) : (Work.T04.asLine (H K)).IsSection (linear a b) :=
  add_section (mul_section (std_regular (𝟙 (P K)) 0) (Segre.read (π K) a))
    (mul_section (std_regular (𝟙 (P K)) 1) (Segre.read (π K) b))

theorem linear_spans {r : ℕ} (a b : Fin (r+1) → K)
    (h : ∃ i j, a i * b j ≠ a j * b i) :
    Spans (n:=r) (fun i => linear (a i) (b i)) := by
  intro z
  obtain ⟨i,j,ne⟩ := h
  by_contra! van
  let f := (atField z).comp (constAt (π K) z)
  let x := atField z (s K 0 z)
  let y := atField z (s K 1 z)
  have zero (t : Fin (r+1)) : f (a t) * x + f (b t) * y = 0 := by
    have e : atField z (linear (a t) (b t) z) = 0 :=
      not_ne_iff.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (van t))
    rw [linear,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,map_add,map_mul,map_mul] at e
    exact e
  have nd : f (a i) * f (b j) - f (a j) * f (b i) ≠ 0 := by
    rw [sub_ne_zero,← map_mul,← map_mul]
    exact fun e => ne (f.injective e)
  have zx : x = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left nd
    linear_combination f (b j) * zero i - f (b i) * zero j
  have zy : y = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left nd
    linear_combination f (a i) * zero j - f (a j) * zero i
  obtain ⟨t,ht⟩ := std_spans (𝟙 (P K)) z
  have nt := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ht
  fin_cases t
  · exact nt zx
  · exact nt zy

variable {X Y : Scheme.{0}} {f : Y ⟶ X} {l : Line Y} {a b : S K ⟶ Y}

structure Pencil (f : Y ⟶ X) (l : Line Y) (a b : S K ⟶ Y) where
  line : P K ⟶ Y
  base : (line ≫ₘ f) = π K ≫ₘ a ≫ₘ f
  atStart : (start K ≫ₘ line) = a
  atFinish : (finish K ≫ₘ line) = b
  scale : H4.LM.Frames (P K)
  law : ∀ v : Values (P K), SectionLaw ((frames l).pull line) v →
    SectionLaw (H K) (fun z => (scale z).val * v z)

theorem transfer_law {r : ℕ} (A B : Family (P K) r) (L : Cycles.Frames (P K))
    (ha : ∀ i, SectionLaw (H K) (A i)) (hb : ∀ i, SectionLaw L (B i))
    (sa : Spans A) (eq : Same A B) :
    ∃ d : H4.LM.Frames (P K), ∀ v : Values (P K), SectionLaw L v →
      SectionLaw (H K) (fun z => (d z).val * v z) := by
  choose d hd using eq
  refine ⟨d,fun v hv x y h => ?_⟩
  obtain ⟨i,hi⟩ := sa x
  rw [hd] at hi
  have u := isUnit_of_mul_isUnit_right hi
  have t : germ h (d y).val * L.ratioGerm h = (H K).ratioGerm h * (d x).val := by
    apply u.mul_left_inj.mp
    have q := ha i h
    rw [hd,hd,map_mul,hb,← mul_assoc,← mul_assoc] at q
    exact q
  dsimp only
  rw [map_mul,hv,← mul_assoc,t,mul_assoc]

theorem pencil {k : Type} [Field k] {p : X ⟶ Spec (.of k)} {r : ℕ}
    (C : Trivialization p f l r) (e : (a ≫ₘ f) = b ≫ₘ f) (ne : a ≠ b)
    (ha : f (a (pt K)) ∈ C.U) : Nonempty (Pencil f l a b) := by
  let s := a ≫ₘ f
  let u := IsOpenImmersion.lift C.U.ι s (by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (pt K)]
    exact ⟨⟨_,ha⟩,rfl⟩)
  have eu : (u ≫ₘ C.U.ι) = s := IsOpenImmersion.lift_fac ..
  let A (i) := atPoint a (C.row i)
  let B (i) := atPoint b (C.row i)
  let F : Family (P K) r := fun i => linear (A i) (B i)
  have gen : Spans F := linear_spans A B (C.independent e ha ne)
  obtain ⟨w,⟨ew,hw⟩,_⟩ := classify (π K ≫ₘ u ≫ₘ C.U.ι ≫ₘ p)
    (fun i => linear_regular (A i) (B i)) gen
  have ew' : (w ≫ₘ projectiveMap k r) = (π K ≫ₘ u) ≫ₘ C.U.ι ≫ₘ p := by rw [ew,Category.assoc]
  let v := C.fiber.lift w (π K ≫ₘ u) ew'
  let g := v ≫ₘ C.j
  have vg : (v ≫ₘ C.a) = w := C.fiber.lift_fst ..
  have vu : (v ≫ₘ C.b) = π K ≫ₘ u := C.fiber.lift_snd ..
  have base : (g ≫ₘ f) = π K ≫ₘ a ≫ₘ f := by
    unfold g
    rw [Category.assoc,C.along.w,← Category.assoc,vu,Category.assoc,eu]
  have reg (t) : f (g t) ∈ C.U := by
    rw [← Scheme.Hom.comp_apply,base]
    change s (π K t) ∈ C.U
    rw [← eu]
    exact (u (π K t)).property
  have same : Same F (Homogeneous.read g C.row) := by
    have h := C.row_chart v
    rw [vg] at h
    exact hw.trans h.symm
  obtain ⟨d,hd⟩ := transfer_law F (Homogeneous.read g C.row) ((frames l).pull g)
    (fun _ => linear_law _ _) (C.row_pull g reg) gen same
  refine ⟨⟨g,base,?_,?_,d,hd⟩⟩
  · refine C.eq_of_row (by rw [Category.assoc,base,← Category.assoc,start_base,Category.id_comp])
      (fun t => reg _) ?_
    rw [Homogeneous.read_comp]
    refine (same.base _).symm.trans (point_same _ _ _ _ _ start_first ?_)
    intro i
    exact (linear_start (A i) (B i)).trans (mul_comm _ _)
  · refine C.eq_of_row (by rw [Category.assoc,base,← Category.assoc,finish_base,Category.id_comp,e])
      (fun t => reg _) ?_
    rw [Homogeneous.read_comp]
    refine (same.base _).symm.trans (point_same _ _ _ _ _ finish_coords.2 ?_)
    intro i
    exact (linear_finish (A i) (B i)).trans (mul_comm _ _)

end LineTest

end

/- ## ファイバーを通る直線上の局所座標

異なる自明化を使っても、定数項と一次係数にかかる単元は二つの端点だけで決まる。
-/
section
open H4.LM.Bertini Homogeneous
namespace LineTest
variable {K : Type} [Field K]

open Cotangent
variable {k : Type} [Field k] {Y Z : Scheme.{0}} {q : Z ⟶ Spec (.of k)}
    {f : Y ⟶ Z} {l : Line Y} {a b : S K ⟶ Y} {r : ℕ}

namespace Pencil
variable (L : Pencil f l a b)
def scaleValues : Values (P K) := fun z => (L.scale z).val
def left : K := atPoint (start K) L.scaleValues / atPoint (start K) (s K 0)
def right : K := atPoint (finish K) L.scaleValues / atPoint (finish K) (s K 1)

theorem left_ne : L.left ≠ 0 :=
  div_ne_zero ((point_unit _ _).2 (Units.isUnit _)) start_first

theorem right_ne : L.right ≠ 0 :=
  div_ne_zero ((point_unit _ _).2 (Units.isUnit _)) finish_coords.2

theorem coord [Infinite K] (v : Values Y)
    (hv : SectionLaw ((frames l).pull L.line) (read L.line v)) :
    L.scaleValues * read L.line v =
      linear (L.left * atPoint a v) (L.right * atPoint b v) := by
  have h : SectionLaw (H K) (L.scaleValues * read L.line v) := L.law _ hv
  rw [interpolate h,map_mul,map_mul,point_comp,point_comp,L.atStart,L.atFinish,
    left,right,div_mul_eq_mul_div,div_mul_eq_mul_div]

abbrev path := chart K ≫ₘ L.line
abbrev zero (K : Type) [Field K] := origin K (pt K)

theorem origin_path : (origin K ≫ₘ L.path) = a := by
  rw [path,← Category.assoc]
  exact L.atStart

theorem zero_path : L.path (zero K) = a (pt K) := by
  unfold zero
  rw [← Scheme.Hom.comp_apply,L.origin_path]

theorem over_base : (L.path ≫ₘ f) = p K ≫ₘ a ≫ₘ f := by
  rw [path,Category.assoc,L.base,← Category.assoc,chart_base]

def along (v : Values Y) : LocalRing (zero K) :=
  constAt (p K) (zero K) (L.left * atPoint a v) +
    globalValue (X K) (zero K) * constAt (p K) (zero K) (L.right * atPoint b v)

theorem along_eq [Infinite K] (v : Values Y)
    (hv : SectionLaw ((frames l).pull L.line) (read L.line v)) :
    read (chart K) L.scaleValues (zero K) * read L.path v (zero K) =
    L.along v * read (chart K) (s K 0) (zero K) := by
  have e := congrArg (fun w => read (chart K) w (zero K)) (L.coord v hv)
  rw [linear_chart] at e
  rw [path,read_comp]
  refine Eq.trans ?_ e
  unfold read
  rw [Pi.mul_apply,map_mul]

theorem along_relative [Infinite K] (C : Trivialization q f l r) (i : Fin (r+1))
    (h : a (pt K) ∈ C.W i) (j : Fin r) :
    L.along (C.row (i.succAbove j)) =
      L.along (C.row i) * read L.path (C.relative i j) (zero K) := by
  have hw : L.path (zero K) ∈ C.W i := by rw [L.zero_path]; exact h
  have ha (z) : f (L.line z) ∈ C.U := by
    rw [← Scheme.Hom.comp_apply,L.base,Scheme.Hom.comp_apply,Subsingleton.elim (π K z) (pt K)]
    exact C.inside i h
  apply (affine_coords (zero K)).1.mul_left_inj.mp
  rw [← L.along_eq _ (C.row_pull _ ha _),mul_right_comm (L.along _),
    ← L.along_eq _ (C.row_pull _ ha _),mul_assoc]
  exact congrArg (_ * ·) (by unfold read; rw [(C.row_pivot i hw).2 j,map_mul])

end Pencil
end LineTest

end

end H4.Stacks433.EulerGeometry
