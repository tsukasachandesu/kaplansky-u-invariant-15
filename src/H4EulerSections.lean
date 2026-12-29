import H4EulerVertical

/-! # 射影直線上の一次性と超平面束の局所切断 -/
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

/- ## 射影直線上での一次性

各点の局所環で与えられた超平面束の切断を、特殊化の両端の値で比較する。
独立な二点で消える切断は、零因子の次数が 1 であることから零になる。
-/
section
open H4.LM.Bertini
section
variable {Z : Scheme.{0}} (L : Cycles.Frames Z)

def SectionLaw (a : Values Z) : Prop :=
  ∀ ⦃x y : Z⦄ (h : x ⤳ y), germ h (a y) = L.ratioGerm h * a x

theorem SectionLaw.zero_of_generic [IsIntegral Z] {a : Values Z}
    (ha : SectionLaw L a) (h : a (genericPoint Z) = 0) : a = 0 := by
  funext y
  have e := ha (genericPoint_specializes y)
  rw [h,mul_zero] at e
  obtain ⟨V,hy,b,hb⟩ := Z.presheaf.exists_germ_eq (a y)
  rw [← hb,germ_of_section] at e
  have z : b = 0 := (map_eq_zero_iff _ (germ_injective_of_isIntegral Z _ _)).mp e
  rw [← hb,z,map_zero]
  rfl

theorem length_pos {x y : Z} [AlgebraicGeometry.IsNoetherian Z] (h : y ⋖ x) (t : LocalRing y)
    (u : IsUnit (germ h.1.le t)) (v : ¬ IsUnit t) :
    0 < (colength h.1.le t).toNat := by
  have lo : vanishing h.1.le ⊔ Ideal.span {t} ≤ IsLocalRing.maximalIdeal (LocalRing y) :=
    sup_le (IsLocalRing.le_maximalIdeal ((vanishing_prime h.1.le).ne_top))
      ((Ideal.span_singleton_le_iff_mem _).mpr ((IsLocalRing.mem_maximalIdeal _).2 v))
  have lt := lt_of_le_of_lt lo (IsLocalRing.maximalIdeal.isMaximal (LocalRing y)).lt_top
  have p : colength h.1.le t ≠ 0 := by
    rw [ne_eq,colength,Order.coheight_eq_zero,isMax_iff_eq_top]
    exact lt.ne
  exact ENat.toNat_pos p (colength_finite h u)

theorem effective [AlgebraicGeometry.IsNoetherian Z] {a : Values Z}
    (ha : SectionLaw L a) (x : Z) (u : IsUnit (a x)) :
    ∃ c : Cycles.Cycle Z, cl 0 c = L.firstPrime 0 x ∧ (∀ z, 0 ≤ c z) ∧
      ∀ z, z ⋖ x → ¬IsUnit (a z) → 0 < c z := by
  obtain ⟨d,hd,ho⟩ := finiteDivisors_of_noetherian Z x _ u
  have pd : Principal d := ⟨x,_,u,hd,ho⟩
  let c := L.frameCycle x + d
  have e (y : Z) (h : y ⋖ x) : c y = ((colength h.1.le (a y)).toNat : ℤ) := by
    have gu : IsUnit (germ h.1.le (a y)) := ha h.1.le ▸ (L.ratioUnit h.1.le).mul u
    have eq : HasOrder h.1.le (germ h.1.le (a y)) ((colength h.1.le (a y)).toNat : ℤ) := by
      refine ⟨_,1,_,0,gu,by simp,by simp,
        (ENat.natCast_toNat (colength_finite h gu)).symm,by simp [colength],?_⟩
      simp
    rw [ha] at eq
    unfold c
    rw [Finsupp.add_apply,L.frameAt h,order_unique _ (ho y h) (ordAt_spec h u),
      ← ordAt_mul h (L.ratioUnit h.1.le) u]
    exact order_unique _ (ordAt_spec h _) eq
  refine ⟨c,?_,?_,?_⟩
  · rw [show c = L.frameCycle x + d from rfl,map_add,cl_principal 0 pd,add_zero]
    rfl
  · intro y
    by_cases h : y ⋖ x
    · rw [e y h]
      exact Int.natCast_nonneg _
    · unfold c
      rw [Finsupp.add_apply,L.frameAway h,not_ne_iff.mp (mt (hd y) h),zero_add]
  · intro z h v
    rw [e z h,Int.natCast_pos]
    exact length_pos h _ (by rw [ha]; exact (L.ratioUnit _).mul u) v
end

namespace LineTest
open H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
variable {K : Type} [Field K]
abbrev P (K : Type) [Field K] := projectiveSpace K 1
abbrev π (K : Type) [Field K] := projectiveMap K 1
abbrev H (K : Type) [Field K] := bundle (𝟙 (P K))

theorem adjacent (y : P K) (d : residueDegree (π K) y = 1) :
    y ⋖ genericPoint (P K) := by
  have hy : Order.height y = 0 := by
    rw [← ResidueHeight.height_image (𝟙 (Spec (.of K))) (π K) y (by rw [d]; decide)]
    exact Order.height_eq_zero.2 fun z _ => le_of_eq (Subsingleton.elim _ _)
  have h : Order.height (genericPoint (P K)) = 1 := (projective_height K 1).trans Nat.cast_one
  have le : y ≤ genericPoint (P K) := genericPoint_specializes y
  refine ⟨⟨le,fun back => ?_⟩,fun z hz hz' => ?_⟩
  · have l := Order.height_mono (show genericPoint (P K) ≤ y from back)
    rw [h,hy] at l
    exact one_pos.not_ge l
  · have l := Order.height_strictMono hz' (finite_height (π K) z)
    rw [h,Order.lt_one_iff] at l
    have e := Order.height_strictMono hz (finite_height (π K) y)
    rw [hy,l] at e
    exact lt_irrefl _ e

theorem two_points [Infinite K] (a : Values (P K)) (ha : SectionLaw (H K) a)
    (x y : P K) (ne : x ≠ y) (dx : residueDegree (π K) x = 1) (dy : residueDegree (π K) y = 1)
    (ux : ¬IsUnit (a x)) (uy : ¬IsUnit (a y)) : a = 0 := by
  classical
  apply SectionLaw.zero_of_generic _ ha
  by_contra h
  have u : IsUnit (a (genericPoint (P K))) :=
    (isUnit_iff_ne_zero (a:=(a (genericPoint (P K)) : (P K).functionField))).2 h
  obtain ⟨c,hc,nn,pos⟩ := effective _ ha _ u
  let d := Work.T03.criterion (𝟙 (Spec (.of K))) (π K)
  have total : cycleDegree (π K) d (cl 0 c) = 1 := by
    rw [hc,← Work.T04.first_prime (qp K 1)]
    have e := Fiber.normalized_standard K (tautological K 1) 1 le_rfl
    rw [pow_one,if_pos rfl] at e
    exact e
  have px := pos x (adjacent x dx) ux
  have py := pos y (adjacent y dy) uy
  have sub : ({x,y} : Finset (P K)) ⊆ c.support := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Finsupp.mem_support_iff.2 px.ne'
    · exact Finsupp.mem_support_iff.2 py.ne'
  have low : (∑ z ∈ ({x,y} : Finset (P K)), (residueDegree (π K) z : ℤ) * c z) ≤ 1 := by
    rw [← total]
    refine le_trans ?_ (cycleDegree_sum (π K) d c).ge
    exact Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (nn i)
  rw [Finset.sum_pair ne,dx,dy,Nat.cast_one,one_mul,one_mul] at low
  omega
end LineTest

end

/- ## 局所切断と枠の変換

ファイバーの斉次座標を、指定された直線束の枠にそろえて使う。
-/
section
open H4.LM.Bertini Homogeneous

section
variable {T Y Z : Scheme.{0}} {L M : Cycles.Frames Y}

def globalValue (b : Γ(Y,⊤)) : Values Y := fun y => Y.presheaf.germ ⊤ y trivial b

theorem global_germ (b : Γ(Y,⊤)) {x y : Y} (h : x ⤳ y) :
    germ h (globalValue b y) = globalValue b x := germ_of_section h _ _

theorem read_global (f : T ⟶ Y) (b : Γ(Y,⊤)) (t : T) :
    read f (globalValue b) t = globalValue (f.appTop b) t :=
  f.germ_stalkMap_apply ⊤ t trivial b

theorem read_germ (f : T ⟶ Y) {x y : T} (h : x ⤳ y) (a : Values Y) :
    germ h (read f a y) = (f.stalkMap x).hom (germ (h.map f.continuous) (a (f y))) :=
  (f.stalkSpecializes_stalkMap_apply x y h _).symm

theorem read_law (f : T ⟶ Y) {x y : T} (h : x ⤳ y) (a : Values Y)
    (e : germ (h.map f.continuous) (a (f y)) = L.ratioGerm (h.map f.continuous) * a (f x)) :
    germ h (read f a y) = (L.pull f).ratioGerm h * read f a x := by
  rw [read_germ,e,map_mul,Cycles.Frames.pull_ratio]
  rfl

theorem SectionLaw.pull {a : Values Y} (e : SectionLaw L a) (f : T ⟶ Y) :
    SectionLaw (L.pull f) (read f a) := fun _ _ h => read_law f h a (e _)

theorem SectionLaw.change {a : Values Y} (e : SectionLaw M a) (u : L.FrameChange M) :
    SectionLaw L (fun y => (u.scale y).val * a y) := by
  intro x y h
  rw [map_mul,e,← mul_assoc,mul_comm _ (M.ratioGerm h),← u.law,mul_assoc]

theorem SectionLaw.plus {a b : Values Y} (e : SectionLaw L a) (v : SectionLaw L b) :
    SectionLaw L (a+b) := by
  intro x y h
  simp only [Pi.add_apply,map_add,e h,v h,mul_add]

theorem SectionLaw.minus {a b : Values Y} (e : SectionLaw L a) (v : SectionLaw L b) :
    SectionLaw L (a-b) := by
  intro x y h
  simp only [Pi.sub_apply,map_sub,e h,v h,mul_sub]

theorem SectionLaw.scalar {a : Values Y} (e : SectionLaw L a) (b : Γ(Y,⊤)) :
    SectionLaw L (globalValue b * a) := by
  intro x y h
  simp only [Pi.mul_apply,map_mul,global_germ b h,e h,mul_left_comm]

theorem extend_values (u : T ⟶ Y) [IsOpenImmersion u] (a : Values T) :
    ∃ b : Values Y, read u b = a := by
  have atPoint (z : Y) : ∃ l : LocalRing z, ∀ t (h : u t = z),
      (u.stalkMap t).hom (h.symm ▸ l) = a t := by
    by_cases hz : z ∈ Set.range u
    · obtain ⟨x,rfl⟩ := hz
      refine ⟨(inv (u.stalkMap x)).hom (a x),fun y h => ?_⟩
      have hy : y = x := u.injective h
      subst y
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id (u.stalkMap x))) _
    exact ⟨0,fun y h => (hz ⟨y,h⟩).elim⟩
  choose b hb using atPoint
  exact ⟨b,funext (fun y => hb _ y rfl)⟩

theorem descend_law (u : T ⟶ Y) [IsOpenImmersion u] {a : Values Y}
    (e : SectionLaw (L.pull u) (read u a)) {x y : Y} (h : x ⤳ y) (hy : y ∈ Set.range u) :
    germ h (a y) = L.ratioGerm h * a x := by
  obtain ⟨t,rfl⟩ := hy
  have hx : x ∈ u.opensRange := h.mem_open u.opensRange.isOpen ⟨t,rfl⟩
  obtain ⟨s,rfl⟩ := hx
  have r := e (u.isEmbedding.toIsInducing.specializes_iff.mp h)
  rw [read_germ,Cycles.Frames.pull_ratio] at r
  apply (ConcreteCategory.bijective_of_isIso (u.stalkMap s)).1
  rw [map_mul]
  exact r

theorem pulled_ratio (l : Line Y) (f : T ⟶ Y) {x y : T} (h : x ⤳ y) :
    (frames (l.pull f)).ratioGerm h = ((frames l).pull f).ratioGerm h := by
  rw [Cycles.Frames.pull_ratio,ratio,ratio]
  exact (congrArg Units.val (map_div (Units.map (f.stalkMap x).hom.toMonoidHom)
    (l.frame (f x) (f x)) (l.frame (f y) (f x)))).symm

end

open H4.Work.T04.Hyperplane
theorem std_law {k : Type} [Field k] {r : ℕ} {T : Scheme.{0}}
    (a : T ⟶ projectiveSpace k r) (i : Fin (r+1)) :
    SectionLaw ((bundle (𝟙 (projectiveSpace k r))).pull a) (std a i) := by
  have h : SectionLaw (bundle (𝟙 (projectiveSpace k r))) (std (𝟙 (projectiveSpace k r)) i) :=
    fun _ _ e => (sectionAt _ i).at_generic e
  have e := h.pull a
  change SectionLaw _ (Homogeneous.read a (std _) i) at e
  rw [std_read,Category.comp_id] at e
  exact e

open Hironaka Work.T04.Hyperplane
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {m r : ℕ}

namespace Trivialization
variable (C : Trivialization p f l r)

def row : Family Y r :=
  fun i => (extend_values C.j (fun y => (C.change.scale y).val * std C.a i y)).choose

theorem at_B (i : Fin (r+1)) :
    read C.j (C.row i) = fun y => (C.change.scale y).val * std C.a i y :=
  (extend_values C.j _).choose_spec

theorem range (y : Y) (h : f y ∈ C.U) : y ∈ Set.range C.j := by
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback C.along y ⟨f y,h⟩ rfl
  exact ⟨t,ht⟩

theorem row_germ (i : Fin (r+1)) {x y : Y} (h : x ⤳ y) (hy : f y ∈ C.U) :
    germ h (C.row i y) = (frames l).ratioGerm h * C.row i x := by
  apply descend_law C.j _ h (C.range y hy)
  rw [C.at_B]
  exact (std_law C.a i).change C.change

theorem row_pull {T : Scheme.{0}} (u : T ⟶ Y) (hu : ∀ t, f (u t) ∈ C.U) (i : Fin (r+1)) :
    SectionLaw ((frames l).pull u) (read u (C.row i)) :=
  fun _ y h => read_law u h _ (C.row_germ i _ (hu y))

theorem row_chart {T : Scheme.{0}} (a : T ⟶ C.B) :
    Same (Homogeneous.read (a ≫ₘ C.j) C.row) (std (a ≫ₘ C.a)) := by
  have h : Same (Homogeneous.read C.j C.row) (std C.a) := by
    intro t
    refine ⟨C.change.scale t,fun i => ?_⟩
    exact congrFun (C.at_B i) t
  rw [Homogeneous.read_comp,← std_read]
  exact h.base a

theorem eq_of_row {T : Scheme.{0}} {a b : T ⟶ Y} (e : (a ≫ₘ f) = b ≫ₘ f)
    (ha : ∀ t, f (a t) ∈ C.U)
    (s : Same (Homogeneous.read a C.row) (Homogeneous.read b C.row)) : a = b := by
  have cover (v : T ⟶ Y) (h : (v ≫ₘ f) = a ≫ₘ f) : Set.range v ⊆ Set.range C.j := by
    rintro _ ⟨t,rfl⟩
    apply C.range
    rw [← Scheme.Hom.comp_apply,h]
    exact ha t
  obtain ⟨a',ea⟩ : ∃ a', (a' ≫ₘ C.j) = a :=
    ⟨_,IsOpenImmersion.lift_fac C.j a (cover a rfl)⟩
  obtain ⟨b',eb⟩ : ∃ b', (b' ≫ₘ C.j) = b :=
    ⟨_,IsOpenImmersion.lift_fac C.j b (cover b e.symm)⟩
  have eq : (a' ≫ₘ C.b) = (b' ≫ₘ C.b) := by
    apply (cancel_mono C.U.ι).mp
    rw [Category.assoc,Category.assoc,← C.along.w,← Category.assoc,← Category.assoc b',ea,eb,e]
  have same : Same (std (a' ≫ₘ C.a)) (std (b' ≫ₘ C.a)) := by
    rw [← ea,← eb] at s
    exact (C.row_chart a').symm.trans (s.trans (C.row_chart b'))
  have he : (a' ≫ₘ C.a) = b' ≫ₘ C.a := by
    apply Homogeneous.hom_ext _ same
    rw [Category.assoc,Category.assoc,C.fiber.w,← Category.assoc,eq,Category.assoc]
  rw [← ea,← eb,C.fiber.hom_ext he eq]

end Trivialization

section
variable {T : Scheme.{0}} {U : T.Opens}
open scoped Classical in
def onOpen (U : T.Opens) (b : Γ(T,U)) : Values T := fun t =>
  if h : t ∈ U then T.presheaf.germ U t h b else 0

theorem onOpen_eq (b : Γ(T,U)) {t : T} (h : t ∈ U) :
    onOpen U b t = T.presheaf.germ U t h b := by simp [onOpen,h]

theorem onOpen_germ (b : Γ(T,U)) {s t : T} (h : s ⤳ t) (ht : t ∈ U) :
    germ h (onOpen U b t) = onOpen U b s := by
  rw [onOpen_eq b ht,onOpen_eq b (h.mem_open U.isOpen ht),germ_of_section]

theorem onOpen_read {S : Scheme.{0}} (g : S ⟶ T) (e : (⊤ : S.Opens) ≤ g ⁻¹ᵁ U) (b : Γ(T,U)) :
    read g (onOpen U b) = globalValue (g.appLE U ⊤ e b) := by
  funext t
  unfold read globalValue
  rw [onOpen_eq b (e (show t ∈ (⊤ : S.Opens) from trivial)),g.germ_stalkMap_apply]
  exact (S.presheaf.germ_res_apply (homOfLE e) t trivial (g.app U b)).symm

theorem onOpen_top (b : Γ(U.toScheme,⊤)) :
    read U.ι (onOpen U (U.topIso.hom b)) = globalValue b := by
  rw [onOpen_read U.ι (fun t _ => t.property),Affine.open_top,← CommRingCat.comp_apply,
    Iso.hom_inv_id]
  rfl

end

namespace Trivialization
variable (C : Trivialization p f l r) (i : Fin (r+1))

def relative (j : Fin r) : Values Y :=
  onOpen (C.W i) ((C.frame i).a (Fin.natAdd C.dim j))

theorem relative_top (j : Fin r) : read (C.W i).ι (C.relative i j) = globalValue (C.z i j) := by
  rw [relative,C.right,onOpen_top]

theorem relative_germ (j : Fin r) {x y : Y} (h : x ⤳ y) (hy : y ∈ C.W i) :
    germ h (C.relative i j y) = C.relative i j x := onOpen_germ _ h hy

theorem row_pivot {y : Y} (hy : y ∈ C.W i) :
    IsUnit (C.row i y) ∧
      ∀ j : Fin r, C.row (i.succAbove j) y = C.row i y * C.relative i j y := by
  let w := (C.W i).ι
  let t : (C.W i).toScheme := ⟨y,hy⟩
  have h := C.row_chart (C.toB i)
  rw [C.toB_j,C.toB_a] at h
  obtain ⟨c,hc⟩ := h.trans (chart_row (C.toRing i)) t
  have e (j) : read w (C.row j) t = c.val * globalValue (Segre.coord (C.toRing i) j) t := hc j
  have hp : read w (C.row i) t = c.val := by
    rw [e,Segre.coord_self,globalValue,map_one,mul_one]
  refine ⟨(read_unit w (C.row i) t).1 (by rw [hp]; exact c.isUnit),fun j => ?_⟩
  change C.row (i.succAbove j) (w t) = C.row i (w t) * C.relative i j (w t)
  apply (ConcreteCategory.bijective_of_isIso (w.stalkMap t)).1
  rw [map_mul]
  change read w (C.row _) t = read w (C.row _) t * read (C.W i).ι (C.relative i j) t
  rw [e,hp,C.relative_top]
  rfl

end Trivialization

end

end H4.Stacks433.EulerGeometry
