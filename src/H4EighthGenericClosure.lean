import H4EighthGeneric
import H4EighthSlice

/-! # 六枠の射影写像を各段の実際の射影閉包に入れる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Work.T04.Hyperplane
open H4.LM (projectiveSpace projectiveMap)
open H4.Stacks433.Homogeneous
namespace H4.Work.T05.OnFiber.Projective
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {K F : Type} [Field K] [Field F]
open H4.Work.FlagProbe
open Compactification (homogeneous field pointAt vector embed projective O1 X0)
variable {i : I} {a : Level i.val} (z : StageOver a) (c : Spec (.of K) ⟶ z.Y)
  (b : Spec (.of K) ⟶ sixLevel.X)

abbrev C6 (K : Type) [Field K] := Plane.C K (Fin.last 6)
abbrev lastChart (K : Type) [Field K] := H4.LM.Segre.chart K (Fin.last 6)
abbrev readLast (K : Type) [Field K] :=
  H4.LM.Segre.coord (k:=K) (m:=6) (i:=Fin.last 6) (𝟙 (C6 K))

theorem affine_vector (hb : b ≫ₘ sixLevel.s.π = c ≫ₘ Compactification.Chart.ground z) :
    ∃ u : C6 K ⟶ totalSpace i z,
      u ≫ₘ q i z = lastChart K ≫ₘ projectiveMap K 6 ≫ₘ c ∧
      Same (read (lastChart K) (projectRow b)) (std (u ≫ₘ pointAt z ≫ₘ Box.ι Symmetric.F)) := by
  let w := lastChart K ≫ₘ sixBase b
  let t := lastChart K ≫ₘ projectiveMap K 6 ≫ₘ c
  let v : Fin (6:I).val → Γ(C6 K,⊤) := fun j => readLast K j.castSucc
  have hv : Contains (t ≫ₘ Compactification.Chart.ground z) (combination sixLevel.s (6:I) w v) := by
    have e : t ≫ₘ Compactification.Chart.ground z = w ≫ₘ sixLevel.s.π := by
      unfold t w sixBase
      simp only [Category.assoc,hb]
    rw [e]
    change combination sixLevel.s (6:I) w v ∈ sections (w ≫ₘ sixLevel.s.π)
    exact (sections _).sum_mem fun l _ => (sections _).smul_mem _
      (sixLevel.good.mem w (prior (6:I) l) l.isLt)
  obtain ⟨u,hu,eu⟩ := Compactification.Chart.vec_lift z t _ hv
  refine ⟨u,hu,?_⟩
  have rowLast := chart_row (j:=Fin.last 6) (k:=K) (n:=6) (𝟙 (C6 K))
  rw [Category.id_comp] at rowLast
  have st : Same (read (lastChart K) (sixCoords K))
      (fun j => H4.Stacks433.Homogeneous.row (readLast K) (rot j)) := by
    intro x
    obtain ⟨l,hl⟩ := rowLast x
    refine ⟨l,fun j => ?_⟩
    change read (lastChart K) (std (𝟙 (sixPlane K))) (rot j) x = _
    rw [std_read,show lastChart K ≫ₘ 𝟙 (sixPlane K) = lastChart K from Category.comp_id _]
    exact hl (rot j)
  rw [projectRow,linear_read,← Category.assoc u]
  apply Same.trans (linear_same _ _ _ st)
  have eq : linear sixLevel.s (6:I) w
      (fun j => H4.Stacks433.Homogeneous.row (readLast K) (rot j)) =
      H4.Stacks433.Homogeneous.row (H4.LM.Segre.coord (k:=Symmetric.F) (m:=15) (i:=0)
        (u ≫ₘ pointAt z)) := by
    funext l x
    cases l using Fin.cases with
    | zero =>
      change (C6 K).presheaf.germ ⊤ x trivial (readLast K (Fin.last 6)) = _
      rw [readLast,H4.LM.Segre.coord_self,H4.Stacks433.Homogeneous.row,H4.LM.Segre.coord_self]
    | succ l =>
      have e : H4.LM.Segre.coord (k:=Symmetric.F) (m:=15) (i:=0) (u ≫ₘ pointAt z) l.succ =
          combination sixLevel.s (6:I) w v l :=
        (Compactification.Chart.point_read z u l).trans (congrFun eu l)
      simp only [linear,Fin.cons_succ,H4.Stacks433.Homogeneous.row,e,combination_apply,map_sum,map_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [padAt,dif_pos (show j.val < 6 from j.isLt),mul_comm]
      rfl
  rw [eq]
  exact (chart_row (k:=Symmetric.F) (n:=15) (j:=0) _).symm

theorem into_closure (hb : b ≫ₘ sixLevel.s.π = c ≫ₘ Compactification.Chart.ground z)
    {g : sixPlane K ⟶ projectiveSpace Symmetric.F 15}
    (hg : g ≫ₘ projectiveMap Symmetric.F 15 = projectiveMap K 6 ≫ₘ c ≫ₘ field i z)
    (eq : Same (projectRow b) (std g)) :
    ∃ e : sixPlane K ⟶ Compactification.closure z,
      e ≫ₘ projective z = projectiveMap K 6 ≫ₘ c ∧ e ≫ₘ homogeneous z = g := by
  obtain ⟨u,hu,roweq⟩ := affine_vector z c b hb
  let j : C6 K ⟶ projectiveSpace K 6 := lastChart K
  have hj : j ≫ₘ g = u ≫ₘ pointAt z ≫ₘ Box.ι Symmetric.F := by
    apply H4.Stacks433.Homogeneous.hom_ext
    · rw [Category.assoc,hg,Category.assoc u,Category.assoc (pointAt z),
        Compactification.point_base,← Category.assoc u,hu]
      simp only [Category.assoc,j]
    · have h := eq.base j
      rw [std_read] at h
      exact h.symm.trans roweq
  let m := pullback.lift (projectiveMap K 6 ≫ₘ c) g (by rw [Category.assoc]; exact hg.symm)
  have mp : m ≫ₘ Box.base (field i z) = projectiveMap K 6 ≫ₘ c := pullback.lift_fst ..
  have mg : m ≫ₘ Compactification.second z = g := pullback.lift_snd ..
  have onOpen : j ≫ₘ m = u ≫ₘ embed z := by
    apply pullback.hom_ext
    · change (j ≫ₘ m) ≫ₘ Box.base _ = (u ≫ₘ embed z) ≫ₘ Box.base _
      rw [Category.assoc,mp,Category.assoc u,Compactification.embed_fst,hu]
    · change (j ≫ₘ m) ≫ₘ Compactification.second z =
        (u ≫ₘ embed z) ≫ₘ Compactification.second z
      rw [Category.assoc,mg,Category.assoc u,Compactification.embed_snd,hj]
  have : Nonempty (C6 K) := by
    obtain ⟨x,_⟩ := Plane.meets K 5
    exact ⟨x⟩
  have : IsDominant j := ⟨j.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have : IsSchemeTheoreticallyDominant j := IsSchemeTheoreticallyDominant.of_isDominant _
  have le : (embed z).imageι.ker ≤ m.ker := by
    have h : (j ≫ₘ m).ker = m.ker := by
      rw [Scheme.Hom.ker_comp,j.ker_eq_bot,Scheme.IdealSheafData.map_bot]
    rw [← h,onOpen,show (embed z).imageι.ker = (embed z).ker from
      Scheme.IdealSheafData.ker_subschemeι _]
    exact Scheme.Hom.le_ker_comp _ _
  let e := IsClosedImmersion.lift (embed z).imageι m le
  have em : e ≫ₘ (embed z).imageι = m := IsClosedImmersion.lift_fac ..
  exact ⟨e,by rw [projective,← Category.assoc,em,mp],
    by rw [homogeneous,← Category.assoc,em]; exact mg⟩

theorem closed_in_fiber {g : sixPlane K ⟶ projectiveSpace Symmetric.F 15}
    (eq : Same (projectRow b) (std g)) {e : sixPlane K ⟶ Compactification.closure z}
    (ep : e ≫ₘ projective z = projectiveMap K 6 ≫ₘ c) (eg : e ≫ₘ homogeneous z = g) :
    IsClosedImmersion (pullback.lift (projectiveMap K 6) e ep.symm) := by
  let l := pullback.lift (projectiveMap K 6) e ep.symm
  have lf : l ≫ₘ pullback.fst c (projective z) = projectiveMap K 6 := pullback.lift_fst ..
  have ls : l ≫ₘ pullback.snd c (projective z) = e := pullback.lift_snd ..
  have : Mono l := by
    constructor
    intro T r s h
    apply generic_cancel b eq
    · rw [← lf,← Category.assoc,h,Category.assoc]
    · rw [← eg,← Category.assoc,← Category.assoc s,← ls,← Category.assoc r l,h,Category.assoc s l]
  have : IsProper (l ≫ₘ pullback.fst c (projective z)) := by
    rw [lf]; exact H4.LM.properProjectiveMap K 6
  exact (IsClosedImmersion.iff_isProper_and_mono l).mpr
    ⟨IsProper.of_comp l (pullback.fst c (projective z)),‹Mono l›⟩

open H4.Generic.Cycles.Low H4.Generic.Cycles.Product H4.Work.FlagProbe
open Compactification (affine)


theorem fiber_iso (hi : i.val < 6)
    (l : sixPlane K ⟶ pullback c (projective z)) [IsClosedImmersion l] : IsIso l := by
  let X := pullback c (projective z)
  let p := pullback.fst c (projective z)
  have := Compactification.Chart.integral z hi
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  let v := pullback.snd c (q i z)
  let u := pullback.fst c (q i z)
  let j := pullback.lift u (v ≫ₘ affine z) (by
    rw [Category.assoc,Compactification.over_stage]; exact pullback.condition)
  have outer : IsPullback (j ≫ₘ p) v c (affine z ≫ₘ projective z) := by
    rw [show j ≫ₘ p = u from pullback.lift_fst ..,Compactification.over_stage]
    exact IsPullback.of_hasPullback _ _
  have sq : IsPullback j v (pullback.snd c (projective z)) (affine z) :=
    outer.of_right (pullback.lift_snd ..) (IsPullback.of_hasPullback c (projective z))
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨e⟩ := rankTotal z hi K c
  let A := CommRingCat.of (MvPolynomial (Fin (i.val + codim i)) K)
  have ha : (Order.height (⊤ : Spec A) : WithBot ℕ∞) = ((6:ℕ) : WithBot ℕ∞) := by
    rw [Order.height_top_eq_krullDim,Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum A),
      Order.krullDim_orderDual]
    change ringKrullDim (MvPolynomial (Fin (i.val + codim i)) K) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
    simp [Diagonal.codim,hi,Nat.add_sub_of_le hi.le]
  have dim : Order.height (genericPoint X) = (6 : ℕ) := by
    rw [← WithBot.coe_natCast] at ha
    have h := height_open p (e.inv ≫ₘ j) (genericPoint (Spec A))
    rw [genericPoint_eq_of_isOpenImmersion] at h
    exact h.trans (WithBot.coe_injective ha)
  have atTop : l (Plane.eta K 6) = genericPoint X := by
    have he : Order.height (l (Plane.eta K 6)) = (6 : ℕ) := by
      rw [closed_height,H4.CommonField.Eighth.projective_height]
    have le : l (Plane.eta K 6) ≤ genericPoint X := genericPoint_specializes _
    refine (Specializes.antisymm le ?_).eq.symm
    by_contra h
    have lt := Order.height_strictMono (show l (Plane.eta K 6) < genericPoint X from ⟨le,h⟩)
      (by rw [he]; exact ENat.natCast_lt_top _)
    rw [he,dim] at lt
    exact lt_irrefl _ lt
  have : Surjective l := by
    rw [surjective_iff]
    exact fun y => (genericPoint_specializes y).mem_closed l.isClosedEmbedding.isClosed_range
      ⟨_,atTop⟩
  exact isIso_of_isClosedImmersion_of_surjective l

/-- 射影閉包の任意の体値ファイバーと、その超平面束、無限遠の方程式。 -/
theorem six_fiber (hi : i.val < 6) :
    ∃ e : sixPlane K ⟶ Compactification.closure z,
      IsPullback e (projectiveMap K 6) (projective z) c ∧
      Nonempty (Frames.FrameChange ((O1 z).pull e) (bundle (𝟙 (sixPlane K)))) ∧
      ∀ x, Associated (((X0 z).pull e).eqn x) ((lastSection K).eqn x) := by
  obtain ⟨b,hb⟩ := frame_over_field (c ≫ₘ Compactification.Chart.ground z)
  obtain ⟨g,hg,he,tr,coord⟩ := generic_map b (c ≫ₘ field i z)
  obtain ⟨e,ep,eg⟩ := into_closure z c b hb hg he
  let l := pullback.lift (projectiveMap K 6) e ep.symm
  have : IsClosedImmersion l := closed_in_fiber z c b he ep eg
  have : IsIso l := fiber_iso z c hi l
  refine ⟨e,?_,?_,fun x => ?_⟩
  · refine (IsPullback.of_hasPullback c (projective z)).flip.of_iso (asIso l).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,asIso_inv,IsIso.eq_inv_comp]
      exact pullback.lift_snd ..
    · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,asIso_inv,IsIso.eq_inv_comp]
      exact pullback.lift_fst ..
  · rw [O1,Compactification.bundle_pull,eg]
    exact tr
  · have h := congrFun (congrFun (std_read e (homogeneous z)) 0) x
    rw [eg] at h
    rw [Frames.Section.pull_eqn]
    change Associated (read e (std (homogeneous z)) 0 x) _
    rw [h]
    exact coord x

#print axioms six_fiber
#print axioms fiber_iso
#print axioms closed_in_fiber
#print axioms into_closure
#print axioms affine_vector
end H4.Work.T05.OnFiber.Projective
end
