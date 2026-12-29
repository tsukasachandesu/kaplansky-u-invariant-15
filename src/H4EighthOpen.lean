import H4EighthLinear
import H4Work05FiberLevels
import H4SeedGrFaceInfinity

/-! # 座標平面の標準開集合と各ファイバーの一般点 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag
open H4.LM (projectiveSpace projectiveMap)
open H4.LM.Corrected H4.LM.IAS H4.Work.FlagProbe
namespace H4.Work.T05.OnFiber.Compactification.Faces
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {i : I} {a : Level i.val} (z : StageOver a)
open H4.LM.Segre


abbrev Fld := Symmetric.F
def vectorRow (d : ℕ) : Fin (d+1) → Γ(A z d,⊤) := Fin.cons 1 (AffineSpace.coord z.Y)

def tab (d : ℕ) : A z d ⟶ Plane.C Fld (0 : Fin (d+1)) :=
  make (m:=d) (i:=0) (proj z d ≫ₘ field i z) (vectorRow z d) (Fin.cons_zero ..)

theorem tab_base (d : ℕ) :
    tab z d ≫ₘ chart Fld (0 : Fin (d+1)) ≫ₘ projectiveMap Fld d = proj z d ≫ₘ field i z :=
  make_base ..

theorem tab_square (d : ℕ) :
    IsPullback (proj z d) (tab z d) (field i z)
      (chart Fld (0 : Fin (d+1)) ≫ₘ projectiveMap Fld d) := by
  refine IsPullback.mk' (tab_base z d).symm ?_ ?_
  · intro T u v h e
    apply AffineSpace.hom_ext h
    intro j
    have c := congrArg (fun w : T ⟶ Plane.C Fld (0 : Fin (d+1)) =>
      H4.LM.Segre.coord (k:=Fld) (m:=d) (i:=0) w j.succ) e
    rw [coord_comp,coord_comp,tab,coord_make,vectorRow,Fin.cons_succ] at c
    exact c
  · intro T u v h
    let g := AffineSpace.homOfVector u fun j : Fin d => H4.LM.Segre.coord v j.succ
    have hg : g ≫ₘ proj z d = u := AffineSpace.homOfVector_over ..
    refine ⟨g,hg,chart_ext (k:=Fld) (m:=d) (i:=0) ?_ ?_⟩
    · rw [Category.assoc,tab_base,← Category.assoc,hg,h]
    · intro l
      cases l using Fin.cases with
      | zero => rw [coord_self,coord_self]
      | succ j =>
        rw [coord_comp,tab,coord_make,vectorRow,Fin.cons_succ]
        exact AffineSpace.homOfVector_appTop_coord ..

variable {U : Scheme.{0}} {d : ℕ} {g : U ⟶ projectiveSpace Fld d} {p : U ⟶ z.Y}
  (sq : IsPullback g p (projectiveMap Fld d) (field i z))

def patchMap : A z d ⟶ U :=
  sq.lift (tab z d ≫ₘ chart Fld 0) (proj z d) (by rw [Category.assoc,tab_base])

theorem patch_base : patchMap z sq ≫ₘ p = proj z d := sq.lift_snd ..
theorem patch_coord : patchMap z sq ≫ₘ g = tab z d ≫ₘ chart Fld 0 := sq.lift_fst ..

theorem patch_open : IsOpenImmersion (patchMap z sq) := by
  have outer : IsPullback (patchMap z sq ≫ₘ p) (tab z d) (field i z)
      (chart Fld (0 : Fin (d+1)) ≫ₘ projectiveMap Fld d) := by
    rw [patch_base]
    exact tab_square z d
  have s := outer.of_right (patch_coord z sq) sq.flip
  exact MorphismProperty.of_isPullback s.flip (inferInstanceAs
    (IsOpenImmersion (chart Fld (0 : Fin (d+1)))))

theorem patch_tip [Flat p] [GeometricallyIntegral p] (x : z.Y) :
    patchMap z sq (tip z x d) = liftPoint p x := by
  have := patch_open z sq
  have := (rank z d).integral
  have h : patchMap z sq (tip z x d) ≤ liftPoint p x := by
    apply (le_lift _ _ _).mpr
    rw [← Scheme.Hom.comp_apply,patch_base,tip_over]
  refine (Specializes.antisymm h ?_).eq.symm
  obtain ⟨t,ht⟩ := Specializes.mem_open h (patchMap z sq).isOpenMap.isOpen_range
    (show patchMap z sq (tip z x d) ∈ Set.range (patchMap z sq) from ⟨_,rfl⟩)
  have le : t ≤ tip z x d := by
    apply (le_lift _ _ _).mpr
    rw [← patch_base z sq,Scheme.Hom.comp_apply,ht,Flag.projection]
  rw [← ht]
  exact Specializes.map le (patchMap z sq).continuous

theorem attach_tab (d : ℕ) :
    attach z d ≫ₘ tab z (d+1) = tab z d ≫ₘ Plane.put Fld (0 : Fin (d+1)) := by
  apply chart_ext (k:=Fld) (m:=d+1) (i:=(0 : Fin (d+1)).castSucc)
  · rw [Category.assoc,Category.assoc,Plane.put_base,tab_base]
    change attach z d ≫ₘ tab z (d+1) ≫ₘ chart Fld (0 : Fin (d+2)) ≫ₘ _ = _
    rw [tab_base,← Category.assoc,attach_over]
  · intro l
    cases l using Fin.lastCases with
    | last =>
      rw [Plane.last_zero,coord_comp,tab,coord_make,vectorRow,
        show Fin.last (d+1) = (Fin.last d).succ from rfl,Fin.cons_succ]
      exact attach_last z d
    | cast j =>
      rw [Plane.entry,coord_comp,tab,coord_make,tab,coord_make,vectorRow,vectorRow]
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        rw [show j.succ.castSucc = j.castSucc.succ from rfl,Fin.cons_succ,Fin.cons_succ]
        exact (attach_coord z d j.castSucc).trans (dif_pos j.isLt)

open H4.Stacks433 H4.Stacks433.Homogeneous
open H4.LM
theorem embedFace_base (d : ℕ) : embedFace z d ≫ₘ q i z = proj z d := by
  rw [embedFace,Category.assoc]
  exact insert_over z d

theorem embedFace_read (d : ℕ) :
    Taut.read (embedFace z d ≫ₘ vector z) =
      combination a.s i (proj z d ≫ₘ z.map) (pad z d) := by
  let k := insert z d ≫ₘ coeff z
  have base : k ≫ₘ (chosen i a).b = embedFace z d ≫ₘ t i z := by
    unfold k
    rw [embedFace,Category.assoc,Category.assoc,coeff,b,pullback.condition]
  have ebase : (embedFace z d ≫ₘ t i z) ≫ₘ project a.s = proj z d ≫ₘ z.map := by
    rw [Category.assoc,show t i z ≫ₘ project a.s = q i z ≫ₘ z.map from pullback.condition.symm,
      ← Category.assoc,embedFace_base]
  have val : (chosen i a).v = Taut.read (pullback.snd a.s.π Taut.bundle) :=
    standardChoice_read (i:=i) a.good
  have coords : k.appTop.hom ∘ AffineSpace.coord a.X = pad z d := funext (coord z d)
  have h := (chosen i a).coeff_pull k
  rw [base,ebase,val,coords,← Taut.read_comp,Category.assoc] at h
  exact h

theorem row_agrees (d : ℕ) :
    linear a.s i (proj z d ≫ₘ z.map) (Homogeneous.row (vectorRow z d)) =
      Homogeneous.row (Segre.coord (m:=15) (i:=0) (k:=Fld)
        (embedFace z d ≫ₘ pointAt z)) := by
  funext l x
  cases l using Fin.cases with
  | zero =>
    simp only [Homogeneous.linear,Fin.cons_zero,Homogeneous.row,vectorRow,Segre.coord_self]
  | succ l =>
    have e : Segre.coord (m:=15) (i:=0) (k:=Fld) (embedFace z d ≫ₘ pointAt z) l.succ =
        combination a.s i (proj z d ≫ₘ z.map) (pad z d) l := by
      rw [Segre.coord_comp,point_coord,← embedFace_read,Taut.read_comp]
      rfl
    simp only [Homogeneous.linear,Fin.cons_succ,Homogeneous.row,e,combination_apply,map_sum,map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    unfold padAt pad
    split
    · simp only [vectorRow]; rfl
    · simp

theorem patch_agrees {d : ℕ} {U : Scheme.{0}} {f : U ⟶ projectiveSpace Fld d} {p : U ⟶ z.Y}
    (sq : IsPullback f p (projectiveMap Fld d) (field i z))
    {g : U ⟶ projectiveSpace Fld 15}
    (hg : g ≫ₘ projectiveMap Fld 15 = f ≫ₘ projectiveMap Fld d)
    (e : Same (linear a.s i (p ≫ₘ z.map) (std f)) (std g)) :
    patchMap z sq ≫ₘ g = embedFace z d ≫ₘ pointAt z ≫ₘ Box.ι Fld := by
  apply Homogeneous.hom_ext
  · rw [Category.assoc,hg,sq.w,← Category.assoc,patch_base,Category.assoc,
      Category.assoc,point_base,← Category.assoc (embedFace z d),embedFace_base]
  have m := e.base (patchMap z sq)
  rw [linear_read,std_read,std_read,patch_coord,← Category.assoc,patch_base] at m
  have tabrow := chart_row (k:=Fld) (n:=d) (j:=0) (tab z d)
  have t : Segre.coord (k:=Fld) (m:=d) (i:=0) (tab z d) = vectorRow z d :=
    funext fun j => Segre.coord_make .. 
  rw [t] at tabrow
  have step := linear_same a.s (proj z d ≫ₘ z.map) i tabrow
  rw [row_agrees] at step
  rw [← Category.assoc (embedFace z d)]
  exact m.symm.trans (step.trans (chart_row (k:=Fld) (n:=15) (j:=0) _).symm)

abbrev planeSq (d : ℕ) := IsPullback.of_hasPullback (projectiveMap Fld (d+1)) (field i z)

theorem wall_tip (d : ℕ) (x : z.Y) :
    Plane.wallPoint (field i z) d x =
      patchMap z (planeSq z d) (attach z d (tip z x d)) := by
  let f := field i z
  have := Plane.wall_gi f d
  have : Flat (Plane.wall f d ≫ₘ Plane.baseMap f d) :=
    MorphismProperty.of_isPullback (Plane.wall_square f d) inferInstance
  have rel : patchMap z (Plane.wall_square f d) ≫ₘ Plane.wall f d =
      attach z d ≫ₘ patchMap z (planeSq z d) := by
    apply (planeSq z d).hom_ext
    · change (_ ≫ₘ Plane.wall f d) ≫ₘ Plane.coordMap f d =
        (attach z d ≫ₘ patchMap z (planeSq z d)) ≫ₘ Plane.coordMap f d
      have w : Plane.wall f d ≫ₘ Plane.coordMap f d =
          pullback.snd (Plane.coordMap f d) (Plane.incl Fld d) ≫ₘ Plane.incl Fld d :=
        pullback.condition
      rw [Category.assoc _ (Plane.wall f d),w,← Category.assoc (patchMap z _),patch_coord,
        Category.assoc (tab z d),Plane.chart_incl,Category.assoc (attach z d),
        show patchMap z (planeSq z d) ≫ₘ Plane.coordMap f d =
          tab z (d+1) ≫ₘ chart Fld 0 from patch_coord z (planeSq z d),
        ← Category.assoc (attach z d),attach_tab,Category.assoc]
      rfl
    · rw [Category.assoc,patch_base,Category.assoc,patch_base,attach_over]
  change Plane.wall f d (liftPoint (Plane.wall f d ≫ₘ Plane.baseMap f d) x) = _
  rw [← patch_tip z (Plane.wall_square f d),← Scheme.Hom.comp_apply,rel,Scheme.Hom.comp_apply]

#print axioms wall_tip

#print axioms patch_agrees
#print axioms patch_tip
#print axioms attach_tab
end H4.Work.T05.OnFiber.Compactification.Faces
end
