import H4EighthGenericClosure

/-! # 無限遠の被約境界と斉次超平面の比較 -/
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
open Compactification (affine projective homogeneous O1 X0 infinity boundary)
variable {i : I} {a : Level i.val} (z : StageOver a)

theorem edge_reduced : AlgebraicGeometry.IsReduced (infinity z) := by
  let J := Compactification.infinityIdeal z
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ J.subschemeCover.openCover).mpr
  intro U
  change (Compactification.closure z).affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(Compactification.closure z,U) ⧸ J.ideal U)))
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem edge_zero (hi : i.val < 6) (x : infinity z) :
    ((X0 z).pull (edge z)).eqn x = 0 := by
  have := edge_reduced z
  let s := (X0 z).pull (edge z)
  let L := (O1 z).pull (edge z)
  have hn (y : infinity z) : ¬ IsUnit (s.eqn y) := by
    intro hu
    have hv : IsUnit ((X0 z).eqn (edge z y)) := by
      rw [show s = (X0 z).pull (edge z) from rfl,Frames.Section.pull_eqn] at hu
      exact (isUnit_map_iff ((edge z).stalkMap y).hom _).mp hu
    exact (Compactification.outside_iff z _).mpr ⟨y,rfl⟩
      (Compactification.Chart.affine_of_head z hi _ ((nonvanishing _ _ _).mp hv))
  have zero : s.coord x = 0 := by
    apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot
    apply le_bot_iff.mp
    intro y hy
    have hx : y ∈ L.U x := (infinity z).basicOpen_le (s.coord x) hy
    have hh := ((infinity z).mem_basicOpen (s.coord x) y hx).mp hy
    rw [s.change x y y hx (L.mem y)] at hh
    exact False.elim (hn y (isUnit_of_mul_isUnit_right hh))
  change (infinity z).presheaf.germ _ x (L.mem x) (s.coord x) = _
  rw [zero,map_zero]

theorem wall_kernel (y : projectiveSpace K 5) :
    RingHom.ker ((Plane.incl K 5).stalkMap y).hom =
      Ideal.span {(lastSection K).eqn (Plane.incl K 5 y)} := by
  have sq : IsPullback (Plane.incl K 5) (𝟙 _) (𝟙 _) (Plane.incl K 5) := by
    refine IsPullback.mk' (by simp) ?_ ?_
    · intro T f g _ h; simpa using h
    · intro T f g h
      refine ⟨g,?_,Category.comp_id _⟩
      rwa [Category.comp_id,eq_comm] at h
  exact Plane.relative_kernel _ _ sq y

theorem wall_factor {T : Scheme.{0}} (f : T ⟶ sixPlane K) [QuasiCompact f]
    (hz : ∀ x, ((lastSection K).pull f).eqn x = 0) :
    ∃ v : T ⟶ projectiveSpace K 5, v ≫ₘ Plane.incl K 5 = f := by
  have le : (Plane.incl K 5).ker ≤ f.ker := by
    intro U
    rw [f.ker_apply]
    intro s hs
    apply RingHom.mem_ker.mpr
    apply TopCat.Presheaf.section_ext T.sheaf
    intro x hx
    rw [map_zero]
    have h := hz x
    rw [Frames.Section.pull_eqn] at h
    have neu : ¬ IsUnit ((lastSection K).eqn (f x)) := by
      intro hu
      have w := hu.map (f.stalkMap x).hom
      rw [h] at w
      exact not_isUnit_zero w
    obtain ⟨y,hy⟩ := Plane.outside K (f x) (fun ht => neu ((nonvanishing _ _ _).mpr ht))
    have mem : ∀ (t : sixPlane K) (ht : t ∈ U.1), t ∈ Set.range (Plane.incl K 5) →
        (sixPlane K).presheaf.germ U.1 t ht s ∈ Ideal.span {(lastSection K).eqn t} := by
      rintro _ ht ⟨v,rfl⟩
      rw [← wall_kernel,H4.LM.IAS.ker_germ _ _ U ht]
      exact Ideal.mem_map_of_mem _ hs
    have sub : Ideal.span {(lastSection K).eqn (f x)} ≤ RingHom.ker (f.stalkMap x).hom :=
      (Ideal.span_singleton_le_iff_mem _).mpr h
    have r := RingHom.mem_ker.mp (sub (mem (f x) hx ⟨y,hy⟩))
    rw [Scheme.Hom.germ_stalkMap_apply] at r
    exact r
  exact ⟨IsClosedImmersion.lift _ _ le, IsClosedImmersion.lift_fac ..⟩

theorem wall_change (K : Type) [Field K] :
    Nonempty (Frames.FrameChange (bundle (Plane.incl K 5))
      (bundle (𝟙 (projectiveSpace K 5)))) := by
  refine change_of_sections (fun j : Fin 6 => sectionAt (Plane.incl K 5) j.castSucc)
    (sectionAt (𝟙 (projectiveSpace K 5))) (std_spans _) ?_
  apply Same.localize (H4.LM.ProjectiveBaseChange.chartOpenCover K 5)
  intro i
  change Fin 6 at i
  let j : Plane.C K i ⟶ projectiveSpace K 5 := H4.LM.Segre.chart K i
  let d := 𝟙 (Plane.C K i)
  have hi := chart_row (k:=K) (n:=6) (j:=i.castSucc) (d ≫ₘ Plane.put K i)
  have lo := chart_row (k:=K) (n:=5) (j:=i) d
  have eq : (d ≫ₘ Plane.put K i) ≫ₘ H4.LM.Segre.chart K i.castSucc =
      j ≫ₘ Plane.incl K 5 := by rw [show d = 𝟙 _ from rfl,Category.id_comp,Plane.chart_incl]
  rw [eq] at hi
  have ec : d ≫ₘ H4.LM.Segre.chart K i = j := Category.id_comp _
  rw [ec] at lo
  intro x
  change ↥(Plane.C K i) at x
  obtain ⟨a,ha⟩ := hi x
  obtain ⟨b,hb⟩ := lo.symm x
  refine ⟨a*b,fun l => ?_⟩
  change read j (std (Plane.incl K 5)) l.castSucc x =
    (a*b).val * read j (std (𝟙 (projectiveSpace K 5))) l x
  erw [std_read,std_read,Category.comp_id,ha,Units.val_mul,mul_assoc,← hb]
  unfold row
  rw [Plane.entry]

theorem compose_change {T : Scheme.{0}} {L M N : Frames T}
    (a : Frames.FrameChange L M) (b : Frames.FrameChange M N) :
    Nonempty (Frames.FrameChange L N) := by
  refine ⟨⟨fun x => a.scale x * b.scale x,?_⟩⟩
  intro x y h
  rw [Units.val_mul,Units.val_mul,map_mul,← mul_assoc,a.law h,mul_right_comm,
    b.law h,mul_assoc,mul_comm (germ h _)]

theorem boundary_iso (hi : i.val < 6) (c : Spec (.of K) ⟶ z.Y) [IsPreimmersion c]
    (g : sixPlane K ⟶ Compactification.closure z)
    (sq : IsPullback g (projectiveMap K 6) (projective z) c)
    (coord : ∀ x, Associated (((X0 z).pull g).eqn x) ((lastSection K).eqn x)) :
    ∃ e : projectiveSpace K 5 ≅ pullback c (p z),
      Plane.incl K 5 ≫ₘ g = e.hom ≫ₘ pullback.snd c (p z) ≫ₘ edge z := by
  have : IsPreimmersion g := MorphismProperty.of_isPullback sq.flip inferInstance
  let h := Plane.incl K 5 ≫ₘ g
  have range : Set.range h ⊆ Set.range (edge z) := by
    rintro _ ⟨x,rfl⟩
    apply (Compactification.outside_iff z _).mp
    intro hx
    have u := (X0 z).pull_unit g (Plane.incl K 5 x) (Compactification.unit_affine z _ hx)
    exact Plane.avoid_last K 5 x ((nonvanishing (𝟙 (projectiveSpace K 6)) (Fin.last 6) (Plane.incl K 5 x)).mp
      ((coord _).isUnit_iff.mp u))
  let k := pullback.fst h (edge z)
  have : Surjective k := by
    rw [surjective_iff,← Set.range_eq_univ,show k = pullback.fst h (edge z) from rfl,
      Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun x => range ⟨x,rfl⟩
  have : IsIso k := isIso_of_isClosedImmersion_of_surjective k
  let d := inv k ≫ₘ pullback.snd h (edge z)
  have de : d ≫ₘ edge z = h := by
    unfold d
    rw [Category.assoc,← pullback.condition]
    exact IsIso.inv_hom_id_assoc k h
  have dp : projectiveMap K 5 ≫ₘ c = d ≫ₘ p z := by
    change _ = d ≫ₘ edge z ≫ₘ projective z
    rw [← Category.assoc d,de,show h = Plane.incl K 5 ≫ₘ g from rfl,Category.assoc,sq.w,
      ← Category.assoc (Plane.incl K 5),Plane.over_base]
  let u := pullback.lift (projectiveMap K 5) d dp
  let j := pullback.snd c (p z)
  let m := j ≫ₘ edge z
  have um : u ≫ₘ m = h := by
    rw [show m = j ≫ₘ edge z from rfl,← Category.assoc,show u ≫ₘ j = d from pullback.lift_snd ..,de]
  let t := sq.lift m (pullback.fst c (p z))
    (by rw [show m = j ≫ₘ edge z from rfl,Category.assoc]; exact pullback.condition.symm)
  have tg : t ≫ₘ g = m := sq.lift_fst ..
  have : AlgebraicGeometry.IsNoetherian (pullback c (p z)) := Diagonal.noeth (pullback.fst c (p z))
  have zero (x : ↥(pullback c (p z) : Scheme.{0})) : ((lastSection K).pull t).eqn x = 0 := by
    have assoc := Associated.map (t.stalkMap x).hom (coord (t x))
    rw [Frames.Section.pull_eqn]
    apply assoc.eq_zero_iff.mp
    rw [← Frames.Section.pull_eqn]
    change ((X0 z).pull (t ≫ₘ g)).eqn x = 0
    rw [tg]
    change (((X0 z).pull (edge z)).pull j).eqn x = 0
    rw [Frames.Section.pull_eqn,edge_zero z hi,map_zero]
  obtain ⟨v,hv⟩ := wall_factor t zero
  have vh : v ≫ₘ h = m := by
    rw [show h = Plane.incl K 5 ≫ₘ g from rfl,← Category.assoc,hv,tg]
  have uv : u ≫ₘ v = 𝟙 _ := by
    apply (cancel_mono h).mp
    rw [Category.assoc,vh,um,Category.id_comp]
  have vu : v ≫ₘ u = 𝟙 _ := by
    apply (cancel_mono m).mp
    rw [Category.assoc,um,vh,Category.id_comp]
  exact ⟨⟨u,v,uv,vu⟩,um.symm⟩

theorem homogeneous_fiber (hi : i.val < 6) {D : Scheme.{0}} [IsIntegral D]
    (r : D ⟶ z.Y) [IsClosedImmersion r] : HomogeneousFiber z r := by
  let c := H4.Generic.eta D ≫ₘ r
  obtain ⟨g,sq,⟨tr⟩,coord⟩ := six_fiber z c hi
  obtain ⟨e,ep⟩ := boundary_iso z hi c g sq coord
  have eq : Plane.incl D.functionField 5 ≫ₘ g = e.hom ≫ₘ incl r (p z) ≫ₘ toClosure z r := by
    have snd : incl r (p z) ≫ₘ jD z r = pullback.snd c (p z) := by
      open H4.Generic in
        simp [c,jD,H4.Generic.Cycles.incl,slice,pullback.map]
    rw [toClosure,← Category.assoc (incl r (p z)),snd]
    exact ep
  refine ⟨g,sq,e,eq,?_,coord _⟩
  obtain ⟨ch⟩ := H4.Work.T09.Direct.pull_change (Plane.incl D.functionField 5) tr
  have h : ((O1 z).pull g).pull (Plane.incl D.functionField 5) = (fiberLine z r).pull e.hom := by
    change (O1 z).pull (Plane.incl D.functionField 5 ≫ₘ g) = _
    rw [eq]
    rfl
  rw [h,Compactification.bundle_pull,Category.comp_id] at ch
  obtain ⟨w⟩ := wall_change D.functionField
  exact compose_change ch w

theorem infinity_charts : InfinityCharts := by
  intro i hi D _ r _
  exact homogeneous_fiber (i:=i) (stage i.val hi.le) hi r

theorem infinity_cuts : InfinitySteps := infinity_steps infinity_charts

#print axioms homogeneous_fiber
#print axioms infinity_charts
#print axioms infinity_cuts

#print axioms boundary_iso
#print axioms wall_change
#print axioms edge_zero
#print axioms wall_factor
end H4.Work.T05.OnFiber.Projective
end
