import H4EighthPlane

/-! # 基底変換した座標超平面の重複度と切断 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM (projectiveSpace projectiveMap)
open H4.LM.Segre H4.Work.T04.Hyperplane
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T05.OnFiber.Compactification.Faces
namespace H4.Work.FlagProbe.Plane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] {n : ℕ} {X Y B : Scheme.{0}}
  (j : Y ⟶ X) [IsClosedImmersion j] (g : X ⟶ projectiveSpace k (n+1))
  {a : Y ⟶ projectiveSpace k n} (sq : IsPullback j a g (incl k n))

include sq

theorem relative_ideal {U : X.Opens} (ha : IsAffineOpen U) {i : I n}
    (h : U ≤ patch g i.castSucc) :
    j.ker.ideal ⟨U,ha⟩ = Ideal.span {coeff g h (Fin.last (n+1))} := by
  let c := lift g h
  have hc : c ≫ₘ chart k i.castSucc = U.ι ≫ₘ g := lift_chart g h
  apply local_ideal j U ha (coord c (Fin.last (n+1)))
  · change (j ∣_ U).appTop (coord c _) = 0
    rw [← coord_comp]
    apply vanishes k _ _ ((j ⁻¹ᵁ U).ι ≫ₘ a)
    rw [Category.assoc,hc,← Category.assoc,morphismRestrict_ι,Category.assoc,sq.w,Category.assoc]
  · intro T v e
    have ez : coord (v ≫ₘ c) (Fin.last (n+1)) = 0 := (coord_comp ..).trans e
    let b := dropLast k i (v ≫ₘ c) ≫ₘ chart k i
    have eq : (v ≫ₘ U.ι) ≫ₘ g = b ≫ₘ incl k n := by
      unfold b
      rw [Category.assoc,Category.assoc,chart_incl,← Category.assoc (dropLast k i _),back _ _ _ ez,
        Category.assoc,hc]
    let H := isPullback_morphismRestrict j U
    have he := H.lift_fst v (sq.lift _ _ eq) (sq.lift_fst _ _ eq).symm
    exact ⟨_,he,fun d hd => (cancel_mono (j ∣_ U)).mp (hd.trans he.symm)⟩

theorem relative_kernel [IsIntegral Y] (y : Y) :
    RingHom.ker (j.stalkMap y).hom = Ideal.span {(sectionAt g (Fin.last (n+1))).eqn (j y)} := by
  let L := bundle g
  let s := sectionAt g (Fin.last (n+1))
  have H : ∃ i : I (n+1), ∃ h : L.U (j y) ≤ patch g i,
      s.coord (j y) = coeff g h (Fin.last (n+1)) := ⟨idx g _,le_rfl,rfl⟩
  obtain ⟨i,h,e⟩ := H
  cases i using Fin.lastCases with
  | last =>
    have m : g (j y) ∈ (chart k (Fin.last (n+1))).opensRange := h (L.mem _)
    rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply] at m
    exact (avoid_last k n (a y) m).elim
  | cast i =>
    obtain ⟨U,hU,hy,b⟩ := exists_isAffineOpen_mem_and_subset (L.mem (j y))
    change RingHom.ker (j.stalkMap y).hom = Ideal.span {s.eqn (j y)}
    rw [H4.LM.IAS.ker_germ j y ⟨U,hU⟩ hy,relative_ideal j g sq hU (b.trans h),
      Ideal.map_span,Set.image_singleton,Frames.Section.eqn,e]
    exact congrArg (fun t => Ideal.span {t}) (at_point g hy h b _)

omit [IsClosedImmersion j] in
/-- 超平面の逆像の台も同じ基底変換で決まる。 -/
theorem relative_zero (x : X) (bad : ¬ IsUnit ((sectionAt g (Fin.last (n+1))).eqn x)) :
    x ∈ Set.range j := by
  have m : x ∈ Set.range (pullback.fst g (incl k n)) := by
    rw [Scheme.Pullback.range_fst]
    exact outside k (g x) (fun hx => bad ((nonvanishing _ _ _).mpr hx))
  obtain ⟨u,rfl⟩ := m
  exact ⟨sq.isoPullback.inv u,by rw [← Scheme.Hom.comp_apply,sq.isoPullback_inv_fst]⟩

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [IsIntegral Y]
  [IsLocallyNoetherian B]
  (p : X ⟶ B) [Flat p] [GeometricallyIntegral p]
  [Flat (j ≫ₘ p)] [GeometricallyIntegral (j ≫ₘ p)]

theorem relative_cut (x : B) {f : B ⟶ Spec (.of k)}
    (hs : IsPullback g p (projectiveMap k (n+1)) f) :
    (bundle g).firstPrime 0 (liftPoint p x) = prime 0 (j (liftPoint (j ≫ₘ p) x)) := by
  let s := liftPoint p x
  let u := liftPoint (j ≫ₘ p) x
  let t := j u
  let l := sectionAt g (Fin.last (n+1))
  have ht : p t = x := projection (j ≫ₘ p) x
  have hu : IsUnit (l.eqn s) := by
    let b := make (i:=Fin.last (n+1)) f (fun _ => 1) rfl
    have e : (b ≫ₘ chart k (Fin.last (n+1))) ≫ₘ projectiveMap k (n+1) = 𝟙 B ≫ₘ f := by
      rw [Category.assoc,Category.id_comp]
      exact make_base ..
    let v := hs.lift _ _ e x
    have hv : p v = x := by unfold v; rw [← Scheme.Hom.comp_apply,hs.lift_snd]; rfl
    have h : v ∈ patch g (Fin.last (n+1)) := by
      refine ⟨b x,?_⟩
      exact congrArg (fun t : B ⟶ projectiveSpace k (n+1) => t x) (hs.lift_fst _ _ e).symm
    have le : v ≤ s := (le_lift _ _ _).mpr hv.le
    exact (nonvanishing _ _ _).mpr (le.mem_open (patch g _).isOpen h)
  have ker := relative_kernel j g sq u
  have m : l.eqn t ∈ IsLocalRing.maximalIdeal _ := by
    apply IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (j.stalkMap u).hom)
    rw [ker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have lt : t < s := by
    have le : t ≤ s := (le_lift _ _ _).mpr ht.le
    refine ⟨le,fun back => ?_⟩
    have eq : t = s := (Specializes.antisymm le back).eq.symm
    exact ((IsLocalRing.mem_maximalIdeal _).mp m) (eq.symm ▸ hu)
  have len : colength lt.le (l.eqn t) = 1 := by
    refine length_one j p u lt.le ((projection p x).trans ht.symm) ?_ _ ker
    exact (conditions_of_geometricallyReduced (j ≫ₘ p)).localFiber _ (by
      rw [show (j ≫ₘ p) u = x from ht])
  have adj : t ⋖ s := cover_of_colength lt m (by rw [len]; decide)
  have only (y : X) (hy : y ⋖ s) (ne : y ≠ t) : IsUnit (l.eqn y) := by
    by_contra bad
    obtain ⟨v,rfl⟩ := relative_zero j g sq y bad
    have hv : (j ≫ₘ p) v ≤ x := by
      have le : p (j v) ≤ p s := Specializes.map hy.1.le p.continuous
      rwa [show p s = x from projection _ _] at le
    have le : j v ≤ t := Specializes.map ((le_lift _ _ _).mpr hv) j.continuous
    exact hy.2 ⟨le,fun r => ne (Specializes.antisymm le r).eq.symm⟩ lt
  have cyc : (l.data s hu).cycle = Finsupp.single t 1 := by
    ext y
    by_cases e : y = t
    · subst y
      rw [CutData.atPoint _ adj,Finsupp.single_eq_same]
      change ((colength lt.le (l.eqn t)).toNat : ℤ) = 1
      rw [len]; rfl
    rw [Finsupp.single_eq_of_ne e]
    by_cases hy : y ⋖ s
    · rw [CutData.atPoint _ hy]
      have one : Ideal.span {(l.data s hu).eqn y} = ⊤ := Ideal.span_singleton_eq_top.mpr (only y hy e)
      simp [colength,one]
    exact (l.data s hu).away hy
  rw [← (bundle g).firstPrime_eq 0 l hu,CutData.classOf,cyc]
  rfl

#print axioms relative_kernel
#print axioms relative_cut
end H4.Work.FlagProbe.Plane
end
