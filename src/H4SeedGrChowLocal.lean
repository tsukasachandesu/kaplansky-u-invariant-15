import H4SeedGrGysin

/-!
# 六段の各点の近傍で正の余次元が消える

Gr の標準座標の逆像から始めて、新しい列の全空間と独立な列の開部分へ
順に移す。局所消滅から大域消滅は推論しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

variable {X Y : Scheme.{0}}

def LocalVanishing (X : Scheme.{0}) : Prop :=
  ∀ x : X, ∃ (B : Scheme.{0}) (v : B ⟶ X), IsOpenImmersion v ∧ x ∈ Set.range v ∧ PositiveZero B

theorem local_fiber : LocalVanishing P := by
  intro x
  obtain ⟨e,u,hu⟩ := data.ι_jointly_surjective (toGr x)
  let f := ι e
  refine ⟨pullback f toGr,pullback.snd _ _,inferInstance,?_,?_⟩
  · rw [Scheme.Pullback.range_snd]
    exact ⟨u,hu⟩
  · intro d hd y hy
    have hz := PositiveZero.equiv
      (MvPolynomial.renameEquiv ℚ (Fintype.equivFin (W × U))).toRingEquiv
      (positiveZero_affine ℚ _)
    have hz' : PositiveZero chart := hz.restrict (AffineSpace.SpecIso (W × U) (.of ℚ)).hom
    have := LocallyOfFiniteType.isLocallyNoetherian toBase
    have : AlgebraicGeometry.IsNoetherian chart := ⟨⟩
    have e' := base_onto (IsPullback.of_hasPullback f toGr) d (hz'.degree_eq 0 hd)
    have h : prime 0 y ∈ degree (pullback f toGr) 0 d := ⟨_,single_hom hy,rfl⟩
    rw [e'] at h
    exact h

theorem local_open (f : Y ⟶ X) [IsOpenImmersion f] (h : LocalVanishing X) :
    LocalVanishing Y := by
  intro y
  obtain ⟨B,v,hv,hy,hb⟩ := h (f y)
  refine ⟨pullback v f,pullback.snd _ _,inferInstance,?_,hb.restrict (pullback.fst v f)⟩
  rwa [Scheme.Pullback.range_snd]

theorem local_total (hi : i.val < 6) (h : LocalVanishing z.Y) :
    LocalVanishing (totalSpace i z) := by
  intro y
  obtain ⟨B,v,hv,hy,hb⟩ := h (q i z y)
  let r := pullback.fst v (q i z)
  refine ⟨pullback v (q i z),pullback.snd _ _,inferInstance,?_,?_⟩
  · rwa [Scheme.Pullback.range_snd]
  have : Nonempty B := ⟨hy.choose⟩
  have : IsIntegral B := isIntegral_of_isOpenImmersion v
  have : AlgebraicGeometry.IsNoetherian B := noeth v
  have : AlgebraicGeometry.IsNoetherian (pullback v (q i z)) := noeth r
  have e := rank_change (rankTotal z hi) v
  have := e.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian r
  intro d hd x hx
  have g := graded_of_finiteType (r ≫ v ≫ z.down ≫ fieldMap)
  obtain ⟨c,hc,he⟩ := pull_onto r (conditions_of_geometricallyReduced _) g e.affine
    (d:=d) (y:=prime 0 x) ⟨_,single_hom hx,rfl⟩
  rw [hb.degree_eq 0 hd,AddSubgroup.mem_bot] at hc
  rw [← he,hc,map_zero]

theorem local_stage (n : ℕ) (hn : n ≤ 6) : LocalVanishing (stage n hn).Y := by
  induction n with
  | zero => exact local_fiber
  | succ n ih =>
    let k : I := ⟨n,by omega⟩
    let r := stage n (by omega)
    exact local_open (j k r) (local_total (i:=k) r hn (ih (by omega)))

theorem vanishes_on_patch {d : ℕ} (hd : 0 < d) (f : Y ⟶ X) [IsOpenImmersion f]
    (v : PositiveZero Y) {c : CH X 0} (h : c ∈ degree X 0 d) : openChow f 0 c = 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  have h' : openChow f 0 (cl 0 a) ∈ degree Y 0 d := by
    refine ⟨onOpen f a,?_,rfl⟩
    intro y hy
    rw [← flat_preimmersion_height f y]
    exact ha _ hy
  rw [v.degree_eq 0 hd] at h'
  exact h'

theorem zero_principal_local (hi : i.val < 6) (f : Y ⟶ z.Y) [IsOpenImmersion f]
    (v : PositiveZero Y) {c : H4.Generic.Cycles.Cycle (totalSpace i z)} (hc : Principal c) :
    openChow f 0 (linear (atZero z hi) c) = 0 := by
  obtain ⟨x,_,_,hs,_⟩ := hc
  have e : c = ∑ t ∈ c.support, Finsupp.single t (c t) := (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height _ t)
  have pos : 0 < d := by
    have h := Order.coheight_add_one_le (hs t (Finsupp.mem_support_iff.mp ht)).1
    rw [← hd] at h
    by_contra! h'
    simp [Nat.eq_zero_of_le_zero h'] at h
  rw [linear_single,map_zsmul,atZero,vanishes_on_patch pos f v
    ((zero_representative z hi t).choose_spec.2.1 _ hd.symm),smul_zero]

/-- 大域的な全空間の類から基底の開部分上への零切断。 -/
def zeroToOpen (hi : i.val < 6) (f : Y ⟶ z.Y) [IsOpenImmersion f] (v : PositiveZero Y) :
    CH (totalSpace i z) 0 →+ CH Y 0 :=
  descend (fun t => openChow f 0 (atZero z hi t)) (by
    intro c hc
    rw [← eval_linear]
    exact zero_principal_local z hi f v hc) (fun x => zero_zsmul x)

theorem zeroToOpen_pull (hi : i.val < 6) (f : Y ⟶ z.Y) [IsOpenImmersion f] (v : PositiveZero Y) :
    (zeroToOpen z hi f v).comp (rankTotal z hi).pull = openChow f 0 := by
  have := (rankTotal z hi).integral
  apply ext_prime
  intro y
  have e : (rankTotal z hi).pull (prime 0 y) = prime 0 (liftPoint (q i z) y) :=
    pull_prime _ (conditions_of_geometricallyReduced _) y
  rw [AddMonoidHom.comp_apply,e,zeroToOpen,descend_prime,atZero_full]

theorem zero_near (i : I) (hi : i.val < 6) :
    let r := stage i.val hi.le
    ∀ x : r.Y, ∃ (U : Scheme.{0}) (v : U ⟶ r.Y) (hv : IsOpenImmersion v),
      letI := hv
      x ∈ Set.range v ∧ ∃ back : CH (totalSpace i r) 0 →+ CH U 0,
        back.comp (rankTotal r hi).pull = openChow v 0 := by
  let r := stage i.val hi.le
  intro _ x
  obtain ⟨U,v,hv,hx,hu⟩ := local_stage i.val hi.le x
  exact ⟨U,v,hv,hx,zeroToOpen (i:=i) r hi v hu,zeroToOpen_pull (i:=i) r hi v hu⟩

#print axioms zero_near
#print axioms local_stage
#print axioms zero_principal_local
end H4.Work.T05.OnFiber
end
