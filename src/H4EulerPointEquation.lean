import H4EulerPointStalk

/-! # 六本の直線の局所方程式

二直線の直交関係を反復積に引き戻す。茎とその任意の剰余体で成り立つ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.EulerGeometry.Rays H4.Work.T17
variable {F : Type} [Field F] {f : K₀ →+* F}
    {D : Source (Family.proj f)} {r : Col → (D.Y ⟶ (bundle f).Y)}
    (p : ProductOver (bundle f) D r) (c : Scales f)

include p

theorem ground_at (i : Col) :
    here r i ≫ₘ closure.f = D.f ≫ₘ groundProjection f := by
  rw [here,Split.project,Category.assoc,Category.assoc (Ground.top f),
    ← Category.assoc (r i)]
  change (r i ≫ₘ Ground.top f) ≫ₘ space.f = _
  rw [Category.assoc,(Ground.square f).w,← Category.assoc,p.base]

theorem scalar_at (x : D.Y) (i : Col) (j : V) :
    constant (here r i ≫ₘ Split.scalar₀) (coeff₀ j) x =
      constAt (baseMap D) x (coeff f j) := by
  have e : here r i ≫ₘ Split.scalar₀ = baseMap D ≫ₘ Spec.map (CommRingCat.ofHom f) := by
    rw [here,Category.assoc,Split.project_base,← Category.assoc,Split.scalar,
      ← Category.assoc,p.base]
  rw [e,constant,Segre.read_spec]
  rfl

theorem orthogonal (x : D.Y) (i j : Col) :
    ∑ k, constAt (baseMap D) x (coeff f k) * raw r x i k * raw r x j k = 0 := by
  have e := Split.pair_zero (here r i) (here r j) ((ground_at p i).trans (ground_at p j).symm)
  refine Eq.trans ?_ (congrFun e x)
  apply Finset.sum_congr rfl
  intro k _
  rw [← scalar_at p x i k]
  rfl

theorem quad_stalk (x : D.Y) (i : Col) :
    Column.quad (Scales.rest f (constAt (baseMap D) x)) (columns r c x i) = 0 := by
  refine (c.quad (constAt (baseMap D) x) (raw r x i)).symm.trans ?_
  simpa only [pow_two,mul_assoc] using orthogonal p x i i

theorem pair_stalk (x : D.Y) (i j : Col) :
    Column.pair (Scales.rest f (constAt (baseMap D) x)) (columns r c x i) (columns r c x j) = 0 := by
  exact (c.polar (constAt (baseMap D) x) (raw r x i) (raw r x j)).symm.trans (by
    rw [orthogonal p,mul_zero])

omit p in
theorem unit_coord (r : Col → (D.Y ⟶ (bundle f).Y)) (x : D.Y) (i : Col) :
    ∃ k, IsUnit (raw r x i k) := by
  have h := Split.spans_vector (r i ≫ₘ Ground.top f)
  rw [Category.assoc] at h
  exact h x

#print axioms orthogonal
#print axioms pair_stalk
#print axioms quad_stalk

omit p in
theorem Column.quad_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (d : Fin 3 → R) (u : Column R) :
    Column.quad (g ∘ d) (Column.map g u) = g (Column.quad d u) := by
  simp [Column.quad,Column.map]

omit p in
theorem Column.pair_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (d : Fin 3 → R) (u v : Column R) :
    Column.pair (g ∘ d) (Column.map g u) (Column.map g v) = g (Column.pair d u v) := by
  simp only [Column.pair,Column.map,Function.comp_apply,map_sum,map_mul,map_add,map_ofNat]

theorem axis_of_zero {K : Type} [Field K] (x : D.Y) (g : LocalRing x →+* K)
    (zero : ∀ a ∈ Slot.all, g (a.eqn (columns r c x a.col)) = 0) (i : Col) :
    ∃ w : Kˣ, Column.map g (columns r c x i) = Column.mul w.val (Column.axis K i) := by
  let d := Scales.rest f (constAt (baseMap D) x)
  let v j := Column.map g (columns r c x j)
  have nz (j : Col) (e : (v j).x = 0) (s : (v j).y = 0) (t : (v j).z = 0) : False := by
    have h : c.read (g.comp (constAt (baseMap D) x)) (g ∘ raw r x j) = v j :=
      c.read_map _ _ _
    have y : g ∘ raw r x j = 0 := by
      apply c.ext (g.comp (constAt (baseMap D) x))
      · exact ((congrArg Column.x h).trans e).trans (by funext k; simp [Scales.X])
      · exact ((congrArg Column.y h).trans s).trans (by funext k; simp [Scales.Y])
      · exact fun k => congrFun ((congrArg Column.z h).trans t) k
    obtain ⟨k,hk⟩ := unit_coord r x j
    exact (hk.map g).ne_zero (congrFun y k)
  have hd : (g ∘ d) 0 ≠ 0 := ((g.comp (constAt (baseMap D) x)).injective.ne
    (coeff_ne f (last 0))).trans_eq (map_zero _)
  have z := Column.concentrated hd v nz
    (fun j => by unfold v; rw [Column.quad_map,quad_stalk p c,map_zero])
    (fun j k => by unfold v; rw [Column.pair_map,pair_stalk p c,map_zero])
    (fun a ha => (a.eqn_map g _).trans (zero a ha)) i
  exact ⟨(isUnit_iff_ne_zero.mpr z.1).unit,z.2⟩

#print axioms axis_of_zero

theorem zeros {u : Spec (.of F) ⟶ D.Y}
    (hu : Realizes r (RingHom.id F) (c.axes (RingHom.id F)) u)
    (x : D.Y) (h : ∀ a ∈ Slot.all, ¬ IsUnit (a.eqn (columns r c x a.col))) :
    x = u (ptOf F) := by
  let K : Type := D.Y.residueField x
  let t : Spec (.of K) ⟶ D.Y := D.Y.fromSpecResidueField x
  let b : F →+* K := (Spec.preimage (t ≫ₘ baseMap D)).hom
  have eq : t ≫ₘ baseMap D = spec b := (Spec.map_preimage _).symm
  have et : t (ptOf K) = x := Scheme.fromSpecResidueField_apply _ _
  have htt : Realizes r b (c.axes b) t := by
    apply columns_axis _ _ eq
    apply axis_of_zero p c
    intro a ha
    by_contra nz
    have v := (isUnit_map_iff (atClosed t) _).mp (isUnit_iff_ne_zero.mpr nz)
    rw [et] at v
    exact h a ha v
  have he : t = spec b ≫ₘ u := by
    apply axis_ext p c _ htt
    have d := on_spec hu b
    simp only [Scales.axes_map,RingHom.comp_id] at d
    exact d
  rw [← et,he,Scheme.Hom.comp_apply]
  exact congrArg u (Subsingleton.elim _ _)

#print axioms zeros

end H4.Stacks433.Two.Ground.PointCut
end
