import H4EulerAxisEquation

/-! # 六平面上の射影束における十三本の超平面切断 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Homogeneous
open PointCut H4.Stacks433.EulerGeometry.LocalCut
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable (e : Adapted f)

abbrev paramAt (x : (bundle f).Y) := constAt (Split.scalar f) x
def ray (x : (bundle f).Y) (i : V) := planeVector (Split.project f) i x
def coord (x : (bundle f).Y) : V → LocalRing x := coords e (paramAt x) (ray x)
def sectionAt (i : V) : Values (bundle f).Y := fun x => coord e x (atIndex i)
def zeroSet : Set (bundle f).Y := {x | ∀ i ∈ cuts, ¬ IsUnit (sectionAt e i x)}

theorem ray_unit (x : (bundle f).Y) : ∃ i, IsUnit (ray x i) :=
  spans_vector (Ground.top f) x

theorem ray_iso (x : (bundle f).Y) : quadratic f (paramAt x) (ray x) = 0 := by
  have h := pair_zero (Split.project f) (Split.project f) rfl
  have eq (j : V) : constant (Split.project f ≫ₘ scalar₀) (coeff₀ j) x =
      paramAt x (coeff f j) := by
    rw [project_base,constant,Segre.read_spec]
    rfl
  rw [quadratic,Double.extended,QuadraticMap.weightedSumSquares_apply]
  refine Eq.trans ?_ (congrFun h x)
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.comp_apply,← eq j,smul_eq_mul]
  change _ = _ * ray x j * ray x j
  ring

theorem sections (i : V) : (hyperplane f).IsSection (sectionAt e i) := by
  apply Polar.sum_sections (a:=fun j x => paramAt x (transform e (atIndex i) j) * ray x j)
  intro j x
  have h : (hyperplane f).IsSection (fun y => ray y j) := by
    have v := regular_vector (Split.project f) j
    rw [Split.project,Line.pull_comp] at v
    exact v
  have v : GermAt x (fun y => paramAt y (transform e (atIndex i) j)) :=
    ⟨⊤,trivial,Segre.read (Split.scalar f) _,fun _ _ => rfl⟩
  simpa only [mul_assoc] using v.mul (h x)

theorem closed : IsClosed (zeroSet e) := by
  change IsClosed {x | ∀ i ∈ cuts, ¬ IsUnit (sectionAt e i x)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro _
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  have u : IsUnit (sectionAt e i x) := not_not.mp hx
  obtain ⟨U,hU,avoid⟩ := (Work.T04.Surface.data (sections e i) x u).avoids
  exact ⟨U,fun y hy bad => bad (avoid y hy),U.isOpen,hU⟩

#print axioms ray_iso
#print axioms sections
#print axioms closed

theorem coord_unit (x : (bundle f).Y) (h : x ∈ zeroSet e) :
    IsUnit (coord e x 0) := by
  let j := IsLocalRing.residue (LocalRing x)
  have nz : ∃ i, (j ∘ ray x) i ≠ 0 := by
    obtain ⟨i,u⟩ := ray_unit x
    exact ⟨i,(u.map j).ne_zero⟩
  have a := through e (j.comp (paramAt x)) (j ∘ ray x)
    (by rw [quadratic_map,ray_iso,map_zero]) nz (by
      intro i hi
      rw [← coords_map]
      exact not_not.mp (fun ne => h i hi ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp ne)))
  rw [← coords_map] at a
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp a.1

def Represents {T : Scheme.{0}} (t : T ⟶ (bundle f).Y) (v : V → Γ(T,⊤)) : Prop :=
  Homogeneous.Same (Homogeneous.row v) (planeVector (t ≫ₘ Split.project f))

theorem eval_coord [IsLocalRing R] {b : F →+* R} {t : Spec (.of R) ⟶ (bundle f).Y}
    {v : V → R} (h : t ≫ₘ Split.scalar f = spec b) (r : Represents t (gamma R ∘ v)) :
    ∃ u : Rˣ, atClosed t ∘ coord e (t (ptOf R)) = u.val • coords e b v := by
  rw [Represents,← read_vec] at r
  obtain ⟨u,eq⟩ := read_at_closed r
  have hr : atClosed t ∘ ray (t (ptOf R)) = u.val • v := funext eq
  refine ⟨u,?_⟩
  rw [coord,coords_map,paramAt,field_eval h,hr,coords,coords,mulVec_smul]

theorem field_zero {K : Type} [Field K] {b : F →+* K} (t : Spec (.of K) ⟶ (bundle f).Y)
    (h : t ≫ₘ Split.scalar f = spec b) :
    t (ptOf K) ∈ zeroSet e ↔ Represents t (gamma K ∘ b ∘ direction e) := by
  let x := t (ptOf K)
  let j := atClosed t
  constructor
  · intro a
    have nz : ∃ i, (j ∘ ray x) i ≠ 0 := by
      obtain ⟨i,u⟩ := ray_unit x
      exact ⟨i,(u.map j).ne_zero⟩
    have d := through e (j.comp (paramAt x)) (j ∘ ray x)
      (by rw [quadratic_map,ray_iso,map_zero]) nz (by
        intro i hi
        rw [← coords_map]
        by_contra hn
        exact a i hi (isUnit_of_map_unit j _ (isUnit_iff_ne_zero.mpr hn)))
    have eq : j.comp (paramAt x) = b := field_eval h
    rw [eq] at d
    rw [Represents,← read_vec]
    exact same_of_read (Units.mk0 _ d.1) (congrFun d.2.1)
  intro r i hi u
  obtain ⟨w,hw⟩ := eval_coord e h r
  have ne := (u.map j).ne_zero
  apply ne
  change (atClosed t ∘ coord e x) (atIndex i) = 0
  rw [hw,(bases e b).1,Pi.smul_apply,Pi.single_apply,if_neg,smul_zero]
  exact (show ∀ i ∈ cuts, atIndex i ≠ 0 by decide) i hi

#print axioms coord_unit
#print axioms field_zero

end H4.Stacks433.Two.Ground.AxisCut
end
