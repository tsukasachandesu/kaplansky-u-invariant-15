import H4Eq9Twelve
import H4Eq9DirFrame
import H4EulerPolarPlane

/-! # 式 (9)　標準枠への所属を列の選択の間保存する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Kap15
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.Work.T17 H4.Work.T10.Family
open H4.Work.T05 H4.Work.T04 H4.LM H4.LM.Bertini
open H4.Stacks433.Eq9Dir H4.Stacks433.Two.Ground H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {F : Type} [Field F] {f : K₀ →+* F} {X Y : Scheme.{0}}

abbrev basisAt (g : X ⟶ model f) (x : X) (c : GrChart f) (h : g x ∈ c.dom) :=
  (c.frame (g x) h).map (g.stalkMap x).hom

def inside (g : X ⟶ model f) (v : Vec X) : Prop :=
  ∀ x (c : GrChart f) (h : g x ∈ c.dom), ∃ u, (fun j => v j x) = basisAt g x c h *ᵥ u

theorem inside_pull {g : X ⟶ model f} {v : Vec X} (h : inside g v) (a : Y ⟶ X) :
    inside (a ≫ₘ g) (Homogeneous.read a v) := by
  intro x c hx
  obtain ⟨u,e⟩ := h (a x) c hx
  refine ⟨(a.stalkMap x).hom ∘ u,?_⟩
  funext j
  change (a.stalkMap x).hom (v j (a x)) = _
  rw [show v j (a x) = _ from congrFun e j,RingHom.map_mulVec]
  have m : basisAt (a ≫ₘ g) x c hx = (basisAt g (a x) c hx).map (a.stalkMap x).hom := by
    ext i l
    simp only [basisAt,Matrix.map_apply,Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
    rfl
  rw [m]

theorem inside_sub {g : X ⟶ model f} {v : Vec X} {n : ℕ} (a b : Fin n → Vec X)
    (hv : inside g v) (ha : ∀ i, inside g (a i)) : inside g (project a b v) := by
  intro x c hx
  obtain ⟨u,e⟩ := hv x c hx
  choose w hw using fun i => ha i x c hx
  let r := fun i => EulerGeometry.Polar.form (b i) v x
  refine ⟨u - ∑ i, r i • w i,?_⟩
  rw [Matrix.mulVec_sub,Matrix.mulVec_sum,← e]
  funext j
  simp only [project,Pi.sub_apply,Finset.sum_apply,Matrix.mulVec_smul,← hw,Pi.smul_apply,smul_eq_mul,r,mul_comm]

def planeLaw (f : K₀ →+* F) : LinearRule (model f) where
  holds := inside
  pull := inside_pull
  sub := inside_sub

theorem basis_expression {g : X ⟶ model f} (v : Vec X) (hv : inside g v)
    (x : X) (c : GrChart f) (h : g x ∈ c.dom) :
    (fun j => v j x) = basisAt g x c h *ᵥ fun i => v (c.e (.inl i)) x := by
  obtain ⟨u,e⟩ := hv x c h
  have p : Gr.rows c.e (basisAt g x c h) = 1 := by
    change (Gr.rows c.e (c.frame (g x) h)).map (g.stalkMap x).hom = _
    rw [c.pivot,Matrix.map_one _ (map_zero _) (map_one _)]
  have z : (fun i => v (c.e (.inl i)) x) = Gr.rows c.e (basisAt g x c h) *ᵥ u :=
    funext fun i => congrFun e (c.e (.inl i))
  rw [p,Matrix.one_mulVec] at z
  rw [z]; exact e

theorem columns_expression {g : X ⟶ model f} (A : Rows X (Fin 6))
    (ha : ∀ i, inside g (A.a i)) (x : X) (c : GrChart f) (h : g x ∈ c.dom) :
    A.cols x = basisAt g x c h * Gr.rows c.e (A.cols x) := by
  ext v i
  exact congrFun (basis_expression _ (ha i) x c h) v

open Two.Ground.Split in
theorem universal_inside (g : X ⟶ model f) (a : X ⟶ plane.closure)
    (base : (a ≫ₘ closure.f) ≫ₘ Gr.groundPlane = g ≫ₘ toGrass f) :
    inside g (planeVector a) := by
  intro x c hx
  let b := a ≫ₘ plane.homogeneous
  let W := Hyperplane.chartAt b x
  have hw : x ∈ W := (Hyperplane.exists_chart b x).choose_spec
  let j := W.fromSpecStalkOfMem x hw
  let r := Spec.map (g.stalkMap x) ≫ₘ c.dom.fromSpecStalkOfMem (g x) hx
  have e : j ≫ₘ ((W.ι ≫ₘ a ≫ₘ closure.f) ≫ₘ Gr.groundPlane) = (r ≫ₘ c.y) ≫ₘ Gr.ι c.e := by
    rw [Category.assoc W.ι,base,← Category.assoc j,Category.assoc r,← c.h,← Category.assoc r]
    rw [show j ≫ₘ W.ι = X.fromSpecStalk x from Scheme.Opens.fromSpecStalkOfMem_ι _ _ _]
    dsimp only [r]
    rw [Category.assoc (Spec.map _),Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc]
  have le : W ≤ Hyperplane.patch b (Hyperplane.idx b x) := le_rfl
  obtain ⟨v,hv⟩ := chart_contains a le j c.e _ e
  let φ := (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom.hom
  have l (i) : φ (j.appTop (Segre.coord (Hyperplane.lift b le) i.succ)) = planeVector a i x := by
    dsimp only [φ,j]
    rw [stalk_section,Iso.inv_hom_id_apply]
    exact chart_germ a x hw le_rfl i
  have m : (Gr.frame c.e (r ≫ₘ c.y)).map φ = basisAt g x c hx := by
    rw [Gr.frame_comp]
    ext i k
    change φ (r.appTop (Gr.frame c.e c.y i k)) = _
    dsimp only [r,φ]
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,stalk_section,
      ← CommRingCat.comp_apply,Scheme.ΓSpecIso_naturality,CommRingCat.comp_apply,Iso.inv_hom_id_apply]
    rfl
  refine ⟨φ ∘ v,?_⟩
  funext i
  have hi := congrArg φ (congrFun hv i)
  rw [RingHom.map_mulVec,m] at hi
  exact (l i).symm.trans hi

theorem six_column (f : K₀ →+* F) : ∃ v : Vec (Two.Ground.bundle f).Y,
    (∀ j, (hyperplane f).IsSection (v j)) ∧ Spans v ∧ inside (Two.Ground.bundle f).f v := by
  refine ⟨Split.planeVector (Split.project f),?_,Split.spans_vector (Two.Ground.top f),?_⟩
  · intro j
    have h := Split.regular_vector (Split.project f) j
    rw [Split.project,Line.pull_comp] at h
    exact h
  apply universal_inside
  rw [Split.project,Category.assoc]
  change (Two.Ground.top f ≫ₘ space.f) ≫ₘ Gr.groundPlane = _
  rw [(Two.Ground.square f).w,Category.assoc]

#print axioms inside_pull
#print axioms inside_sub
#print axioms basis_expression
#print axioms columns_expression
#print axioms universal_inside
#print axioms six_column
end H4.Stacks433.Eq9
end
