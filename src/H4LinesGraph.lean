import H4LinesDirection

/-! # 独立六直線を普遍六平面の中の直線の塔に開埋め込みする -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.Generic.IncidenceChart H4.Stacks433.Two H4.Work.T05 H4.LM.Bertini
open H4.Stacks433.Homogeneous H4.Stacks433.Two.Six.Local
namespace Rays
attribute [local instance] MvPolynomial.gradedAlgebra
variable {T : Scheme.{0}}

private theorem local_to_global (s : T ⟶ Gr.scheme) (p : T ⟶ P) (c : T.OpenCover)
    (h : ∀ i : c.I₀, ∃ a : c.X i ⟶ B.Y,
      a ≫ₘ B.f = c.f i ≫ₘ s ∧ a ≫ₘ dir = c.f i ≫ₘ p) :
    ∃ a : T ⟶ B.Y, a ≫ₘ B.f = s ∧ a ≫ₘ dir = p := by
  choose a ha ea using h
  have overlap (i j : c.I₀) :
      pullback.fst (c.f i) (c.f j) ≫ₘ a i = pullback.snd (c.f i) (c.f j) ≫ₘ a j := by
    apply ray_ext
    · rw [Category.assoc,Category.assoc,ha,ha,← Category.assoc,
        pullback.condition,Category.assoc]
    · rw [Category.assoc,Category.assoc,ea,ea,← Category.assoc,
        pullback.condition,Category.assoc]
  refine ⟨c.glueMorphisms a overlap,?_,?_⟩
  · apply c.hom_ext
    intro i
    rw [← Category.assoc,Scheme.Cover.ι_glueMorphisms,ha]
  · apply c.hom_ext
    intro i
    rw [← Category.assoc,Scheme.Cover.ι_glueMorphisms,ea]

variable (A : Tuple 6)

/-- 同じ六平面内の i 番目の直線。 -/
theorem lift_ray (i : Fin 6) :
    ∃ a : D A ⟶ B.Y, a ≫ₘ B.f = spanMap A ∧ a ≫ₘ dir = j A ≫ₘ A.proj i := by
  apply local_to_global _ _ (cover A)
  intro k
  let s := leg A k ≫ₘ spanMap A
  apply local_to_global _ _ (Gr.cover.pullback₁ s)
  intro (r : Gr.cover.I₀)
  let l := pullback.fst s (Gr.cover.f r)
  let x := pullback.snd s (Gr.cover.f r) ≫ₘ Gr.part r
  have base : l ≫ₘ s = x ≫ₘ Gr.ι (Gr.perm r) := by
    unfold x; rw [Category.assoc]; exact pullback.condition
  have bh : IsBasis (x ≫ₘ Gr.ι (Gr.perm r)) ((localMatrix A k).map l.appTop.hom) := by
    rw [← base]
    intro Z f
    exact Gr.basis_comp (span_basis A k) l f
  let g := normalizedAt A (a:=k) l i
  have hcol : coord g = ((localMatrix A k).map l.appTop.hom).col i := by
    funext m
    simp only [g,normalizedAt,coord_comp]; rfl
  have hc : Contains (x ≫ₘ Gr.ι (Gr.perm r)) (coord g) := by
    rw [hcol]
    intro Z f e z h
    obtain ⟨v,_,hv⟩ := bh f e z h
    exact ⟨v.col i,congrArg (fun C : Matrix V IncidenceChart.U Γ(Z, ⊤) => C.col i) hv⟩
  obtain ⟨a,ha,ea⟩ := on_graph x g hc
  refine ⟨a,ha.trans base.symm,?_⟩
  change a ≫ₘ dir = l ≫ₘ leg A k ≫ₘ j A ≫ₘ A.proj i
  rw [ea]
  simp only [g,normalizedAt,Category.assoc,entry_eq]
  rw [← Category.assoc (onPatch A k),onPatch_eq,Category.assoc]

theorem lift_to_tower :
    ∃ a : D A ⟶ (tower 6).Y, a ≫ₘ root 6 = spanMap A ∧ a ≫ₘ forget A = j A := by
  choose v hv ev using lift_ray A
  obtain ⟨a,ha,ea⟩ := choose_rays (spanMap A) 6 v hv
  refine ⟨a,ha,A.unique _ _ ?_⟩
  intro i
  rw [Category.assoc,forget_proj,← Category.assoc,ea,ev]

def inclusion := (lift_to_tower A).choose

theorem base_eq : inclusion A ≫ₘ root 6 = spanMap A := (lift_to_tower A).choose_spec.1
theorem direction_eq : inclusion A ≫ₘ forget A = j A := (lift_to_tower A).choose_spec.2

instance open_inclusion : IsOpenImmersion (inclusion A) :=
  open_of_lift A (ground 6) (dim 6) _ _ (direction_eq A)

#check base_eq six
#check open_inclusion six
#print axioms open_inclusion
end Rays
end H4.Stacks433.EulerGeometry.Lines
end
