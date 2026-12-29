import H4EulerPointSections

/-! # 上の六つの商束類の積

各直線を 13 回から 8 回まで切る。共通零点は指定した有理点で、
最後の六つの切断だけが二重となる。整数係数の交点次数は 64。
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
attribute [local instance] noethStage stageIntegral rootsChar

include p in
theorem top_cut {u : Spec (.of F) ⟶ D.Y}
    (hu : Realizes r (RingHom.id F) (c.axes (RingHom.id F)) u) (m : ℤ) :
    letI := charZero_stage f
    Rays.powers (bundle f) D r m (hyperplane f) (fun i => 5 + (8-i.val))
      (prime m (genericPoint D.Y)) = (64 : ℤ) • prime m (u (ptOf F)) := by
  have := charZero_stage f
  have := source_noetherian (Family.proj f) D
  let z := u (ptOf F)
  have reg : IsRegularLocalRing (LocalRing z) :=
    Hironaka.isRegularLocalRing_stalk_of_smooth (D.f ≫ₘ Family.proj f) z
  have hd : IsUnit (Scales.rest f (constAt (baseMap D) z) 0) :=
    (isUnit_iff_ne_zero.mpr (coeff_ne f (last 0))).map (constAt (baseMap D) z)
  have h := chain (F:=F) (T:=D.Y) (z:=z) (d:=Scales.rest f (constAt (baseMap D) z))
    (columns r c z) (cut c r) (fun _ => rfl) hd
    (quad_stalk p c z) (axis_units c r hu) (separate c r p hu)
  have e := LocalCut.at_only_zero (ι:=Slot) (X:=D.Y) (z:=z) D.qp
    (fun a => lineAt r a.col) (cut c r) (sections c r) m (entry (columns r c z))
    Slot.weight Slot.positive Slot.all h (zeros p c hu)
  have w := Rays.by_columns (bundle f) D r m (hyperplane f) Slot.col Slot.all Slot.count
  rw [← w]
  rw [Slot.multiplicity] at e
  exact e

#print axioms top_cut

theorem center_push {u : Spec (.of F) ⟶ D.Y}
    (hu : u ≫ₘ baseMap D = spec (RingHom.id F)) :
    residueDegree (Family.proj f) (D.f (u (ptOf F))) = 1 ∧
      sendAt 0 D (prime 0 (u (ptOf F))) = prime 0 (D.f (u (ptOf F))) := by
  have h : u ≫ₘ baseMap D = 𝟙 _ := hu.trans (Spec.map_id _)
  have : SurjectiveOnStalks (u ≫ₘ baseMap D) := by rw [h]; infer_instance
  have hd := EulerGeometry.degree_one (baseMap D) u (ptOf F)
  rw [baseMap,Cycles.residueDegree_comp] at hd
  exact ⟨Nat.eq_one_of_mul_eq_one_right hd,
    push_one_at 0 _ _ _ (Nat.eq_one_of_mul_eq_one_left hd)⟩

abbrev op (f : K₀ →+* F) (i : ℕ) : AddMonoid.End (CH (model f) 0) := Q f i

def six (f : K₀ →+* F) : AddMonoid.End (CH (model f) 0) :=
  op f 8 * (op f 7 * (op f 6 * (op f 5 * (op f 4 * op f 3))))

theorem to_moments (f : K₀ →+* F) :
    letI := charZero_stage f
    six f = Rays.moments (bundle f) 0 (hyperplane f) (n:=6) (fun i => 5 + (8-i.val)) := by
  have := charZero_stage f
  have e : (List.ofFn fun i : Col => op f (8-i.val)).prod = six f := by
    simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
    rfl
  rw [← e,Rays.moments]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  have h := quotient_moments f (8-i.val)
  rw [A4.moments,A3.hyper_eq] at h
  exact h

include c in
theorem six_class :
    ∃ x : model f, residueDegree (Family.proj f) x = 1 ∧
      six f (prime 0 (genericPoint (model f))) = (64 : ℤ) • prime 0 x := by
  have := charZero_stage f
  have : Smooth (Family.proj f) := inferInstanceAs (Smooth (pullback.fst (Family.toBase f) Gr.groundMap))
  obtain ⟨A,v,_,pv,h⟩ := Rays.product (bundle f) (model_qp f) 6
  obtain ⟨u,hu⟩ := axis_point pv c
  obtain ⟨d,t⟩ := center_push hu.fld
  refine ⟨A.f (u (ptOf F)),d,?_⟩
  rw [to_moments,← h,top_cut pv c hu 0,map_zsmul,t]

theorem closed_class (f : K₀ →+* F) [IsAlgClosed F] :
    ∃ x : model f, residueDegree (Family.proj f) x = 1 ∧
      six f (prime 0 (genericPoint (model f))) = (64 : ℤ) • prime 0 x := by
  obtain ⟨a⟩ := closed_scales f
  exact six_class a

theorem split_class (f : K₀ →+* F) :
    let g := (Family.inclusion f).comp f
    ∃ x : model g, residueDegree (Family.proj g) x = 1 ∧
      six g (prime 0 (genericPoint (model g))) = (64 : ℤ) • prime 0 x := by
  obtain ⟨a⟩ := split_scales f
  exact six_class a

#print axioms closed_class
#print axioms split_class

end H4.Stacks433.Two.Ground.PointCut
end
