import H4EulerGroundQuadric

/-!
# 有限分裂体での七乗の消滅

七つの双曲対で超平面作用の七乗を消し、射影束の順像を通じて
次数二以上の商束 Chern 作用が偶数になることを示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T04.Hyperplane
open H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] noethStage stageIntegral rootsChar
local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground

namespace Split
open H4.Stacks433.EulerGeometry.Projective

variable {F : Type} [Field F] (f : K₀ →+* F)
local instance : AlgebraicGeometry.IsNoetherian (bundle f).Y :=
  source_noetherian _ (bundle f)

theorem first_eq (m : ℤ) :
    letI := charZero_stage f
    c₁ (bundle f) m (hyperplane f) = Work.T04.first (frame f) m (bundle f).qp := by
  have := charZero_stage f
  have e : hyperplane f = (Work.T04.asLine plane.O1).pull (project f) := by
    change ((Work.T04.asLine plane.O1).pull plane.edge).pull (top f) = _
    rw [project,Line.pull_comp]
  rw [e,c₁,Work.T06.first]
  apply ext_prime
  intro x
  rw [Work.T04.first_prime,Work.T04.first_prime]
  refine (Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ m x).symm
  intro y z t
  rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,ratio_pull]

section
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}
    [LocallyOfFiniteType p] (B : Source p) [Smooth B.f] (l : Line B.Y)

theorem reduce_line_power (m : ℤ) (n : ℕ) (z : CH B.Y 0) :
    reduce m ((c₁ B 0 l ^ n) z) = (c₁ B m l ^ n) (reduce m z) := by
  have := source_noetherian p B
  suffices (reduce m).comp (c₁ B 0 l ^ n) = (c₁ B m l ^ n).comp (reduce m) from
    DFunLike.congr_fun this z
  apply ext_prime
  intro x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    ← A3.hyper_eq,← A3.hyper_eq]
  exact (A3.power_reduce B l m n x).symm

end

/-- 整数係数での超平面作用。 -/
abbrev H₀ : AddMonoid.End (CH (bundle f).Y 0) :=
  letI := charZero_stage f
  c₁ (bundle f) 0 (hyperplane f)

private theorem paired
    (plusRoot : ∀ i, ∃ a, a ^ 2 = coeff f i ∧ a ≠ 0)
    (minusRoot : ∀ i, ∃ a, a ^ 2 = -coeff f i ∧ a ≠ 0)
    (x : CH (bundle f).Y 0) :
    ∃ y, (H₀ f ^ 7) x = (2 : ℤ) • y ∧ (H₀ f ^ 7) y = 0 := by
  have := charZero_stage f
  rw [H₀,first_eq]
  obtain ⟨u,v,z,h,g⟩ := Eighth.ComplexModel.Coordinates.split
    (scalar f) (coeff f) (axis f) (fun _ => True) plusRoot minusRoot
    (fun x _ => axes_equation f x) (fun x _ => axes_nonzero f x)
  exact quadric_half (n:=6) (bundle f).qp u v z (fun y => h y trivial)
    (fun y => g y trivial) x

private theorem seventh
    (h : ∀ x, ∃ y, (H₀ f ^ 7) x = (2 : ℤ) • y ∧ (H₀ f ^ 7) y = 0) :
    letI := charZero_stage f
    c₁ (bundle f) 2 (hyperplane f) ^ 7 = 0 := by
  have := charZero_stage f
  apply ext_prime
  intro x
  obtain ⟨y,e,_⟩ := h (prime 0 x)
  change (c₁ (bundle f) 2 (hyperplane f) ^ 7) (reduce 2 (prime 0 x)) = 0
  rw [← reduce_line_power,← show H₀ f = c₁ (bundle f) 0 (hyperplane f) from rfl,e,map_zsmul,multiple_zero]

private theorem quotient_vanish
    (h : letI := charZero_stage f
         c₁ (bundle f) 2 (hyperplane f) ^ 7 = 0)
    (i : ℕ) (hi : 2 ≤ i) (x : CH (model f) 0) : reduce 2 (Q f i x) = 0 := by
  have := charZero_stage f
  rw [quotient_action,A3.act_reduce,EulerGeometry.Projective.segre _ _ (atlas f)]
  change sendAt 2 (bundle f) ((c₁ (bundle f) 2 (hyperplane f) ^ (5+i))
    (pullB (bundle f) 2 (reduce 2 x))) = 0
  rw [show 5+i=7+(i-2) by omega,pow_add,h,zero_mul,AddMonoidHom.zero_apply,map_zero]

#print axioms first_eq
#print axioms seventh
#print axioms quotient_vanish

/-- 第 2 節で使う有限分裂体には十五個の平方根と −1 の平方根がすべて入る。 -/
theorem split_half (x : CH (bundle ((Family.inclusion f).comp f)).Y 0) :
    ∃ y, (H₀ ((Family.inclusion f).comp f) ^ 7) x = (2 : ℤ) • y ∧
      (H₀ ((Family.inclusion f).comp f) ^ 7) y = 0 := by
  let g := (Family.inclusion f).comp f
  let r (i) : fieldOfRoots f := ⟨Family.root f i,mem_root f i⟩
  have h (i) : r i ^ 2 = Family.inclusion f (weight f i) := by
    apply Subtype.ext
    exact root_sq f i
  have h1 : r none ^ 2 = -1 := by
    rw [h,show weight f none = -1 from rfl,map_neg,map_one]
  have a (i : Fin 15) : r (some i) ^ 2 = coeff g i := h (some i)
  have ne (i : Fin 15) : r (some i) ≠ 0 :=
    fun e => coeff_ne g i ((a i).symm.trans (by rw [e]; simp))
  have b : r none ≠ 0 := fun e => neg_ne_zero.mpr one_ne_zero
    (h1.symm.trans (by rw [e]; simp))
  refine paired g (fun i => ⟨_,a i,ne i⟩)
    (fun i => ⟨r none * r (some i),?_,mul_ne_zero b (ne i)⟩) x
  rw [mul_pow,h1,a,neg_one_mul]

theorem closed_half [IsAlgClosed F] (x : CH (bundle f).Y 0) :
    ∃ y, (H₀ f ^ 7) x = (2 : ℤ) • y ∧ (H₀ f ^ 7) y = 0 :=
  paired f (fun i => Eighth.ComplexModel.roots _ (coeff_ne f i))
    (fun i => Eighth.ComplexModel.roots _ (neg_ne_zero.mpr (coeff_ne f i))) x

#print axioms split_half
#print axioms closed_half

theorem split_power :
    c₁ (bundle ((Family.inclusion f).comp f)) 2
      (hyperplane ((Family.inclusion f).comp f)) ^ 7 = 0 :=
  seventh _ (split_half f)

theorem split_even (i : ℕ) (hi : 2 ≤ i) (x : CH (splitModel f) 0) :
    reduce 2 (splitQ f i x) = 0 :=
  quotient_vanish ((Family.inclusion f).comp f) (split_power f) i hi x

theorem closed_power [IsAlgClosed F] :
    letI := charZero_stage f
    c₁ (bundle f) 2 (hyperplane f) ^ 7 = 0 :=
  seventh f (closed_half f)

theorem closed_even [IsAlgClosed F] (i : ℕ) (hi : 2 ≤ i) (x : CH (model f) 0) :
    reduce 2 (Q f i x) = 0 :=
  quotient_vanish f (closed_power f) i hi x

#print axioms split_power
#print axioms split_even
#print axioms closed_power
#print axioms closed_even

end Split
end H4.Stacks433.Two.Ground
end
