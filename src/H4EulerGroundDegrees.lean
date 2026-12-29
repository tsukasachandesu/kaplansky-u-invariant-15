import H4EulerGroundLinear
import H4EulerInitialLift
import H4EulerDegree
import H4LowDegrees

/-!
# 余次元を揃えた整数の線形切断

整数 Chow 群の基本類から始め、七回の切断の半分を余次元七に取る。
同じ類から全ての二等分を作り、法 8 の補正公式の通常成分にも使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

attribute [local instance] noethStage stageIntegral rootsChar

open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.Work.T05
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (B : Source p)

theorem push_dim {r : ℕ} (h : A4.RelativeDim B r) : PushDimension B.f r := by
  intro x hx
  have e := congrArg (Nat.cast : ℕ → ℕ∞) h
  rw [ENat.natCast_toNat B.finiteDim,Nat.cast_add,
    ENat.natCast_toNat (EulerGeometry.finite_height p _).ne] at e
  apply WithTop.add_left_cancel (EulerGeometry.finite_height (B.f ≫ₘ p) x).ne
  rw [Low.height_add (B.f ≫ₘ p),← add_assoc,← ResidueHeight.height_image p B.f x hx,
    Low.height_add p,e]

omit [IsIntegral X] in
theorem hyper_degree [CharZero k] (l : Line B.Y) (m : ℤ) (n : ℕ)
    {d : ℕ} {z : CH B.Y m} (hz : z ∈ degree B.Y m d) :
    (c₁ B m l ^ n) z ∈ degree B.Y m (d+n) := by
  have := source_noetherian p B
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [pow_succ']
    exact (frames l).cap_mem m (Work.T04.kills B.qp (frames l) m)
      (Low.graded_of_finiteType (B.f ≫ₘ p)) ih

omit [IsIntegral X] in
theorem hyper_project [CharZero k] (l : Line B.Y) (g : UniformCovers B.Y)
    (n d : ℕ) (x : CH B.Y 0) :
    (c₁ B 0 l ^ n) (projectCH g 0 d x) = projectCH g 0 (d+n) ((c₁ B 0 l ^ n) x) := by
  have := source_noetherian p B
  suffices (c₁ B 0 l ^ n).comp (projectCH g 0 d) =
      (projectCH g 0 (d+n)).comp (c₁ B 0 l ^ n) from DFunLike.congr_fun this x
  apply ext_prime
  intro t
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp (Frame.finite_height B.Y t)
  have h : prime 0 t ∈ degree B.Y 0 a := ⟨_,single_hom ha.symm,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    Weight.project_on_degree _ _ _ h,Weight.project_on_degree _ _ _ (hyper_degree B l 0 n h)]
  simp only [Nat.add_right_cancel_iff]
  split
  · rfl
  · exact map_zero _

#print axioms push_dim
#print axioms hyper_degree
#print axioms hyper_project
end

variable {F : Type} [Field F] (f : K₀ →+* F)
local instance : AlgebraicGeometry.IsNoetherian (bundle f).Y := source_noetherian _ (bundle f)

abbrev basePoint := prime 0 (genericPoint (model f))
abbrev topPoint := prime 0 (genericPoint (bundle f).Y)

theorem point_degree : topPoint f ∈ degree (bundle f).Y 0 0 := by
  refine ⟨_,single_hom ?_,rfl⟩
  rw [Nat.cast_zero,Order.coheight_eq_zero]
  exact fun _ _ => genericPoint_specializes _

theorem graded_half {d : ℕ} {x : CH (bundle f).Y 0} (hx : x ∈ degree (bundle f).Y 0 d)
    (b : CH (bundle f).Y 0) (hb : (H₀ f ^ 7) x = (2 : ℤ) • b) (hz : (H₀ f ^ 7) b = 0) :
    ∃ y ∈ degree (bundle f).Y 0 (d+7), (H₀ f ^ 7) x = (2 : ℤ) • y ∧ (H₀ f ^ 7) y = 0 := by
  have := charZero_stage f
  let g := uniform_of_dimension_formula (Low.graded_of_finiteType (scalar f))
  refine ⟨projectCH g 0 (d+7) b,projectCH_mem _ _ _ _,?_,?_⟩
  · rw [← map_zsmul,← hb]
    exact (projectCH_fix g (hyper_degree (bundle f) (hyperplane f) 0 7 hx)).symm
  rw [H₀,hyper_project]
  rw [H₀] at hz
  rw [hz,map_zero]

def linearClass (b : CH (bundle f).Y 0) (i : ℕ) : CH (model f) 0 :=
  sendAt 0 (bundle f) ((H₀ f ^ (i-2)) b)

theorem linear_degree {b : CH (bundle f).Y 0} (hb : b ∈ degree (bundle f).Y 0 7)
    (i : ℕ) (hi : 2 ≤ i) : linearClass f b i ∈ degree (model f) 0 i := by
  have := charZero_stage f
  apply Cycles.push_degree (Work.T03.descend _ (bundle f)) (push_dim _ (Fiber.relative_dim _ _ (atlas f)))
  rw [show i+5 = 7+(i-2) by omega]
  exact hyper_degree _ _ _ _ hb

theorem linear_zero {b : CH (bundle f).Y 0} (hz : (H₀ f ^ 7) b = 0)
    (i : ℕ) (hi : 8 < i) : linearClass f b i = 0 := by
  rw [linearClass,show i-2 = (i-9)+7 by omega,pow_add]
  change sendAt 0 (bundle f) ((H₀ f ^ (i-9)) ((H₀ f ^ 7) b)) = 0
  rw [hz,map_zero,map_zero]

theorem quotient_double {b : CH (bundle f).Y 0}
    (hb : (H₀ f ^ 7) (topPoint f) = (2 : ℤ) • b)
    (i : ℕ) (hi : 2 ≤ i) : Q f i (basePoint f) = (2 : ℤ) • linearClass f b i := by
  have := charZero_stage f
  rw [quotient_action,EulerGeometry.Projective.segre _ _ (atlas f)]
  change sendAt 0 (bundle f) ((H₀ f ^ (5+i)) (flatPull (bundle f).f 0
    (prime 0 (genericPoint (model f))))) = _
  rw [flatPull_top,show 5+i = i-2+7 by omega,pow_add]
  change sendAt 0 (bundle f) ((H₀ f ^ (i-2)) ((H₀ f ^ 7) (topPoint f))) = _
  rw [hb,map_zsmul,map_zsmul]
  rfl

#print axioms graded_half
#print axioms linear_degree
#print axioms quotient_double

theorem point_before :
    letI := charZero_stage f
    beforePush f (unitClass f) = fundamental (chernData (Cotangent.models _)) (bundle f) := by
  have := charZero_stage f
  have u : Work.T06.lift (pullB (bundle f) 8) (unitClass f) =
      constTerm (bundle f).Y (prime 8 (genericPoint (bundle f).Y)) :=
    Prod.ext (flatPull_top (bundle f).f 8) (Prod.ext (map_zero _) (map_zero _))
  rw [beforePush,u,tau_one]

theorem corrections_degree :
    (beforePush f (unitClass f)).2.1 ∈ degree (bundle f).Y 8 3 ∧
    (beforePush f (unitClass f)).2.2 ∈ degree (bundle f).Y 8 6 := by
  have := charZero_stage f
  rw [point_before,← Low.chow_eq (scalar f),← Low.chow_eq (scalar f)]
  exact ⟨first_basic (bundle f),second_basic (bundle f)⟩

theorem hyper_reduce (k : ℕ) (x : CH (bundle f).Y 0) :
    (h₈ f ^ k) (reduce 8 x) = reduce 8 ((H₀ f ^ k) x) := by
  have := charZero_stage f
  exact (reduce_line_power (bundle f) (hyperplane f) 8 k x).symm

theorem reduce_mem {X : Scheme.{0}} {k : ℕ} {z : CH X 0} (hz : z ∈ degree X 0 k) :
    reduce 8 z ∈ degree X 8 k := by
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨v,hv,rfl⟩

theorem head_reduced {b : CH (bundle f).Y 0} {z : Carrier (bundle f).Y}
    (hz : z.1 = reduce 8 b) (i : ℕ) (hi : 2 ≤ i) :
    (E f z i).1 = reduce 8 (linearClass f b i) := by
  rw [plane_head f z i hi,hz,hyper_reduce]
  exact properPush_reduce _ _ _ _

#print axioms point_before
#print axioms corrections_degree
#print axioms head_reduced

/-- 通常成分と補正成分の三つの余次元。 -/
def InDegree {X : Scheme.{0}} (i : ℕ) (z : Carrier X) : Prop :=
  z.1 ∈ degree X 8 i ∧ z.2.1 ∈ degree X 8 (i+3) ∧ z.2.2 ∈ degree X 8 (i+6)

theorem normal_degree {d : ℕ} {z : Carrier (bundle f).Y} (hz : InDegree d z) (n : ℕ) :
    InDegree d (normal (h₈ f) n z) := by
  have := charZero_stage f
  have a := hyper_degree (bundle f) (hyperplane f) 8 3 hz.1
  have b := hyper_degree (bundle f) (hyperplane f) 8 3 hz.2.1
  have c := hyper_degree (bundle f) (hyperplane f) 8 6 hz.1
  exact ⟨hz.1,(degree _ _ _).add_mem hz.2.1 ((degree _ _ _).nsmul_mem a _),
    (degree _ _ _).add_mem ((degree _ _ _).add_mem hz.2.2 ((degree _ _ _).nsmul_mem b _))
      ((degree _ _ _).nsmul_mem c _)⟩

theorem cut_degree {d : ℕ} {z : Carrier (bundle f).Y} (hz : InDegree d z) (j : ℕ) :
    InDegree (d+j) ((H (h₈ f) ^ j) z) := by
  have := charZero_stage f
  rw [corrected_power]
  apply normal_degree
  have a := hyper_degree (bundle f) (hyperplane f) 8 j hz.2.1
  have b := hyper_degree (bundle f) (hyperplane f) 8 j hz.2.2
  rw [Nat.add_right_comm] at a b
  exact ⟨hyper_degree _ _ _ j hz.1,a,b⟩

theorem send_degree {i : ℕ} {x : CH (bundle f).Y 8} (h : x ∈ degree (bundle f).Y 8 (i+5)) :
    sendAt 8 (bundle f) x ∈ degree (model f) 8 i := by
  have := charZero_stage f
  exact Cycles.push_degree _ (push_dim _ (Fiber.relative_dim _ _ (atlas f))) h

theorem E_degree {y : Carrier (bundle f).Y} (hy : InDegree 7 y) (i : ℕ) (hi : 2 ≤ i) :
    InDegree i (E f y i) := by
  have h := cut_degree f (normal_degree f hy 8) (i-2)
  rw [show 7+(i-2) = i+5 by omega] at h
  rw [E,if_pos hi]
  obtain ⟨a,b,c⟩ := h
  rw [Nat.add_right_comm] at b c
  exact ⟨send_degree f a,send_degree f b,send_degree f c⟩

#print axioms E_degree

end H4.Stacks433.Two.Ground.Split
end
