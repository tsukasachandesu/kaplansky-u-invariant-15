import H4EulerTopDual
import H4CommonComponents
import H4Work10DegreePush

/-!
# 補次数の整数交点の体拡大

分裂体ごとに違う代表を使ってよい。任意の体拡大で、余次元を取る操作と
各 Chern 作用を引き戻し、最後の次数だけを比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

attribute [local instance] noethStage stageIntegral rootsChar
open PointCut H4.Stacks433.Two.Ground.Split
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.Work.T09 H4.Work.T09.Direct
open H4.Work.T05.Weight H4.Generic.Cycles.Diagonal H4.LM.Truncated
open H4.LM.BaseChange H4.CommonField H4.FlagTests
attribute [local instance] IndexDegree.model_proper
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

theorem select_base (n : ℕ) (x : CH (model f) 0) :
    baseRes f σ 0 (select f n x) = select (σ.comp f) n (baseRes f σ 0 x) := by
  have : Flat (modelMap f σ rfl) :=
    MorphismProperty.of_isPullback (model_square f σ rfl).flip (Gr.fpqc_field σ).1.2
  apply project_map _ _ _ _ n x
  rintro k _ ⟨z,hz,rfl⟩
  refine ⟨pullCycle (modelMap f σ rfl) z,?_,rfl⟩
  intro t ht
  rw [pull_value] at ht
  split at ht
  · rename_i g
    rw [coheight_generic _ _ g]
    exact hz _ ht
  contradiction

theorem apply_base (l : List ℕ) (x : CH (model f) 0) :
    baseRes f σ 0 (applyList (Q f) l x) =
      applyList (Q (σ.comp f)) l (baseRes f σ 0 x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change baseRes f σ 0 (applyList (Q f) l (Q f (i+1) x)) = _
    rw [ih,base_quotient]
    rfl

theorem degree_base (x : CH (model f) 0) :
    degreeOn (σ.comp f) (baseRes f σ 0 x) = degreeOn f x := by
  have := charZero_stage f
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  exact field_degree (model_square f σ rfl) _ _ z

theorem test_base (h : divisible f) (k : divisible (σ.comp f))
    (l : List ℕ) (x : CH (model f) 0) :
    test (σ.comp f) k l (baseRes f σ 0 x) = test f h l x := by
  apply mul_left_cancel₀ (scale_ne l)
  rw [test_scale,test_scale,← apply_base,degree_base]

theorem dual_base (h : divisible f) (k : divisible (σ.comp f))
    (i : Fin 20) (x : CH (model f) 0) :
    dual (σ.comp f) k i (baseRes f σ 0 x) = dual f h i x := by
  rw [dual,dual]
  generalize weights i = l
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,AddMonoidHom.add_apply,
      AddMonoidHom.add_apply,ih,AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,rawTest,rawTest,
      AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← select_base,test_base f σ h k]

#print axioms select_base
#print axioms degree_base
#print axioms dual_base


theorem extract_dual (h : divisible f) (hL : Laws (integral f)) (i : Fin 20) :
    H4.FlagTests.extract (testsOf f h hL).D (testsOf f h hL).word i = dual f h i := by
  have ht : H4.FlagTests.table (testsOf f h hL).D (testsOf f h hL).word = 1 := by
    ext a j
    rw [Matrix.one_apply]
    exact dual_pair f h hL a j
  apply AddMonoidHom.ext
  intro x
  rw [extract_apply,ht]
  simp [Matrix.one_apply,testsOf]

theorem read_base (h : divisible f) (hL : Laws (integral f))
    (k : divisible (σ.comp f)) (kL : Laws (integral (σ.comp f)))
    (i : Fin 20) (x : CH (model f) 8) :
    Direct.read (testsOf (σ.comp f) k kL) i (baseRes f σ 8 x) =
      Direct.read (testsOf f h hL) i x := by
  rw [Direct.read,Direct.read,extract_dual,extract_dual,baseRes8]
  exact modEight_map _ _ _ _ (mod8_reduce _) (AddMonoidHom.ext (dual_base f σ h k i)) x

theorem probe_base (h : divisible f) (hL : Laws (integral f))
    (k : divisible (σ.comp f)) (kL : Laws (integral (σ.comp f))) (x : Carrier (model f)) :
    Direct.after (testsOf (σ.comp f) k kL) (baseRes f σ 8) x =
      Direct.probe (testsOf f h hL) x := by
  change row (Direct.read _ 0 (baseRes f σ 8 x.1)) (Direct.read _ 1 (baseRes f σ 8 x.1))
    (Direct.read _ 2 (baseRes f σ 8 x.2.1)) (Direct.read _ 8 (baseRes f σ 8 x.2.2)) = _
  rw [read_base f σ h hL,read_base f σ h hL,read_base f σ h hL,read_base f σ h hL]
  rfl

#print axioms extract_dual
#print axioms read_base
#print axioms probe_base

end H4.Stacks433.Two.Ground.TopNumbers
end
