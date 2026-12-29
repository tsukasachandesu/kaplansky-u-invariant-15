import H4EighthCuts
import H4Work10ChernGround
import H4Work10DegreePush

/-! # 第 0 段の射影閉包を一度だけ共通複素模型へ移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM.BaseChange H4.LM.IAS
open H4.Work.T04 H4.Work.T05.OnFiber H4.Work.T05.OnFiber.Projective
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17

namespace H4.Stacks433.Eighth.ComplexModel
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 280000
attribute [local instance] noethStage
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth fieldMap

variable {L : Type} [Field L] (τ : Symmetric.F →+* L)
abbrev T := H4.Work.T10.Family.model (τ.comp Initial.toGeneric)
abbrev scalar := H4.Work.T10.Family.proj (τ.comp Initial.toGeneric)
abbrev restrictCH : CH Gr.fiber 0 →+ CH (T τ) 0 :=
  (baseRes Initial.toGeneric τ 0).comp (chowIso Initial.diagonal 0).toAddMonoidHom

abbrev base : T τ ⟶ Gr.fiber := modelMap Initial.toGeneric τ rfl ≫ₛ Initial.diagonal.inv

theorem square :
    IsPullback (base τ) (scalar τ) Gr.scalar (Spec.map (CommRingCat.ofHom τ)) := by
  have overEq : Initial.diagonal.inv ≫ₛ Gr.scalar = H4.Work.T10.Family.proj Initial.toGeneric := by
    have e : Initial.diagonal.hom ≫ₛ H4.Work.T10.Family.proj Initial.toGeneric = Gr.scalar := Gr.diagonal_iso.choose_spec.1
    rw [← e,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  exact (model_square Initial.toGeneric τ rfl).of_iso (Iso.refl _) Initial.diagonal.symm
    (Iso.refl _) (Iso.refl _) (by simp [base]) (by simp) (by simp [overEq]) (by simp)

local instance flatBase : Flat (base τ) :=
  MorphismProperty.of_isPullback (square τ).flip (Gr.fpqc_field τ).1.2

theorem pull_generic (z : H4.LM.Z Gr.fiber) :
    restrictCH τ (cl 0 z) = cl 0 (pullCycle (base τ) z) := by
  have : Flat (modelMap Initial.toGeneric τ rfl) :=
    MorphismProperty.of_isPullback (model_square Initial.toGeneric τ rfl).flip (Gr.fpqc_field τ).1.2
  change baseRes Initial.toGeneric τ 0 (chowIso Initial.diagonal 0 (cl 0 z)) = _
  rw [chowIso_cl]
  exact congrArg (cl 0) (pull_comp (modelMap Initial.toGeneric τ rfl) Initial.diagonal.inv z)

abbrev π₀ : Compactification.closure (i:=0) firstStage ⟶ Gr.fiber := Compactification.projective (i:=0) firstStage
abbrev X := pullback π₀ (base τ)
abbrev π : X τ ⟶ T τ := pullback.snd _ _
abbrev up : X τ ⟶ Compactification.closure (i:=0) firstStage := pullback.fst _ _

local instance flatZero : Flat π₀ :=
  Compactification.Chart.flat (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)
local instance integralZero : GeometricallyIntegral π₀ :=
  Compactification.Chart.integral (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)
local instance flatπ : Flat (π τ) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback π₀ (base τ)) flatZero
local instance integralπ : GeometricallyIntegral (π τ) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback π₀ (base τ)) integralZero
local instance flatUp : Flat (up τ) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback π₀ (base τ)).flip (flatBase τ)
local instance noeth : AlgebraicGeometry.IsNoetherian (X τ) :=
  Hironaka.isNoetherian_of_locallyOfFiniteType (π τ)

theorem totalSquare : IsPullback (up τ) (π τ ≫ₛ scalar τ) (π₀ ≫ₛ Gr.scalar)
    (Spec.map (CommRingCat.ofHom τ)) :=
  (IsPullback.of_hasPullback π₀ (base τ)).paste_vert (square τ)

theorem qp₀ : H4.LM.QuasiProjective (π₀ ≫ₛ Gr.scalar) := by
  have h := Compactification.qp_six 0 (by decide)
  change H4.LM.QuasiProjective (π₀ ≫ₛ 𝟙 Gr.fiber ≫ₛ Gr.scalar) at h
  rwa [Category.id_comp] at h

variable [Infinite L]

def H := H4.Work.T04.first ((Compactification.O1 (i:=0) firstStage).pull (up τ)) 0
  (qp_field (totalSquare τ) qp₀)
def push := properPush (π τ) (Work.T03.criterion (scalar τ) (π τ)) 0
def geoPull {Y Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y] [IsLocallyNoetherian Z]
    (f : Y ⟶ Z) [Flat f] [GeometricallyIntegral f] : CH Z 0 →+ CH Y 0 :=
  onChow f 0 fun z hz => AddSubgroup.subset_closure
    (Or.inl (Flag.principal_of_geometricallyIntegral f z hz))

theorem geoPull_prime {Y Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y] [IsLocallyNoetherian Z]
    (f : Y ⟶ Z) [Flat f] [GeometricallyIntegral f] (x : Z) :
    geoPull f (prime 0 x) = prime 0 (Flag.liftPoint f x) := by
  change cl 0 (pullCycle f (Finsupp.single x 1)) = _
  rw [Flag.pull_eq]
  change cl 0 (Finsupp.mapDomain _ _) = _
  rw [Finsupp.mapDomain_single]
  rfl

def lift := geoPull (π τ)
def Q (j : ℕ) : AddMonoid.End (CH (T τ) 0) :=
  (push τ).comp (((H τ) ^ (6+j)).comp (lift τ))

theorem change_segre (j : ℕ) (x : CH Gr.fiber 0) :
    restrictCH τ (H4.Work.T05.OnFiber.Projective.down (i:=0) firstStage (projectionNormAt (i:=0) firstStage)
      ((sixHyperplane 0 (by decide) ^ (6+j)) (geoPull π₀ x))) =
    Q τ j (restrictCH τ x) := by
  let sq := IsPullback.of_hasPullback π₀ (base τ)
  let r := onChow (up τ) 0 (principal_of_field (totalSquare τ) 0)
  have bot : r (geoPull π₀ x) = lift τ (restrictCH τ x) := by
    obtain ⟨c,rfl⟩ := cl_surj 0 x
    rw [pull_generic]
    exact congrArg (cl 0) (pull_square (up τ) π₀ (π τ) (base τ) sq.w c)
  have top (y) :
      restrictCH τ (H4.Work.T05.OnFiber.Projective.down (i:=0) firstStage (projectionNormAt (i:=0) firstStage) y) =
        push τ (r y) := by
    obtain ⟨c,rfl⟩ := cl_surj 0 y
    change restrictCH τ (cl 0 (pushCycle π₀ c)) = _
    rw [pull_generic]
    exact congrArg (cl 0) (field_push (square τ) sq c)
  have power (n : ℕ) (y) :
      r ((sixHyperplane 0 (by decide) ^ n) y) = (H τ ^ n) (r y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact (field_first (totalSquare τ) qp₀ (qp_field (totalSquare τ) qp₀)
        (Compactification.O1 (i:=0) firstStage) 0 ((sixHyperplane 0 (by decide) ^ n) y)).trans (congrArg (H τ) ih)
  exact (top _).trans (congrArg (push τ) ((power _ _).trans (congrArg (H τ ^ (6+j)) bot)))

#print axioms pull_generic
#print axioms change_segre
end H4.Stacks433.Eighth.ComplexModel
end
