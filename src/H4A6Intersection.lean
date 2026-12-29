import H4A6Dimension
import H4A6Iso
import H4LogResolution

/-! # A6　滑らかな底で補正交叉の三条件を満たす -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A6
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]

variable {W Y : Source p}

theorem equivalent {X : Scheme.{0}} {a b : Line X} (e : Line.Equiv a b) :
    Nonempty (Frames.FrameChange (frames a) (frames b)) := by
  obtain ⟨u,hu⟩ := e.symm
  apply change_local _ _ u
  intro y
  refine ⟨fun z => (u z).val * (b.frame y z).val,fun z => (b.frame y z).val,
    (b.frame y y).isUnit,?_,?_,fun _ _ => rfl⟩
  · simpa only [Pi.mul_apply,Pi.div_apply,Pi.inv_apply,div_eq_mul_inv,Units.val_mul,mul_assoc] using (hu y).1
  · simp only [Units.mul_inv]
    exact GermAt.one _

variable (j : Y.Y ⟶ W.Y) [IsIso j] (hj : j ≫ₘ W.f = Y.f)

omit [IsIntegral P] [QuasiCompact p] [CompactSpace P] in
include hj in
theorem project_line {a : Line Y.Y} {b : Line W.Y} (e : Line.Equiv a (b.pull j)) (z : CH Y.Y 8) :
    closedPush j 8 (c₁ Y 8 a z) = c₁ W 8 b (closedPush j 8 z) := by
  have := source_noetherian p Y
  have := source_noetherian p W
  have q : QuasiProjective (j ≫ₘ W.f ≫ₘ p) := by
    rw [← Category.assoc,hj]; exact Y.qp
  have h : c₁ Y 8 a = Work.T06.first (b.pull j) q 8 := by
    obtain ⟨v⟩ := equivalent e
    apply ext_prime
    intro x
    unfold c₁ Work.T06.first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Frames.firstPrime_invariant _ v 8 x).symm
  rw [h]
  exact first_closed b W.qp 8 j q z

omit [IsIntegral P] [QuasiCompact p] [CompactSpace P] in
include hj in
theorem project_lines {ls : List (Line Y.Y)} {ts : List (Line W.Y)}
    (h : List.Forall₂ Line.Equiv ls (ts.map (Line.pull j))) (z : Carrier Y.Y) :
    Work.T06.lift (closedPush j 8) (Work.T06.act Y ls z) =
      Work.T06.act W ts (Work.T06.lift (closedPush j 8) z) := by
  induction ts generalizing ls with
  | nil =>
    cases h
    rfl
  | cons b ts ih =>
    cases h with
    | cons e es =>
      exact (H_project (closedPush j 8) _ _ (project_line j hj e) _).trans
        (congrArg (H (c₁ W 8 b)) (ih es))

omit [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] in
include hj in
theorem send_iso (D : ChernData p) (z : Carrier Y.Y) :
    send D W (Work.T06.lift (closedPush j 8) z) = send D Y z := by
  have eq (x : CH Y.Y 8) : properPush W.f (D.descend W) 8 (closedPush j 8 x) =
      properPush Y.f (D.descend Y) 8 x := by
    rw [← properPush_eq_closedPush]
    have h := DFunLike.congr_fun
      (properPush_comp j W.f (divisorCriterion_closed j) (D.descend W) 8).symm x
    exact h.trans (by simp only [hj])
  exact Prod.ext (eq _) (Prod.ext (eq _) (eq _))

theorem same_eval (d : ℤ) {a b : Decorated p} (s : Same p a b) :
    Raw.eval (raw (chernData (models p))) d a = Raw.eval (raw (chernData (models p))) d b := by
  obtain ⟨Y,ls⟩ := a
  obtain ⟨W,ts⟩ := b
  obtain ⟨e,he,h⟩ := s
  change List.Forall₂ Line.Equiv ls (ts.map (Line.pull e.hom)) at h
  have len : ls.length = ts.length := by simpa using h.length_eq
  have eq : Corrected.codim Y = Corrected.codim W := by
    unfold Corrected.codim Source.dim
    rw [iso_height (W:=W) (Y:=Y) e.hom]
  let D := chernData (models p)
  change (raw D Y).act d ls = (raw D W).act d ts
  rw [act_eq,act_eq,eq,len]
  split
  · rw [← send_iso (W:=W) (Y:=Y) e.hom he,project_lines e.hom he h]
    exact congrArg (fun z => send D W (Work.T06.act W ts z))
      (fundamental_iso (W:=W) (Y:=Y) e.hom he _)
  · rfl

/-- 同型不変性、過剰挿入を含む次元消滅、切断公式。次数の制限はない。 -/
theorem intersection (d : ℤ) : Intersection (charts (p:=p)) d :=
  Raw.intersection _ (sections _ A5.smooth_whitney) d (same_eval d)
    (fun {W ls} => dim_eval W d ls)

/-- 境界公式を与えると、すべての次数で核公式が従う。 -/
theorem formula {r : Resolution p} (bd : BoundaryFormula p r) (d : ℤ) :
    (corrected (chernData (models p)).terms).Formula r d :=
  (intersection d).formula bd (IAS.principalization r).log (fun W => Work.T03.norm_formula p W.f)

def comparison {r : Resolution p} (bd : BoundaryFormula p r) (d : ℤ) :
    let C := corrected (chernData (models p)).terms
    (C.M d ⧸ C.vPart d) ≃+ chow P d :=
  (reduction (chernData (models p)).terms).comparison (formula bd d)

#print axioms intersection
#print axioms formula
#print axioms comparison
end H4.Stacks433.A6
end
