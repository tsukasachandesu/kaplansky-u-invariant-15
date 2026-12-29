import H4EulerPolarSpace
import H4EulerDependentLines
import H4EulerSpreadDimension

/-! # 有理数体上の射影空間の積とその次元 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

abbrev pt := Spec (.of ℚ)
abbrev P := projectiveSpace ℚ 14

theorem over_rat {T : Scheme.{0}} (f g : T ⟶ pt) : f = g :=
  read_mono (Subsingleton.elim _ _)

/-- 帰納段で使う積の射影と普遍性。 -/
structure Tuple (n : ℕ) where
  Y : Scheme.{0}
  p : Y ⟶ pt
  [integral : IsIntegral Y]
  [smooth : Smooth p]
  [compact : QuasiCompact p]
  [noeth : AlgebraicGeometry.IsNoetherian Y]
  qp : QuasiProjective p
  dim : (Order.height (genericPoint Y)).toNat = 14*n
  proj : Fin n → (Y ⟶ P)
  unique : ∀ {T : Scheme.{0}} (u v : T ⟶ Y),
    (∀ i, u ≫ₘ proj i = v ≫ₘ proj i) → u = v
  exists_map : ∀ {T : Scheme.{0}}, (T ⟶ pt) → ∀ g : Fin n → (T ⟶ P),
    ∃ u : T ⟶ Y, ∀ i, u ≫ₘ proj i = g i

attribute [instance] Tuple.integral Tuple.smooth Tuple.compact Tuple.noeth

private theorem point_qp : QuasiProjective (𝟙 pt) := by
  let i : Fin (14+1) := 0
  let g := make (𝟙 pt) (fun _ : Fin (14+1) => 1) (i:=i) rfl ≫ₘ chart ℚ i
  have e : g ≫ₘ projectiveMap ℚ 14 = 𝟙 pt := over_rat _ _
  have := properProjectiveMap ℚ 14
  have := isClosedImmersion_of_comp_eq_id _ _ e
  exact ⟨14,g,inferInstance,e⟩

def emptyTuple : Tuple 0 where
  Y := pt
  p := 𝟙 pt
  qp := point_qp
  dim := by
    have h : Order.height (genericPoint pt) = 0 :=
      Order.height_eq_zero.mpr (fun _ _ => le_of_eq (Subsingleton.elim _ _))
    rw [h]; rfl
  proj i := Fin.elim0 i
  unique u v _ := over_rat _ _
  exists_map f _ := ⟨f,fun i => Fin.elim0 i⟩

variable {n : ℕ} (A : Tuple n)

abbrev ambient := Polar.ambient A.qp 14
abbrev head : (ambient A).Y ⟶ P := pullback.fst (projectiveMap ℚ 14) A.p
abbrev tail : (ambient A).Y ⟶ A.Y := (ambient A).f

theorem next_dim : (Order.height (genericPoint (ambient A).Y)).toNat = 14*(n+1) := by
  have c := Polar.ambient_charts (IsPullback.of_hasPullback (projectiveMap ℚ 14) A.p)
  have hs : Smooth (ambient A).f := c.smooth
  have hi : GeometricallyIntegral (ambient A).f := c.integral
  have e := Fiber.relative_dim (ambient A) _ c
  unfold A4.RelativeDim at e
  rw [e,A.dim,Nat.mul_succ]

def more : Tuple (n+1) where
  Y := (ambient A).Y
  p := (ambient A).f ≫ₘ A.p
  smooth := (ambient A).smooth
  compact := by infer_instance
  noeth := source_noetherian A.p (ambient A)
  qp := (ambient A).qp
  dim := next_dim A
  proj := Fin.cons (head A) (fun i => tail A ≫ₘ A.proj i)
  unique := by
    intro T u v h
    apply pullback.hom_ext
    · exact h 0
    · apply A.unique
      intro i
      change (u ≫ₘ tail A) ≫ₘ A.proj i = (v ≫ₘ tail A) ≫ₘ A.proj i
      simpa only [Fin.cons_succ, ← Category.assoc] using h i.succ
  exists_map := by
    intro T f g
    obtain ⟨v,hv⟩ := A.exists_map f (fun i => g i.succ)
    refine ⟨pullback.lift (g 0) v (over_rat (g 0 ≫ₘ projectiveMap ℚ 14) (v ≫ₘ A.p)), ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact pullback.lift_fst ..
    | succ i =>
      rw [Fin.cons_succ, ← Category.assoc]
      exact (congrArg (fun z => z ≫ₘ A.proj i) (pullback.lift_snd ..)).trans (hv i)

def spaces : (n : ℕ) → Tuple n
  | 0 => emptyTuple
  | n+1 => more (spaces n)

def six : Tuple 6 := spaces 6

theorem dimension : (Order.height (genericPoint six.Y)).toNat = 84 := six.dim

#check dimension
#print axioms dimension
#print axioms more

end H4.Stacks433.EulerGeometry.Lines
end
