import H4A7Etale
import H4A7TopTransfer

/-! # A7　エタールな始域ではファイバー積の二つの補正項は自動的に一致する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A7
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000

private theorem self_terms {R : Type} [Ring R] (a : ℕ → R) :
    Todd.t (Todd.virtual a a) = 0 ∧ Todd.t2 (Todd.virtual a a) = 0 := by
  have h : Todd.virtualSeries a a = 1 :=
    PowerSeries.mul_invOfUnit _ _ (Todd.total_constant a)
  simp [Todd.t,Todd.t2,Todd.pairCubes,Todd.s3,Todd.virtual,h,PowerSeries.coeff_one]

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

theorem etale_terms (W : Source p) [Etale W.f] :
    Todd.t (cap M projections W) = 0 ∧ Todd.t2 (cap M projections W) = 0 := by
  have h : cap M projections W = relativeSeries (A5.sourceMoment M W) (targetMoment M W) := rfl
  rw [h,etale_target M W]
  exact self_terms _

variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (W : Source p)

/-- 第一射影で引き戻す因子の補正項は基本類で消え、第二射影はエタールになる。 -/
theorem etale_top [AlgebraicGeometry.IsNoetherian P] [Etale W.f] : TopTest M B W := by
  let S := totalSpace B W
  let g := (square B W).f
  let f := pullback.fst W.f B.f
  let x := prime 8 (genericPoint S.Y)
  let u := front M B W
  let v := back M B W
  have : Etale g := inferInstanceAs (Etale (pullback.snd W.f B.f))
  have left : u = cap M projections S := by
    unfold u front
    rw [pulled_relative,etale_source]
    rfl
  have down (i : ℕ) (z : CH W.Y 8) :
      pullW B W 8 (cap M projections W i z) = v i (pullW B W 8 z) :=
    cap_pull (W:=W) (Y:=S) f pullback.condition projections M i z
  have right : Todd.t v x = 0 ∧ Todd.t2 v x = 0 := by
    have e := Todd.commute (pullW B W 8) _ _ down (prime 8 (genericPoint W.Y))
    rw [pullW_top,(etale_terms M W).1,(etale_terms M W).2,AddMonoidHom.zero_apply,map_zero] at e
    exact ⟨e.1.symm,e.2.symm⟩
  have hu : u 0 = 1 := Todd.virtual_zero _ _
  have hv : v 0 = 1 := Todd.virtual_zero _ _
  have uu : ∀ i j, Commute (u i) (u j) := pulled_commute (Y:=S) (W:=B) (V:=B) g rfl projections M g rfl
  have uv : ∀ i j, Commute (u i) (v j) := pulled_commute (Y:=S) (W:=B) (V:=W) g rfl projections M f pullback.condition
  have vv : ∀ i j, Commute (v i) (v j) := pulled_commute (Y:=S) (W:=W) (V:=W) f pullback.condition projections M f pullback.condition
  obtain ⟨t,t2⟩ := multiplicative u v hu hv uu uv vv
  apply (terms_iff M B W x).mp
  change SameTerms (cap M projections S) (whitneySum u v) x
  unfold SameTerms
  rw [t,t2,← left]
  change Todd.t u x = Todd.t u x + Todd.t v x ∧
    Todd.t2 u x = Todd.t2 u x + Todd.t u (Todd.t v x) + Todd.t2 v x
  rw [right.1,right.2,map_zero,add_zero,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

#print axioms etale_terms
#print axioms etale_top
end H4.Stacks433.A7
end
