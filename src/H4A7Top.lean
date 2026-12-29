import H4A7Todd
import H4A7Moments

/-! # A7　任意の一つの Chow 類上での補正項の比較 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Stacks433.Cotangent H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.A7
open scoped IsMulCommutative
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

section
variable {G : Type} [AddCommGroup G]

def SameTerms (a b : ℕ → AddMonoid.End G) (z : G) : Prop :=
  Todd.t a z = Todd.t b z ∧ Todd.t2 a z = Todd.t2 b z

private theorem test_iff (D : Subring (AddMonoid.End G)) [IsMulCommutative D]
    (x b u v : ℕ → AddMonoid.End G) (hx : x 0 = 1) (hb : b 0 = 1)
    (hu : u 0 = 1) (hv : v 0 = 1)
    (mx : ∀ i, x i ∈ D) (mb : ∀ i, b i ∈ D)
    (mu : ∀ i, u i ∈ D) (mv : ∀ i, v i ∈ D) (z : G) :
    SameTerms (relativeSeries x b) (whitneySum (relativeSeries u b) (relativeSeries v b)) z ↔
      SameTerms (whitneySum x b) (whitneySum v u) z := by
  let a : ℕ → D := fun i => ⟨x i,mx i⟩
  let c : ℕ → D := fun i => ⟨b i,mb i⟩
  let d : ℕ → D := fun i => ⟨u i,mu i⟩
  let e : ℕ → D := fun i => ⟨v i,mv i⟩
  obtain ⟨one,two⟩ := differences a c d e (Subtype.ext hx) (Subtype.ext hb)
    (Subtype.ext hu) (Subtype.ext hv)
  have f := congrArg D.subtype one
  have g := congrArg D.subtype two
  have t (w : ℕ → D) : D.subtype (Todd.t w) = Todd.t (D.subtype ∘ w) := Todd.map_t _ _
  have t' (w : ℕ → D) : D.subtype (Todd.t2 w) = Todd.t2 (D.subtype ∘ w) := Todd.map_t2 _ _
  simp only [map_sub,map_add,map_mul,t,t',map_sum_terms,map_relative,
    show D.subtype ∘ a = x from rfl,show D.subtype ∘ c = b from rfl,
    show D.subtype ∘ d = u from rfl,show D.subtype ∘ e = v from rfl] at f g
  have F := DFunLike.congr_fun f z
  have H := DFunLike.congr_fun g z
  let L := relativeSeries x b
  let Q := whitneySum (relativeSeries u b) (relativeSeries v b)
  let A := whitneySum x b
  let E := whitneySum v u
  change Todd.t L z - Todd.t Q z = Todd.t E z - Todd.t A z at F
  change Todd.t2 L z - Todd.t2 Q z = Todd.t2 E z - Todd.t2 A z +
    (Todd.t b - Todd.t x - Todd.t u - Todd.t v) (Todd.t E z - Todd.t A z) at H
  change SameTerms L Q z ↔ SameTerms A E z
  constructor
  · rintro ⟨l,q⟩
    rw [l,sub_self] at F
    rw [q,sub_self,← F,map_zero,add_zero] at H
    exact ⟨(sub_eq_zero.mp F.symm).symm,(sub_eq_zero.mp H.symm).symm⟩
  · rintro ⟨l,q⟩
    rw [l,sub_self] at F
    rw [l,q,sub_self,sub_self,map_zero,add_zero] at H
    exact ⟨sub_eq_zero.mp F,sub_eq_zero.mp H⟩

end

local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

section
variable (Y : Source p)

/-- すべての射影化とその引き戻しを一つの可換な作用素環に入れる。 -/
private def moments : Set (AddMonoid.End (CH Y.Y 8)) :=
  {a | ∃ (Z : Source (Y.f ≫ₘ p)) (_ : Smooth Z.f) (_ : GeometricallyIntegral Z.f)
         (L : Line Z.Y) (i : ℕ), a = baseMoment (W:=Y) Z projections L i}

omit [IsIntegral P] in
private theorem moments_commute : IsMulCommutative (Subring.closure (moments Y)) := by
  have := source_noetherian p Y
  apply Subring.isMulCommutative_closure
  rintro _ ⟨A,ha,ga,L,i,rfl⟩ _ ⟨B,hb,gb,H,j,rfl⟩
  exact moment_commute A B ((projections Y).source _) ((projections Y).source _) L H i j
    (over_norm projections Y A) (over_norm projections Y B)

end

variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (W : Source p)

def front := pulledCap (W:=B) (Y:=totalSpace B W) (square B W).f rfl projections M
def back := pulledCap (W:=W) (Y:=totalSpace B W) (pullback.fst W.f B.f)
  pullback.condition projections M

/-- ここでは等式を作用素全体に拡張しない。一つの類 z だけで両方向の含意が成り立つ。 -/
theorem terms_iff (z : CH (totalSpace B W).Y 8) :
    SameTerms (cap M projections (totalSpace B W))
      (whitneySum (front M B W) (back M B W)) z ↔
    SameTerms
      (whitneySum (A5.sourceMoment M (totalSpace B W)) (targetMoment M (totalSpace B W)))
      (whitneySum (fromW M B W) (fromB M B W)) z := by
  let S := totalSpace B W
  let D := Subring.closure (moments S)
  have : IsMulCommutative D := moments_commute S
  unfold front back
  rw [pulled_relative,pulled_relative]
  refine test_iff D _ _ _ _ (A5.source_zero M S) (target_zero M S)
    (moved_zero M (W:=B) (Y:=S) (square B W).f rfl)
    (moved_zero M (W:=W) (Y:=S) (pullback.fst W.f B.f) pullback.condition)
    ?_ ?_ ?_ ?_ z
  · exact fun i => Subring.subset_closure ⟨(M S).1.space,inferInstance,inferInstance,
      (M S).1.hyperplane,S.dim + i,rfl⟩
  · exact fun i => Subring.subset_closure ⟨(M S).2.space,inferInstance,inferInstance,
      (M S).2.hyperplane,(Order.height (genericPoint P)).toNat + i,rfl⟩
  · let g := (square B W).f
    let A := (M B).1
    let T := changed (Y:=S) (W:=B) g rfl A.space
    exact fun i => Subring.subset_closure ⟨T,inferInstance,inferInstance,
      A.hyperplane.pull (pullback.snd g A.space.f),B.dim + i,rfl⟩
  · let g := pullback.fst W.f B.f
    let A := (M W).1
    let T := changed (Y:=S) (W:=W) g pullback.condition A.space
    exact fun i => Subring.subset_closure ⟨T,inferInstance,inferInstance,
      A.hyperplane.pull (pullback.snd g A.space.f),W.dim + i,rfl⟩

#print axioms terms_iff
end H4.Stacks433.A7
end
