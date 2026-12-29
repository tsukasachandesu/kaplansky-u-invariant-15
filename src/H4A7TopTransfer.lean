import H4A7Top

/-! # A7　ファイバー積の基本類における二つの比較から補正順像を得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
open H4.LM.LogModel
open H4.Generic.Cycles.Frame (Op)
namespace H4.Stacks433.A7
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 525000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]

private theorem same_of_six {G : Type} [AddCommGroup G] (a b : ℕ → AddMonoid.End G)
    (e : ∀ i, 1 ≤ i → i ≤ 6 → a i = b i) (z : G) : SameTerms a b z := by
  constructor
  · unfold Todd.t Todd.s3
    rw [e 1 (by decide) (by decide),e 2 (by decide) (by decide),e 3 (by decide) (by decide)]
  · unfold Todd.t2 Todd.s3 Todd.pairCubes
    rw [e 1 (by decide) (by decide),e 2 (by decide) (by decide),e 3 (by decide) (by decide),
      e 4 (by decide) (by decide),e 5 (by decide) (by decide),e 6 (by decide) (by decide)]

variable (M : Models p) (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (W : Source p)

/-- 各ファイバー積で一つの類だけを比較する。 -/
def TopTest : Prop :=
  let S := totalSpace B W
  SameTerms (whitneySum (A5.sourceMoment M S) (targetMoment M S))
    (whitneySum (fromW M B W) (fromB M B W)) (prime 8 (genericPoint S.Y))

omit [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P] in
theorem top_of_bundle (h : BundleWhitney B M projections) : TopTest M B W := by
  let S := totalSpace B W
  let z := prime 8 (genericPoint S.Y)
  exact (terms_iff M B W z).mp
    (same_of_six (cap M projections S) (whitneySum (front M B W) (back M B W)) (h W) z)

omit [QuasiCompact p] in
theorem transfer_of_top (h : TopTest M B W) :
    let D := chernData M
    tau (D.cap B) (Work.T06.lift (pullB B 8) (send D W (fundamental D W))) =
      transfer B W ((projections B).source _) (fundamental D (totalSpace B W)) := by
  let D := chernData M
  let S := totalSpace B W
  let g := (square B W).f
  let f := pullback.fst W.f B.f
  let u := front M B W
  let v := back M B W
  let n := (projections B).source (square B W)
  let r : CH S.Y 8 →+ CH B.Y 8 := properPush g (descent B W n) 8
  have up (i : ℕ) (z : CH S.Y 8) : r (u i z) = D.cap B i (r z) :=
    cap_push (W:=B) (Y:=S) g rfl projections M (descent B W n) i z
  have down (i : ℕ) (z : CH W.Y 8) : pullW B W 8 (D.cap W i z) = v i (pullW B W 8 z) :=
    cap_pull (W:=W) (Y:=S) f pullback.condition projections M i z
  have hu : u 0 = 1 := Todd.virtual_zero _ _
  have hv : v 0 = 1 := Todd.virtual_zero _ _
  have uu : ∀ i j, Commute (u i) (u j) := pulled_commute (Y:=S) (W:=B) (V:=B) g rfl projections M g rfl
  have uv : ∀ i j, Commute (u i) (v j) := pulled_commute (Y:=S) (W:=B) (V:=W) g rfl projections M f pullback.condition
  have vv : ∀ i j, Commute (v i) (v j) := pulled_commute (Y:=S) (W:=W) (V:=W) f pullback.condition projections M f pullback.condition
  let x := prime 8 (genericPoint S.Y)
  have eq : SameTerms (D.cap S) (whitneySum u v) x := (terms_iff M B W x).mpr h
  have top : tau (whitneySum u v) (constTerm S.Y x) = fundamental D S := by
    let a := whitneySum u v
    change (x,0 + Todd.t a x,0 + Todd.t a 0 + Todd.t2 a x) = _
    rw [map_zero,zero_add,zero_add,zero_add,← eq.1,← eq.2]
    rfl
  have lift_top : Work.T06.lift (pullW B W 8) (constTerm W.Y (prime 8 (genericPoint W.Y))) =
      constTerm S.Y x := by
    change (pullW B W 8 (prime 8 (genericPoint W.Y)),pullW B W 8 0,pullW B W 8 0) = _
    rw [pullW_top,map_zero]
    rfl
  change tau (D.cap B) (Work.T06.lift (pullB B 8) (send D W (fundamental D W))) = _
  rw [pullB_send B W D (descent B W n)]
  change tau (D.cap B) (Work.T06.lift r (Work.T06.lift (pullW B W 8) (fundamental D W))) = _
  rw [← tau_move r u _ up,← tau_one D W,tau_move _ _ _ down,
    tau_mul u v hu hv uu uv vv,lift_top,top]
  rfl

variable (h : Line B.Y)

theorem generator_of_top (test : TopTest M B W) (i : ℕ) :
    let D := chernData M
    bundleOp B D h i ((corrected D.terms).gen W) =
      send D (totalSpace B W) (Work.T06.act (totalSpace B W)
        (List.replicate (5+i) (h.pull (square B W).f)) (fundamental D (totalSpace B W))) := by
  dsimp only
  rw [← basic (chernData M) W]
  unfold bundleOp
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    transfer_of_top M B W test,transfer_H,transfer_send,Work.T06.act,List.map_replicate,List.prod_replicate]

#print axioms transfer_of_top
#print axioms generator_of_top
end H4.Stacks433.A7
end
