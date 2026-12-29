import H4Work06ToddBase
import H4Work06ToddProjection

/-!
# 射影束に沿う補正作用と生成元の閉性

π の相対接束と W の仮想接束を W ×ₚ B に引き戻して Whitney 公式を使う。
固有順像の基底変換、直線束の射影公式、補正後の閉性はここで導出する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

open CategoryTheory.Limits
open H4.Generic (eta flatStalk)
set_option backward.isDefEq.respectTransparency.types false
variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

open H4.LM.LogModel
variable (D : ChernData p) (W : Source p)

theorem descent (n : PrincipalNorm (square B W).f) : DivisorCriterion (square B W).f :=
  proper_criterion _ n.norm n.curve

/-- a と b はそれぞれ相対接束と W の仮想接束の引き戻しの通常の Chern 作用。 -/
def Relative (n : PrincipalNorm (square B W).f) : Prop :=
  ∃ a b : ℕ → AddMonoid.End (CH (totalSpace B W).Y 8),
    a 0 = 1 ∧ b 0 = 1 ∧
    (∀ i j, Commute (a i) (a j)) ∧ (∀ i j, Commute (a i) (b j)) ∧
    (∀ i j, Commute (b i) (b j)) ∧
    (∀ j, 1 ≤ j → j ≤ 6 → D.cap (totalSpace B W) j = whitneySum a b j) ∧
    (∀ j z, properPush (square B W).f (descent B W n) 8 (a j z) =
      D.cap B j (properPush (square B W).f (descent B W n) 8 z)) ∧
    ∀ j z, pullW B W 8 (D.cap W j z) = b j (pullW B W 8 z)

def transfer (n : PrincipalNorm (square B W).f) :=
  lift (properPush (square B W).f (descent B W n) 8)

theorem transfer_send (n : PrincipalNorm (square B W).f) (z : Carrier (totalSpace B W).Y) :
    send D B (transfer B W n z) = send D (totalSpace B W) z := by
  have eq := properPush_comp (square B W).f B.f (descent B W n) (D.descend B) 8
  have e (x) := DFunLike.congr_fun eq.symm x
  exact Prod.ext (e _) (Prod.ext (e _) (e _))

variable [Infinite k]

theorem transfer_H (n : PrincipalNorm (square B W).f) (h : Line B.Y) (j : ℕ)
    (z : Carrier (totalSpace B W).Y) :
    (H (c₁ B 8 h)^j) (transfer B W n z) =
      transfer B W n ((H (c₁ (totalSpace B W) 8 (h.pull (square B W).f))^j) z) := by
  have := source_noetherian p B
  have := source_noetherian (B.f ≫ p) (square B W)
  have := source_noetherian p (totalSpace B W)
  let A := square B W
  let L := h.pull A.f
  have e : c₁ (totalSpace B W) 8 L = c₁ A 8 L := by
    apply ext_prime
    intro x
    unfold c₁ first
    rw [T04.first_prime]
  rw [e]
  induction j with
  | zero => rfl
  | succ j ih =>
    let b := H (c₁ B 8 h)
    let c := H (c₁ A 8 L)
    rw [pow_succ',pow_succ']
    change b ((b^j) (transfer B W n z)) = transfer B W n (c ((c^j) z))
    rw [ih]
    exact (H_project _ _ _ (projection B.qp A n (descent B W n) 8 h) _).symm

variable [IsLocallyNoetherian P]

def bundleOp (h : Line B.Y) (i : ℕ) : AddMonoid.End (Carrier P) :=
  (send D B).comp ((H (c₁ B 8 h)^(5+i)).comp
    ((tau (D.cap B)).comp (lift (pullB B 8))))

theorem tau_congr {X : Scheme.{0}} (a b : ℕ → AddMonoid.End (CH X 8))
    (e : ∀ j, 1 ≤ j → j ≤ 6 → a j = b j) : tau a = tau b := by
  have e1 : Todd.t a = Todd.t b := by
    unfold Todd.t Todd.s3
    rw [e 1 (by decide) (by decide),e 2 (by decide) (by decide),e 3 (by decide) (by decide)]
  have e2 : Todd.t2 a = Todd.t2 b := by
    unfold Todd.t2 Todd.s3 Todd.pairCubes
    rw [e 1 (by decide) (by decide),e 2 (by decide) (by decide),e 3 (by decide) (by decide),
      e 4 (by decide) (by decide),e 5 (by decide) (by decide),e 6 (by decide) (by decide)]
  unfold tau
  simp only [e1,e2]

omit [Infinite k] in
theorem transfer_tau (n : PrincipalNorm (square B W).f) (a : Relative B D W n) :
    tau (D.cap B) (lift (pullB B 8) (send D W (fundamental D W))) =
      transfer B W n (fundamental D (totalSpace B W)) := by
  obtain ⟨u,v,hu,hv,uu,uv,vv,wh,up,down⟩ := a
  let r : CH (totalSpace B W).Y 8 →+ CH B.Y 8 := properPush (square B W).f (descent B W n) 8
  rw [pullB_send B W D (descent B W n)]
  change tau (D.cap B) (lift r (lift (pullW B W 8) (fundamental D W))) = _
  rw [← tau_move r u _ up,
    ← tau_one D W,tau_move _ _ _ down,tau_mul u v hu hv uu uv vv,← tau_congr _ _ wh]
  have h : lift (pullW B W 8) (constTerm W.Y (prime 8 (genericPoint W.Y))) =
      constTerm (totalSpace B W).Y (prime 8 (genericPoint (totalSpace B W).Y)) := by
    change (pullW B W 8 (prime 8 (genericPoint W.Y)),pullW B W 8 0,pullW B W 8 0) = _
    rw [pullW_top,map_zero]
    rfl
  rw [h,tau_one]
  rfl

variable [IsIntegral P] [LocallyOfFiniteType p]

theorem on_gen_eq (n : PrincipalNorm (square B W).f) (a : Relative B D W n)
    (h : Line B.Y) (i : ℕ) :
    bundleOp B D h i ((corrected D.terms).gen W) =
      send D (totalSpace B W) (act (totalSpace B W)
        (List.replicate (5+i) (h.pull (square B W).f)) (fundamental D (totalSpace B W))) := by
  rw [← basic D W]
  unfold bundleOp
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    transfer_tau B D W n a,transfer_H,transfer_send,act,List.map_replicate,List.prod_replicate]

theorem on_gen [CharZero k] (chart : ChartFive B) (w : Whitney D)
    (n : PrincipalNorm (square B W).f) (a : Relative B D W n) (h : Line B.Y) (i : ℕ) :
    bundleOp B D h i ((corrected D.terms).gen W) ∈
      (corrected D.terms).M (Corrected.codim W + i) := by
  rw [on_gen_eq B D W n a]
  have g : Corrected.codim W + i = Corrected.codim (totalSpace B W) +
      ((List.replicate (5+i) (h.pull (square B W).f)).length : ℤ) := by
    rw [Corrected.codim,Corrected.codim,total_dim B W chart,List.length_replicate]
    omega
  rw [g]
  exact closed D w _ _

#print axioms transfer_tau
#print axioms on_gen_eq
#print axioms on_gen
end H4.Work.T06
end
