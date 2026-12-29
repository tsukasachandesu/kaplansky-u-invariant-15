import H4EulerChern
import H4EulerTransfer
import H4EulerRecoverGroup

/-! # 補正付き群への射影束の引き戻し -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 H4.Stacks433.A3 Cotangent Low
variable {p : P ⟶ Spec (.of k)} {q : V ⟶ Spec (.of K)}
    [IsIntegral P] [IsIntegral V]

theorem map_group (u : Terms p) (v : Terms q) (r : CH P 8 →+ CH V 8)
    (gen : ∀ W : Source p, Work.T06.lift r ((corrected u).gen W) = 0 ∨
      ∃ A : Source q, Corrected.codim A = Corrected.codim W ∧
        Work.T06.lift r ((corrected u).gen W) = (corrected v).gen A)
    {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected u).M d) :
    Work.T06.lift r z ∈ (corrected v).M d := by
  let C := corrected u
  let D := corrected v
  let ρ := restrictAll r
  have mul (x : Carrier P) : ρ (C.v x) = D.v (ρ x) := by
    change (r 0,r ((-2 : ℤ) • x.1),r ((-2 : ℤ) • x.2.1)) =
      (0,(-2 : ℤ) • r x.1,(-2 : ℤ) • r x.2.1)
    rw [map_zero,map_zsmul,map_zsmul]
  have shift (i : ℕ) (x : Carrier P) : ρ ((C.v ^ i) x) = (D.v ^ i) (ρ x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',pow_succ' D.v,Module.End.mul_apply,mul,ih]; rfl
  suffices C.M d ≤ (D.M d).comap ρ from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨W,i,hi,he,rfl⟩
  change ρ ((C.v ^ i) (C.gen W)) ∈ D.M d
  rw [shift]
  rcases gen W with h | ⟨A,ha,h⟩
  · rw [show ρ (C.gen W) = 0 from h,map_zero]
    exact (D.M d).zero_mem
  · rw [show ρ (C.gen W) = D.gen A from h]
    exact Submodule.subset_span ⟨A,i,hi,ha.trans he,rfl⟩

variable [CharZero k] [Smooth p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

include c in
theorem projective_gen (W : Source p) :
    Work.T06.lift (pullB B 8) ((corrected (H4.Stacks433.B.canonical p)).gen W) =
      (corrected (H4.Stacks433.B.canonical (B.f ≫ₘ p))).gen (Work.T06.square B W) := by
  let M := Cotangent.models p
  let N := Cotangent.models (B.f ≫ₘ p)
  let a := cap M projections B
  have inj : Function.Injective (tau a) := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
    change (x,y + Todd.t a x,z + Todd.t a y + Todd.t2 a x) =
      (x',y' + Todd.t a x',z' + Todd.t a y' + Todd.t2 a x') at h
    obtain ⟨rfl,h,k⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    obtain rfl := add_right_cancel h
    obtain rfl := add_right_cancel (add_right_cancel k)
    rfl
  apply inj
  have e := transfer_tau B (chernData M) W _ (projective_relative M B W l c)
  rw [Work.T06.basic] at e
  exact e.trans (composite_generator B (Work.T06.square B W) M N).symm

#print axioms projective_gen

include c in
theorem projective_pull {d : ℤ} {x : Carrier P}
    (hx : x ∈ (corrected (H4.Stacks433.B.canonical p)).M d) :
    Work.T06.lift (pullB B 8) x ∈ (corrected (H4.Stacks433.B.canonical (B.f ≫ₘ p))).M d := by
  refine map_group _ _ _ (fun W => Or.inr ⟨Work.T06.square B W,?_,projective_gen B l c W⟩) hx
  have e := total_dimension c
  have h := total_dimension (across_charts B W l c)
  change (Order.height (genericPoint (crossed B W).Y)).toNat =
    (Order.height (genericPoint W.Y)).toNat + r at h
  change ((Order.height (genericPoint B.Y)).toNat : ℤ) -
    (Order.height (genericPoint (crossed B W).Y)).toNat =
    ((Order.height (genericPoint P)).toNat : ℤ) - (Order.height (genericPoint W.Y)).toNat
  omega

#print axioms projective_pull

end H4.Stacks433.EulerGeometry.Spread
end
