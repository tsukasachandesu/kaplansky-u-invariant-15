import H4TowerPlaneSupport
import H4EulerNewton

/-! # 八本の一次関係から超平面の七乗の消滅を得る
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
private theorem seven {R : Type} [CommRing R] (two : (2:R) = 0) (a b : R) :
    (∑ i ∈ Finset.range (7+1), (-a)^i * (b+a)^(7-i)) = b^7 := by
  have sq (x y : R) : x^2 + (y+x)^2 = y^2 := by
    rw [add_sq]
    linear_combination (x^2 + y*x) * two
  have iv : a^4 + (b+a)^4 = b^4 := by
    have t : (b+a)^2 = b^2+a^2 := by rw [add_sq,two,zero_mul,zero_mul,add_zero]
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul,pow_mul,t,sq]
  calc
    _ = b * (a^2 + (b+a)^2) * (a^4 + (b+a)^4) := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero]
      norm_num
      ring
    _ = b^7 := by rw [iv,sq]; ring

private theorem end_two {G : Type} [AddCommGroup G] (h : ∀ z : G, (2:ℤ) • z = 0) :
    (2 : AddMonoid.End G) = 0 := by
  rw [← one_add_one_eq_two]
  apply AddMonoidHom.ext
  intro z
  exact (two_zsmul z).symm.trans (h z)

open scoped IsMulCommutative in
theorem pairing_seven (a b : AddMonoid.End (CH X 2)) (h : Commute a b) :
    Polar.pairing a (b + a) 7 = b^7 := by
  let u := fun _ : ℕ => a
  let v := fun _ : ℕ => b
  have := generated_comm u v (fun _ _ => Commute.refl _) (fun _ _ => h)
    (fun _ _ => Commute.refl _)
  let φ := (EulerGeometry.generated u v).subtype
  have two : (2:EulerGeometry.generated u v) = 0 := by
    apply (EulerGeometry.generated u v).subtype_injective
    rw [map_ofNat,map_zero]
    exact end_two (multiple_zero 2)
  have eq := congrArg φ (seven two (genLeft u v 0) (genRight u v 0))
  simp only [map_sum,map_neg,map_add,map_mul,map_pow] at eq
  exact eq

/-- 八本の微分の間に一次関係がある。関係の係数が生成系なら、
    微分が同時には消えない開集合で七乗は法 2 で零。 -/
theorem seven_open {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)
    {L H : Line X} {x z : Family X 7}
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hz : ∀ i, (H.tensor L).IsSection (z i))
    (orth : Polar.form x z = 0) (U : X.Opens)
    (onU : ∀ t ∈ U, ∃ i, IsUnit (z i t)) (a : CH X 2) :
    openChow U.ι 2 ((first H q 2 ^ 7) a) = 0 := by
  have h := off_zero (n:=6) q hx gx hz orth U onU 2 a
  rw [first_tensor, pairing_seven _ _ (first_commute q 2 L H)] at h
  exact h

#print axioms pairing_seven
#print axioms seven_open
end H4.Stacks433.Plane
end
