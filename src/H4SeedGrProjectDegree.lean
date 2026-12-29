import H4SeedGrClosure
import H4SeedGrSelfIntersection
import H4PrincipalProjection

/-!
# 射影閉包の全ファイバーと既選列の張る平面

開埋め込みで点の次元が変わらないことを使い、正の次元の平面を
そのまま順像に送ると零になることを、整数サイクル上で計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 770000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)


section
variable {D E : Scheme.{0}} {k : Type} [Field k] {n : ℕ}
  {p : E ⟶ D} [IsIntegral D] [AlgebraicGeometry.IsNoetherian D]
  [AlgebraicGeometry.IsNoetherian E] [Flat p] [LocallyOfFinitePresentation p]
  (s : D ⟶ Spec (.of k)) [LocallyOfFiniteType s]

include s in
theorem dimension_point (r : Rank p n) (x : D) :
    have := r.integral
    (Order.height (liftPoint p x)).toNat = (Order.height x).toNat + n := by
  have := r.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height D x)
  have eq := lift_dim p (conditions_of_geometricallyReduced _)
    (graded_of_finiteType (p ≫ s)) hd.symm
  have hx := (codim_iff s x d).mpr hd.symm
  have hy := (codim_iff (p ≫ s) _ d).mpr eq
  rw [pointCodim] at hx
  rw [pointCodim,r.dimension s] at hy
  omega
end

def whole (hi : i.val < 6) (x : z.Y) : closure z := by
  have := (rankTotal z hi).integral
  exact affine z (liftPoint (q i z) x)

def plane (x : z.Y) : closure z := affine z (dependentPoint z x)

theorem whole_open (hi : i.val < 6) (x : z.Y) :
    openChow (affine z) 0 (prime 0 (whole z hi x)) = (rankTotal z hi).pull (prime 0 x) := by
  have := (rankTotal z hi).integral
  rw [whole,openChow_prime]
  exact (pull_prime (q i z) (conditions_of_geometricallyReduced _) x).symm

theorem plane_open (x : z.Y) :
    openChow (affine z) 0 (prime 0 (plane z x)) =
      closedPush (b i z) 0 ((rankSub z).pull (prime 0 x)) :=
  (openChow_prime _ _ _).trans (dependent_class z x).symm

theorem whole_over (hi : i.val < 6) (x : z.Y) :
    projective z (whole z hi x) = x := by
  have := (rankTotal z hi).integral
  rw [whole,← Scheme.Hom.comp_apply,over_stage,H4.Generic.Cycles.Flag.projection]

theorem plane_over (x : z.Y) : projective z (plane z x) = x := by
  have := (rankSub z).integral
  rw [plane,← Scheme.Hom.comp_apply,over_stage,dependentPoint,← Scheme.Hom.comp_apply]
  exact H4.Generic.Cycles.Flag.projection (w i z) x

theorem whole_dim (hi : i.val < 6) (x : z.Y) :
    (Order.height (whole z hi x)).toNat = (Order.height x).toNat + 6 := by
  have := (rankTotal z hi).integral
  rw [whole,height_open (projective z ≫ field i z),
    dimension_point (field i z) (rankTotal z hi),Diagonal.codim,if_pos hi]
  omega

theorem plane_dim (x : z.Y) :
    (Order.height (plane z x)).toNat = (Order.height x).toNat + i.val := by
  have := (rankSub z).integral
  rw [plane,height_open (projective z ≫ field i z),dependentPoint,closed_height]
  exact dimension_point (field i z) (rankSub z) x

theorem whole_drop (hi : i.val < 6) (x : z.Y) (m : ℤ) :
    directImage (projective z) (Finsupp.single (whole z hi x) m) = 0 := by
  have h := whole_dim z hi x
  rw [directImage_single,whole_over z hi,if_neg (fun e => by rw [e] at h; omega),
    mul_zero,Finsupp.single_zero]

theorem plane_drop (pos : 0 < i.val) (x : z.Y) (m : ℤ) :
    directImage (projective z) (Finsupp.single (plane z x) m) = 0 := by
  have h := plane_dim z x
  rw [directImage_single,plane_over,if_neg (fun e => by rw [e] at h; omega),
    mul_zero,Finsupp.single_zero]

#print axioms whole_drop
#print axioms plane_drop
end H4.Work.T05.OnFiber.Compactification
end
