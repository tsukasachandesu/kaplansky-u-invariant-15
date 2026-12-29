import H4Work06ToddCut
import H4VirtualTangent

/-!
# 固有順像と直線束の射影公式

像の各点 y ごとに y の枠を一つ固定する。y の上にある全成分に同じ有理関数を
使えるので、主因子のノルム公式で y における係数を比較できる。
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

open H4.LM.LogModel
open scoped Classical

theorem principal (W : Source p) (norm : NormFormula W.f) (curve : CurveDegree W) :
    PrincipalNorm W.f := by
  intro x u z hz
  have h := divOf_iff_at.mp hz
  split
  · rename_i e
    have t := norm x _ z h e
    obtain ⟨a,ha,hz⟩ := unit_lift t
    exact ⟨a,ha,hz⟩
  · rename_i ne
    have drop := lt_of_le_of_ne (height_proper_le W.f x) (Ne.symm ne)
    rw [directImage_of_height_drop W.f z hz.1 (height_step W x) drop]
    split
    · rename_i e
      rw [curve x _ z h e,Finsupp.single_zero]
    · rfl

section
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

private theorem push_congr (y : Y) (z w : H4.Generic.Cycles.Cycle X)
    (h : ∀ t, f t = y → z t = w t) : pushCycle f z y = pushCycle f w y := by
  suffices pushCycle f (z - w) y = 0 by rwa [map_sub,Finsupp.sub_apply,sub_eq_zero] at this
  rw [pushCycle_coeff]
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i e
    rw [Finsupp.sub_apply,h x e,sub_self,mul_zero]
  · rfl

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

private theorem local_order (b : Line X) (x t : X) (u : (LocalRing x)ˣ) (z : Z X)
    (hz : DivOf x u z) (e : u = b.frame x x / b.frame t x) :
    (frames b).frameCycle x t = z t := by
  by_cases h : t ⋖ x
  · rw [Frames.frameAt _ h]
    apply order_unique h.1.le (ordAt_spec _ _)
    rw [ratio]
    exact e ▸ hz.2 _ h
  · rw [Frames.frameAway _ h,not_ne_iff.mp (mt (hz.1 _) h)]

variable [LocallyOfFiniteType p]

theorem projection_cycle (W : Source p) (norm : PrincipalNorm W.f)
    [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian W.Y]
    (b : Line P) (x : W.Y) :
    pushCycle W.f ((frames (b.pull W.f)).frameCycle x) =
      (residueDegree W.f x : ℤ) • (frames b).frameCycle (W.f x) := by
  ext y
  let u := b.frame (W.f x) (W.f x) / b.frame y (W.f x)
  let v := pullUnit W.f x u
  obtain ⟨z,hs,ho⟩ := finiteDivisors_of_noetherian W.Y x v.val v.isUnit
  have hz : DivOf x v z := ⟨hs,ho⟩
  have val : pushCycle W.f ((frames (b.pull W.f)).frameCycle x) y = pushCycle W.f z y := by
    apply push_congr
    intro t ht
    apply local_order _ _ _ v z hz
    unfold v u
    rw [← ht]
    exact map_div (pullUnit W.f x) _ _
  have compare : directImage W.f = pushCycle W.f :=
    directImage_eq_pushCycle _ (fun t ht => (ResidueHeight.height_image p W.f t
      (Nat.ne_of_gt ((fieldDegree_pos_iff _).mpr ht))).symm)
  rw [val,← compare]
  have nh := norm x v z hz
  split at nh
  · obtain ⟨a,ha,hd⟩ := nh
    obtain ⟨w,hw,ow⟩ := finiteDivisors_of_noetherian P (W.f x) u.val u.isUnit
    have dw : DivOf (W.f x) u w := ⟨hw,ow⟩
    have eq : (P.residue (W.f x)).hom a.val =
        (P.residue (W.f x)).hom (u ^ W.f.residueDegree x).val := by
      rw [ha,Units.val_pow_eq_pow_val,map_pow]
      exact unitResidueNorm_pull W.f x u
    rw [(hd.of_residue_eq eq).unique (dw.pow _),Finsupp.smul_apply,Finsupp.smul_apply,
      local_order b _ y u w dw rfl]
    rfl
  · rename_i ne
    have e : residueDegree W.f x = 0 :=
      not_ne_iff.mp fun n => ne (ResidueHeight.height_image p W.f _ n).symm
    rw [nh,e,Nat.cast_zero,zero_smul]

variable [Infinite k] [AlgebraicGeometry.IsNoetherian P]

theorem projection (qp : QuasiProjective p) (W : Source p) (norm : PrincipalNorm W.f)
    (desc : DivisorCriterion W.f) (m : ℤ) (b : Line P) (z : CH W.Y m) :
    properPush W.f desc m (c₁ W m (b.pull W.f) z) =
      first b qp m (properPush W.f desc m z) := by
  have := source_noetherian p W
  suffices (properPush W.f desc m).comp (c₁ W m (b.pull W.f)) =
      (first b qp m).comp (properPush W.f desc m) from DFunLike.congr_fun this z
  apply ext_prime
  intro x
  have h : properPush W.f desc m (prime m x) =
      (residueDegree W.f x : ℤ) • prime m (W.f x) := properPush_single _ _ _ _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h,map_zsmul,c₁,first,first,
    T04.first_prime,T04.first_prime,Frames.firstPrime,properPush_mk,projection_cycle W norm]
  exact map_zsmul (cl m) _ _

end

#print axioms projection
#print axioms principal
end H4.Work.T06
end
