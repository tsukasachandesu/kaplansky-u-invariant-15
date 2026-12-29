import H4Work05ProjectiveSpan
import H4SeedGrCenter

/-!
# 射影閉包上の一次切断を点の列で指定する

順像は 15 次元の相対射影空間の主因子公式から作る。全空間と既選列の
平面の両方で、基底上で次元の落ちる成分と次数 1 の点を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open H4.LM
open Compactification (closure projective whole plane affine)

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

abbrev NormAt := PrincipalNorm (Box.base (Compactification.field i z))

theorem criterion (norm : NormAt z) : DivisorCriterion (projective z) := by
  have h : PrincipalNorm (projective z) :=
    PrincipalNorm.precomp_closed norm (Compactification.embed z).imageι
  have e : directImage (projective z) = pushCycle (projective z) :=
    directImage_eq_pushCycle (projective z) fun x hx =>
      (ResidueHeight.height_image (Compactification.field i z) (projective z) x
        (Nat.ne_of_gt ((fieldDegree_pos_iff _).mpr hx))).symm
  intro c hc
  obtain ⟨x,u,hu⟩ := (principal_iff_field c).mp hc
  rw [← e]
  by_cases he : Order.height x = Order.height (projective z x)
  · exact AddSubgroup.subset_closure (Or.inl ((principal_iff_field _).mpr
      ⟨_,_,h.norm x u c hu he⟩))
  · rw [h.drop hu he]
    exact AddSubgroup.zero_mem _

abbrev down (norm : NormAt z) := properPush (projective z) (criterion z norm) 0

abbrev vertical (hi : i.val < 6) (x : z.Y) := prime 0 (whole z hi x)

def liftWhole (hi : i.val < 6) (h : Kills (vertical z hi)) :
    CH z.Y 0 →+ CH (closure z) 0 := descend (X:=z.Y) (A:=CH (closure z) 0) (m:=0) (vertical z hi) h (fun x => zero_zsmul x)

/-- 基底に移すと次元の下がる成分。非自明な束では切断にこのような
    成分が残り得る。全体の 7 乗以降には条件を課さない。 -/
def dropped := AddSubgroup.closure {v : CH (closure z) 0 |
  ∃ y : closure z, Order.height (projective z y) ≠ Order.height y ∧ v = prime 0 y}

theorem drop_zero (norm : NormAt z) : dropped z ≤ (down z norm).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨y,hy,rfl⟩
  have hd : residueDegree (projective z) y = 0 := by
    by_contra h
    exact hy (ResidueHeight.height_image (Compactification.field i z) (projective z) y h)
  change down z norm (prime 0 y) = 0
  exact (properPush_single (projective z) (criterion z norm) 0 y).trans (by rw [hd,Nat.cast_zero,zero_zsmul])

/-- j < r の成分は順像で消え、j = r では次数 1 の点が一つ残る。
    自明な部分束に対してのみ j > r の成分も扱う。 -/
def Cuts (H : AddMonoid.End (CH (closure z) 0)) (x : z.Y) (w : closure z) (r : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 6 →
    if j = r then ∃ y : closure z, projective z y = x ∧ residueDegree (projective z) y = 1 ∧
      (H ^ j) (prime 0 w) - prime 0 y ∈ dropped z
    else (H ^ j) (prime 0 w) ∈ dropped z

theorem degree_at (norm : NormAt z) (H : AddMonoid.End (CH (closure z) 0))
    (x : z.Y) (w : closure z) (r : ℕ) (cuts : Cuts z H x w r)
    (empty : directImage (projective z) (Finsupp.single w 1) =
      if r = 0 then Finsupp.single x 1 else 0)
    (j : ℕ) (hj : j ≤ 6) :
    down z norm ((H ^ j) (prime 0 w)) = if j = r then prime 0 x else 0 := by
  by_cases h0 : j = 0
  · subst j
    rw [pow_zero,AddMonoid.End.one_apply]
    change cl 0 (pushCycle (projective z) (Finsupp.single w 1)) = _
    rw [← directImage_eq_pushCycle (projective z) (fun v hv =>
      (ResidueHeight.height_image (Compactification.field i z) (projective z) v
        (Nat.ne_of_gt ((fieldDegree_pos_iff _).mpr hv))).symm),empty]
    by_cases hr : r = 0
    · subst r; rw [if_pos rfl,if_pos rfl]; rfl
    · rw [if_neg hr,if_neg (Ne.symm hr),map_zero]
  have h := cuts j (Nat.pos_of_ne_zero h0) hj
  by_cases eq : j = r
  · rw [if_pos eq] at h ⊢
    obtain ⟨y,ey,dy,hy⟩ := h
    have hz := AddMonoidHom.mem_ker.mp (drop_zero z norm hy)
    rw [map_sub,sub_eq_zero] at hz
    rw [hz]
    have hr : down z norm (prime 0 y) =
        (residueDegree (projective z) y : ℤ) • prime 0 (projective z y) :=
      properPush_single _ _ _ _
    rw [hr,ey,dy,Nat.cast_one,one_zsmul]
  · rw [if_neg eq] at h ⊢
    exact drop_zero z norm h

/-- 射影閉包の点と切断だけを指定する。零切断と Euler 等式は結論になる。 -/
structure Geometry (z : StageOver a) (hi : i.val < 6) where
  norm : NormAt z
  lift : Kills (vertical z hi)
  H : AddMonoid.End (CH (closure z) 0)
  flags : Infinity.Flags (Compactification.boundary z) (Compactification.projection z)
    (liftWhole z hi lift) H
  wholeCuts : ∀ x : z.Y, Cuts z H x (whole z hi x) 6
  planeCuts : ∀ x : z.Y, Cuts z H x (Compactification.plane z x) i.val

variable {z hi}

def Geometry.data (g : Geometry z hi) : Data z hi where
  L := liftWhole z hi g.lift
  H := g.H
  push := down z g.norm
  flags := g.flags
  norm := by
    intro j hj x
    let f := (down z g.norm).comp ((g.H ^ j).comp (liftWhole z hi g.lift))
    let k : AddMonoid.End (CH z.Y 0) := if j = 6 then 1 else 0
    have eq : f = k := by
      apply ext_prime
      intro y
      unfold f
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
        liftWhole,descend_prime,vertical,
        degree_at z g.norm g.H y _ 6 (g.wholeCuts y) (by rw [if_neg (by decide)]; exact Compactification.whole_drop z hi y 1) j hj]
      unfold k; split <;> rfl
    change f x = _
    rw [eq]; unfold k; split <;> rfl
  full := by
    intro x
    rw [liftWhole,descend_prime]
    exact Compactification.whole_open z hi x
  plane := by
    intro x
    obtain ⟨y,_,_,e⟩ := z.pulls x
    rw [e]
    exact ⟨prime 0 (Compactification.plane z y),Compactification.plane_open z y,
      fun j hj => degree_at z g.norm g.H y _ i.val (g.planeCuts y)
        (Compactification.plane_image z y 1) j hj⟩

theorem Geometry.zero (g : Geometry z hi) : LeftInverse z hi := g.data.zero

theorem Geometry.top (g : Geometry z hi) {s : Op P} (h : Compatible g.data s) :
    Top z hi (Moments.chern s) := g.data.top h

#print axioms Geometry.zero
#print axioms Geometry.top
end H4.Work.T05.OnFiber.Projective
end
