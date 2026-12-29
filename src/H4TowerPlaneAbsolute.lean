import H4TowerPlanePair
import H4TowerPlaneDimension
import H4EulerChern
import H4TowerNineCorrections

/-! # 一次補正の次数を三次元の絶対接束と模型の作用に分ける -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.LM H4.Work.T06 H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.EulerGeometry H4.Stacks433.Cotangent H4.Stacks433.Two.Ground.PointCut
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar IndexDegree.model_proper

section
open PowerSeries
open scoped IsMulCommutative

private theorem cubic_inverse_comm {R : Type} [CommRing R] (a : ℕ → R) (ha : a 0 = 1) :
    Todd.s3 (Todd.virtual (fun _ => 0) a) = Todd.t a := by
  let u := Todd.virtual (fun _ => 0) a
  have h (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ 3) : whitneySum u a i = 0 := by
    have e := congrArg (coeff i) (Todd.whitney (fun _ => 0) a)
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    have v (j : ℕ) (hj : j ≤ 6) : coeff j (Todd.totalSix a) = a j := by
      rw [Todd.totalSix,coeff_mk,if_pos hj]
      split
      · subst j; exact ha.symm
      · rfl
    refine Eq.trans ?_ (e.trans ?_)
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [v _ (by omega)]
      rfl
    · rw [Todd.totalSix,coeff_mk,if_neg (by omega),if_pos (by omega)]
  have hz : Todd.t (whitneySum u a) = 0 := by
    simp only [Todd.t,Todd.s3,h 1 (by decide) (by decide),h 2 (by decide) (by decide),
      h 3 (by decide) (by decide)]
    simp
  rw [t_product u a (Todd.virtual_zero _ _) ha,Todd.t,neg_add_eq_zero] at hz
  exact hz

private theorem cubic_inverse {R : Type} [Ring R] (a : ℕ → R) (ha : a 0 = 1)
    (c : ∀ i j, Commute (a i) (a j)) :
    Todd.s3 (Todd.virtual (fun _ => 0) a) = Todd.t a := by
  have := generated_comm a a c c c
  let g := (generated a a).subtype
  have h := congrArg g (cubic_inverse_comm (genLeft a a) (Subtype.ext ha))
  simp only [Todd.t,Todd.s3,map_neg,map_sub,map_add,map_mul,map_pow,map_ofNat,
    Todd.map_virtual,Function.comp_def,map_zero] at h
  exact h

end

variable {F : Type} [Field F] (f : K₀ →+* F) (W : Source (proj f))

def modelTerm : AddMonoid.End (CH (model f) 0) :=
  letI := charZero_stage f
  Todd.t (segAt 0 (projectivize (proj f) (proj f) (𝟙 _) (model_qp f)))

/-- ここでは相対接束ではなく、体上の滑らかな源自身の接束を使う。 -/
def absoluteS3 : CH W.Y 0 :=
  letI := charZero_stage f
  letI := source_noetherian (proj f) W
  let A := (Cotangent.models (proj f) W).1
  Todd.s3 (A3.act (CategoryStruct.comp W.f (proj f)) 0 (A4.tangent A))
    (prime 0 (genericPoint W.Y))

theorem modelTerm_eq :
    letI := charZero_stage f
    modelTerm f = Todd.s3 (A3.act (proj f) 0
      (A4.tangent (projectivize (proj f) (proj f) (𝟙 _) (model_qp f)))) := by
  have := charZero_stage f
  rw [modelTerm,tangent_action,cubic_inverse _ (seg_zero_at 0 _) (series_commute_at 0 _ _ _ _ _ _)]

theorem first_decomposition :
    letI := charZero_stage f
    correction W = modelTerm f (baseClass W) - sendAt 0 W (absoluteS3 f W) := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  let A := projectivize (proj f) (proj f) (𝟙 _) (model_qp f)
  let M := Cotangent.models (proj f)
  obtain ⟨v⟩ := comparison_over A (M W).2 W.f (Category.comp_id _).symm
  have transfer (i : ℕ) (x : CH W.Y 0) :
      sendAt 0 W (segAt 0 (M W).2 i x) = segAt 0 A i (sendAt 0 W x) := by
    unfold segAt seriesAt
    rw [comparison_moment 0 v]
    exact moment_change_at 0 rfl _ _ _ (Work.T03.descend _ W) v.square _ x
  have push := (Todd.commute _ _ _ transfer (prime 0 (genericPoint W.Y))).1
  rw [correction,tangent_relative 0 M,AddMonoidHom.sub_apply,map_sub,push,absoluteS3,
    tangent_action,cubic_inverse _ (seg_zero_at 0 _) (series_commute_at 0 _ _ _ _ _ _)]
  rfl

variable [CharZero F]

/-- 同じ三次元の源のリストで基本類と絶対接束の寄与を同時に表す。 -/
theorem realized_three {x y : CH (model f) 0} (h : Realized (proj f) 30 x y) :
    ∃ (ws : List (Source (proj f))) (z : CH (model f) 0),
      (∀ W ∈ ws, W.dim = 3) ∧ x = (ws.map baseClass).sum ∧
      y = modelTerm f x - (ws.map fun W => sendAt 0 W (absoluteS3 f W)).sum + (2 : ℤ) • z := by
  induction h with
  | src W hd =>
    refine ⟨[W],0,?_,by simp,?_⟩
    · simpa using source_three f W hd
    · simpa using first_decomposition f W
  | even u => exact ⟨[],u,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨ws,v,dw,ew,hw⟩ := ih
    obtain ⟨ts,u,dt,et,ht⟩ := ik
    refine ⟨ws ++ ts,v+u,?_,by rw [List.map_append,List.sum_append,ew,et],?_⟩
    · intro W hW
      exact (List.mem_append.mp hW).elim (dw W) (dt W)
    rw [hw,ht,map_add,List.map_append,List.sum_append]
    simp only [two_zsmul]
    abel

theorem realized_even {x y : CH (model f) 0} (h : Realized (proj f) 30 x y)
    (ha : ∀ W : Source (proj f), W.dim = 3 →
      (2 : ℤ) ∣ degreeOn f (sendAt 0 W (absoluteS3 f W)))
    (hm : (2 : ℤ) ∣ degreeOn f (modelTerm f x)) :
    (2 : ℤ) ∣ degreeOn f y := by
  obtain ⟨ws,z,hd,_,hy⟩ := realized_three f h
  rw [hy,map_add,map_sub,map_zsmul,smul_eq_mul]
  refine dvd_add (dvd_sub hm ?_) (dvd_mul_right _ _)
  rw [map_list_sum]
  apply List.dvd_sum
  intro a h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hv
  exact ha W (hd W hW)

#check first_decomposition
#check realized_three
#check realized_even
#print axioms modelTerm_eq
#print axioms first_decomposition
#print axioms realized_three
#print axioms realized_even
end H4.Stacks433.Plane
end
