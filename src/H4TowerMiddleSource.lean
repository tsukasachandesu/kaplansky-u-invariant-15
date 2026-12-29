import H4TowerMiddlePush
import H4TowerMiddleTail

/-! # 整除しない場合の台を特定する

拡大前に高々四次元の点を一つ取り、一般変換の体に移った後も
その点の閉包上にある滑らかな源だけを使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

open H4.Work.T17 H4.Generic.Cycles.Low H4.LM.BaseChange
open H4.Tower.Cayley
namespace Middle

theorem height_of_degree (i : ℕ) (t : model f)
    (hne : degreeOn f (Two.Ground.U f i (prime 0 t)) ≠ 0) : Order.height t = i := by
  have := charZero_stage f
  have a := height_add (Family.proj f) t
  have fin : Order.height (genericPoint (model f)) ≠ ⊤ := by
    have h := (krullDim_trdeg (Family.proj f)).1
    rw [← Order.height_top_eq_krullDim] at h
    change Order.height (⊤ : model f) ≠ ⊤
    rw [WithBot.coe_injective h]
    simp
  have ht : Order.coheight t ≠ ⊤ := fun he => fin (by rw [← a,he,add_top])
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
  have h : prime 0 t ∈ degree (model f) 0 n := ⟨_,single_hom hn.symm,rfl⟩
  obtain ⟨z,hz,ez⟩ := Two.Universal.act_degree (Family.proj f) (tautological f) 0 i h
  change QuotientAddGroup.mk z = Two.Ground.U f i (prime 0 t) at ez
  by_contra bad
  apply hne
  rw [← ez,degreeOn,cycleDegree_sum]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases d : 0 < residueDegree (Family.proj f) x
  · have hh := height_add (Family.proj f) x
    rw [closed_height_zero x ((residueDegree_pos_iff_closed _ _).mp d),zero_add,
      hz x (Finsupp.mem_support_iff.mp hx),Nat.cast_add,← a,← hn,add_comm (n:ℕ∞)] at hh
    exact False.elim (bad (WithTop.add_right_cancel (by rw [hn]; exact ht) hh.symm))
  rw [Nat.eq_zero_of_not_pos d,Nat.cast_zero,zero_mul]

theorem bad_prime (i : ℕ) (z : Cycles.Cycle (model f))
    (bad : ¬ (8:ℤ) ∣ degreeOn f (Two.Ground.U f i (cl 0 z))) :
    ∃ t : model f, z t ≠ 0 ∧ ¬ (8:ℤ) ∣ degreeOn f (Two.Ground.U f i (prime 0 t)) := by
  by_contra h
  let P := (AddSubgroup.zmultiples (8:ℤ)).comap ((degreeOn f).comp (Two.Ground.U f i))
  apply bad
  rw [← Int.mem_zmultiples_iff]
  refine of_primes P z fun t ht => ?_
  change degreeOn f (Two.Ground.U f i (prime 0 t)) ∈ AddSubgroup.zmultiples (8:ℤ)
  rw [Int.mem_zmultiples_iff]
  exact not_not.mp fun h' => h ⟨t,ht,h'⟩

theorem bad_source (b : F →+* E) (i : ℕ) (y : CH (model f) 0)
    (bad : ¬ (8:ℤ) ∣ degreeOn f (Two.Ground.U f i y)) :
    ∃ W : Source (Family.proj (b.comp f)),
      Order.height (modelMap f b rfl W.image) = i ∧
      ¬ (8:ℤ) ∣ degreeOn (b.comp f) (Two.Ground.U (b.comp f) i
        (sendAt 0 W (prime 0 (genericPoint W.Y)))) := by
  have := charZero_stage (b.comp f)
  have : Flat (modelMap f b rfl) :=
    MorphismProperty.of_isPullback (model_square f b rfl).flip (Gr.fpqc_field b).1.2
  obtain ⟨z,rfl⟩ := cl_surj 0 y
  obtain ⟨t,_,ht⟩ := bad_prime f i z bad
  have dim := height_of_degree f i t (fun he => ht (by rw [he]; exact dvd_zero _))
  rw [← degree_base f b,base_sub] at ht
  obtain ⟨u,hu,h⟩ := bad_prime (b.comp f) i
    (pullCycle (modelMap f b rfl) (Finsupp.single t 1)) ht
  have eq : modelMap f b rfl u = t := by
    rw [pull_value] at hu
    split at hu
    · exact not_not.mp fun ne => hu (Finsupp.single_eq_of_ne ne)
    · contradiction
  let R := IAS.resolution (Family.proj (b.comp f)) (model_qp (b.comp f))
  let W := R.model u
  have im : W.image = u := R.image u
  refine ⟨W, by rw [im,eq]; exact dim, ?_⟩
  have hd := W.degree_eq_of_birational (R.dim u) (R.birational u)
  rw [Source.degree,if_pos (R.dim u)] at hd
  have push : sendAt 0 W (prime 0 (genericPoint W.Y)) = prime 0 u := by
    refine (properPush_single W.f (Work.T03.descend _ W) 0 (genericPoint W.Y)).trans ?_
    change (W.f.residueDegree (genericPoint W.Y) : ℤ) • prime 0 W.image = prime 0 u
    rw [hd,one_smul,im]
  rw [push]
  exact h

#print axioms height_of_degree
#print axioms bad_prime
#print axioms bad_source
end Middle
end H4.Stacks433.EightNine
end
