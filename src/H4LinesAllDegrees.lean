import H4LinesRecover
import H4LinesWords
import H4LinesAction

/-! # 基本類で得た六根の計算を余次元 9 以下の全ての入力に移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Stacks433.Two
attribute [local instance] smooth_root gi_root
abbrev unitGr := prime 0 (genericPoint Gr.scheme)

theorem unit_degree : unitGr ∈ degree Gr.scheme 0 0 := by
  have e : Order.coheight (genericPoint Gr.scheme) = (0 : ℕ) := by
    rw [Nat.cast_zero]; exact Order.coheight_eq_zero.mpr fun x _ => genericPoint_specializes x
  exact ⟨_,Low.single_hom e,rfl⟩

private theorem open_generic {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (u : Y ⟶ X) [IsOpenImmersion u] :
    openChow u 0 (prime 0 (genericPoint X)) = prime 0 (genericPoint Y) := by
  have e : u (genericPoint Y) = genericPoint X := by
    obtain ⟨t,ht⟩ := generalization_mem u (genericPoint_specializes (u (genericPoint Y)))
    exact (Specializes.antisymm (genericPoint_specializes _) (ht ▸
      (genericPoint_specializes t).map u.continuous)).eq.symm
  rw [← e,openChow_prime]

theorem unit_product : extendGr 0 unitGr = groundClass six := by
  have h := extendGr_spec (by decide : 0 < 10) unit_degree
  apply sub_eq_zero.mp
  have e : groundClass six ∈ degree six.Y 0 0 := axes_degree six []
  apply zero_of_restrict six 0 0 (by decide) ((degree six.Y 0 0).sub_mem h.1 e)
  rw [map_sub,h.2,spanPull,AddMonoidHom.comp_apply,pull_flat,unitGr,flatPull_top,
    open_generic,groundClass,open_generic,sub_self]

abbrev res := openChow (j six) 0

theorem axis_res (i : Fin 6) (z : CH six.Y 0) :
    res (axis six i z) = cutD i (res z) := by
  have e := coord_open six.qp (qpD six) (j six) (six.proj i) 0 1 z
  rw [pow_one,pow_one] at e
  exact e

theorem axis_weight (v : Fin 6 → ℚ) (i : Fin 6) (d : ℕ) (hd : d < 14) (z : CH six.Y 0) :
    measure 6 v (d+1) (axis six i z) = v i * measure 6 v d z :=
  measure_axis v i d hd z

/-- 比較する二つの類を同じ単項式で切る。 -/
def aligned (v : Fin 6 → ℚ) (k d : ℕ) : AddSubgroup (CH six.Y 0) where
  carrier := {z | ∃ w ∈ degree six.Y 0 (d+k), res w = localC k (res z) ∧
    measure 6 v (d+k) w = Vieta.signed v k * measure 6 v d z}
  zero_mem' := ⟨0,AddSubgroup.zero_mem _,by rw [map_zero,map_zero],by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu,eu,mu⟩ ⟨w,hw,ew,mw⟩
    exact ⟨u+w,AddSubgroup.add_mem _ hu hw,by rw [map_add,map_add,map_add,eu,ew],
      by rw [map_add,map_add,mu,mw,mul_add]⟩
  neg_mem' := by
    rintro a ⟨w,hw,ew,mw⟩
    exact ⟨-w,AddSubgroup.neg_mem _ hw,by rw [map_neg,map_neg,map_neg,ew],
      by rw [map_neg,map_neg,mw,mul_neg]⟩

theorem aligned_word (v : Fin 6 → ℚ) (hv : Function.Injective v) (k : ℕ) (hk : k ≤ 6)
    (l : List (Fin 6)) (hl : l.length+k < 10) :
    axes six l (groundClass six) ∈ aligned v k l.length := by
  induction l with
  | nil =>
    have a := extendGr_spec (show 0+k < 10 by omega) (C_degree k unit_degree)
    have b := (extendGr_spec (by decide : 0 < 10) unit_degree).2
    rw [unit_product] at b
    have h := sample_chern (by decide) unit_degree v hv k hk
    unfold sample at h
    rw [unit_product] at h
    refine ⟨_,a.1,?_,h⟩
    change res _ = localC k (res (groundClass six))
    rw [res,a.2,b,span_C]
  | cons i l ih =>
    rw [List.length_cons] at hl
    obtain ⟨w,hw,ew,mw⟩ := ih (by omega)
    rw [axes_cons,List.length_cons]
    refine ⟨axis six i w,?_,?_,?_⟩
    · rw [show l.length+1+k = l.length+k+1 by omega]
      simpa only [pow_one] using axis_degree i 1 hw
    · rw [axis_res,ew,C_commute,axis_res]
    · rw [show l.length+1+k = l.length+k+1 by omega,axis_weight _ _ _ (by omega),
        axis_weight _ _ _ (by omega),mw,mul_left_comm]

theorem sample_C (v : Fin 6 → ℚ) (hv : Function.Injective v)
    {d : ℕ} {x : CH Gr.scheme 0} (hx : x ∈ degree Gr.scheme 0 d)
    (k : ℕ) (hd : d+k < 10) :
    sample v (d+k) (C k x) = Vieta.signed v k * sample v d x := by
  have a := extendGr_spec (show d < 10 by omega) hx
  have b := extendGr_spec hd (C_degree k hx)
  by_cases hk : k ≤ 6
  · have h : extendGr d x ∈ aligned v k d := by
      apply homogeneous_axes 6 d _ _ a.1
      rintro l rfl
      exact aligned_word v hv k hk l hd
    obtain ⟨w,hw,ew,mw⟩ := h
    have e : extendGr (d+k) (C k x) = w := by
      apply sub_eq_zero.mp
      apply zero_of_restrict six 0 _ hd (AddSubgroup.sub_mem _ b.1 hw)
      rw [map_sub,b.2,span_C,← a.2]
      exact sub_eq_zero.mpr ew.symm
    unfold sample
    rw [e,mw]
  have e : extendGr (d+k) (C k x) = 0 := by
    apply zero_of_restrict six 0 _ hd b.1
    rw [b.2,C,rankSix,if_neg (by omega),if_neg hk,AddMonoidHom.zero_apply,map_zero]
  have z : Vieta.elementary v k = 0 := by
    have e : (Finset.univ : Finset (Fin 6)).card < k := by
      rw [Finset.card_univ,Fintype.card_fin]; omega
    rw [Vieta.elementary_eq_sum,Finset.powersetCard_eq_empty.mpr e,Finset.sum_empty]
  rw [sample,e,map_zero,Vieta.signed,z,mul_zero,zero_mul]

#check sample_C
#print axioms sample_C
end H4.Stacks433.EulerGeometry.Lines.Rays
end
