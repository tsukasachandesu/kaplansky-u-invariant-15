import H4A7Target
import H4BShort
import H4ToddCoefficients

/-! # B1　標的の接束を次数比較の両辺から除く

源の接束だけを使った二項は、仮想接束による三成分に標的上の同じ τ を
作用させて得られる。順像の定数項が一致すれば、一次の差は法 8 で不変。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory PowerSeries
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

private theorem cancel_target {R : Type} [Ring R] (a b : ℕ → R) (hb : b 0 = 1)
    (h : ∀ i j, Commute (b i) (Todd.virtual a b j)) (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 6) :
    whitneySum b (Todd.virtual a b) n = a n := by
  have e := congrArg (coeff n) (Todd.whitney a b)
  rw [coeff_mul,← Finset.Nat.sum_antidiagonal_swap] at e
  have v (j : ℕ) (hj : j ≤ 6) : coeff j (Todd.totalSix b) = b j := by
    rw [Todd.totalSix,coeff_mk,if_pos hj]
    split
    · subst j; exact hb.symm
    · rfl
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show coeff n (Todd.totalSix a) = a n by
      rw [Todd.totalSix,coeff_mk,if_neg (by omega),if_pos ht]] at e
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  change _ = Todd.virtual a b (n-i) * coeff i (Todd.totalSix b)
  rw [v i (by omega)]
  exact (h i (n-i)).eq

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

private theorem domain_tau (W : Source p) (z : Carrier W.Y) :
    tau ((tangentData M projections).target W) (tau (cap M projections W) z) =
      tau ((tangentData M projections).domain W) z := by
  have := source_noetherian p W
  let a := (tangentData M projections).domain W
  let b := (tangentData M projections).target W
  have bb (i j) : Commute (b i) (b j) :=
    chernT_commute (M W).2 (M W).2 ((projections W).source _) ((projections W).source _)
      (over_norm projections W _) (over_norm projections W _) i j
  have ba (i j) : Commute (b i) (a j) :=
    chernT_commute (M W).2 (M W).1 ((projections W).source _) ((projections W).source _)
      (over_norm projections W _) (over_norm projections W _) i j
  have bc (i j) : Commute (b i) (cap M projections W j) :=
    central _ a b (ba i) (bb i) j
  have hb : b 0 = 1 := Todd.virtual_zero _ _
  exact (tau_mul b _ hb (Todd.virtual_zero _ _) bb bc (cap_commute M projections W) z).trans
    (DFunLike.congr_fun (tau_congr _ a (cancel_target a b hb bc)) z)

private theorem target_projection {V W : Source p} (g : W.Y ⟶ V.Y) [IsProper g]
    (e : g ≫ₘ V.f = W.f) (desc : DivisorCriterion g) (i : ℕ) (z : CH W.Y 8) :
    properPush g desc 8 ((tangentData M projections).target W i z) =
      (tangentData M projections).target V i (properPush g desc 8 z) := by
  rw [← A7.target_chern M (W:=V) (Y:=W) g e]
  exact Todd.virtual_natural (properPush g desc 8) (fun _ => 0) _ (fun _ => 0) _
    (fun _ _ => map_zero _) (fun _ => moved_push g e _ projections _ _ desc) i z

/-- 順像は通常のまま、補正に使うのは始域の接束だけ。 -/
def intrinsicData : ChernData p where
  descend := (chernData M).descend
  cap := (tangentData M projections).domain

variable [QuasiCompact p] (qp : QuasiProjective p)

def baseChern : ℕ → AddMonoid.End (CH P 8) :=
  (tangentData M projections).target (baseSource qp)

theorem intrinsic_gen (W : Source p) :
    tau (baseChern M qp) ((corrected (chernData M).terms).gen W) =
      (corrected (intrinsicData M).terms).gen W := by
  let F := properPush W.f ((chernData M).descend W) 8
  let a := (tangentData M projections).domain W
  let b := (tangentData M projections).target W
  let c := baseChern M qp
  let z := constTerm W.Y (prime 8 (genericPoint W.Y))
  have h (i : ℕ) (x : CH W.Y 8) : F (b i x) = c i (F x) :=
    target_projection M (V:=baseSource qp) (W:=W) W.f (Category.comp_id _) _ i x
  rw [← basic,← basic,← tau_one,← tau_one]
  change tau c (Work.T06.lift F (tau (cap M projections W) z)) =
    Work.T06.lift F (tau a z)
  exact (tau_move F b c h _).symm.trans (congrArg (Work.T06.lift F) (domain_tau M W z))

theorem intrinsic_first (W : Source p) :
    ((intrinsicData M).terms W).1 = ((chernData M).terms W).1 +
      Todd.t (baseChern M qp) (W.degree • prime 8 W.image) :=
  congrArg (fun z : Carrier P => z.2.1) (intrinsic_gen M qp W).symm

include qp in
/-- 正の次元差では、標的の寄与は係数還元の前に消える。 -/
theorem intrinsic_of_drop (W : Source p) (hg : 0 < gap W) :
    ((chernData M).terms W).1 = ((intrinsicData M).terms W).1 := by
  rw [intrinsic_first M qp W,degree_zero W hg,zero_zsmul,map_zero,add_zero]

variable (r : Resolution p) (d : ℤ)

theorem intrinsic_diff (W : Source p) :
    let u := (chernData M).terms
    let v := (intrinsicData M).terms
    let z := u W - W.degree • u (r.model W.image)
    v W - W.degree • v (r.model W.image) =
      (z.1, z.2 + Todd.t (baseChern M qp) z.1) := by
  let u := (chernData M).terms
  let x := (corrected u).gen W - W.degree • (corrected u).gen (r.model W.image)
  have hx : x.1 = 0 := degree_constant u r W
  have e := congrArg (@Prod.snd (CH P 8) (CH P 8 × CH P 8))
    (show tau (baseChern M qp) x =
      (corrected (intrinsicData M).terms).gen W -
        W.degree • (corrected (intrinsicData M).terms).gen (r.model W.image) by
      unfold x u
      rw [map_sub,map_zsmul,intrinsic_gen,intrinsic_gen])
  let b := baseChern M qp
  refine e.symm.trans ?_
  change (x.2.1 + Todd.t b x.1, x.2.2 + Todd.t b x.2.1 + Todd.t2 b x.1) =
    (x.2.1, x.2.2 + Todd.t b x.2.1)
  rw [hx,map_zero,map_zero,add_zero,add_zero]

include qp in
/-- 次元差零の場合も解消の次数が 1 なので同じ項が相殺される。 -/
theorem mod_two_iff_intrinsic :
    ModTwo (chernData M).terms r d ↔ ModTwo (intrinsicData M).terms r d := by
  unfold ModTwo
  refine forall_congr' fun W => forall_congr' fun _ => forall_congr' fun _ => ?_
  have e := congrArg Prod.fst (intrinsic_diff M qp r W)
  simp only [Prod.fst_sub,Prod.smul_fst] at e
  rw [← sub_eq_zero,← map_zsmul,← map_sub,← e,map_sub,map_zsmul,sub_eq_zero]

set_option maxHeartbeats 120000

omit [CharZero k] [Smooth p] [QuasiCompact p] in
private theorem change_short_pairs {u v : Terms p} (A : AddMonoid.End (CH P 8))
    (h : ∀ V, (v V).1 = (u V).1 + A (V.degree • prime 8 V.image))
    (x y : CH P 8) (hz : modFour (x,y) ∈ shortPairs u d) :
    modFour (x,y + A x) ∈ shortPairs v d := by
  let F := (residue 4 (by decide)).comp A
  let S := shortPairs v d
  have move (z : CH P 8 × CH P 4) (hmem : z ∈ shortPairs u d) :
      (z.1,z.2 + F z.1) ∈ S := by
    unfold shortPairs at hmem
    induction hmem using AddSubgroup.closure_induction with
    | mem z hs =>
      obtain ⟨V,hv,hg,rfl⟩ := hs
      refine AddSubgroup.subset_closure ⟨V,hv,hg,?_⟩
      simp only [h V,map_add,map_zsmul,F,AddMonoidHom.comp_apply]
      exact Prod.ext rfl (by dsimp only; abel)
    | zero =>
      change ((0 : CH P 8), (0 : CH P 4) + F 0) ∈ S
      rw [map_zero,add_zero]
      exact S.zero_mem
    | add a b _ _ ha hb =>
      rw [Prod.fst_add,Prod.snd_add,map_add,add_add_add_comm a.2 b.2]
      exact S.add_mem ha hb
    | neg a _ ha =>
      rw [Prod.fst_neg,Prod.snd_neg,map_neg,← neg_add]
      exact S.neg_mem ha
  rw [modFour_apply,map_add]
  rw [modFour_apply] at hz
  exact move _ hz

include qp in
/-- 二次項のずれは、補助生成元の一次項にも同じ写像が加わることで相殺される。
一次項を −2 で割る必要はなく、同じ V と係数を両成分に使える。 -/
theorem short_iff_intrinsic :
    ShortTest (chernData M).terms r d ↔ ShortTest (intrinsicData M).terms r d := by
  unfold ShortTest
  refine forall_congr' fun W => forall_congr' fun _ => forall_congr' fun _ => ?_
  let A := Todd.t (baseChern M qp)
  let u := (chernData M).terms
  let v := (intrinsicData M).terms
  let z := u W - W.degree • u (r.model W.image)
  rw [intrinsic_diff M qp r W]
  change modFour (z.1,z.2) ∈ shortPairs u d ↔ modFour (z.1,z.2 + A z.1) ∈ shortPairs v d
  refine ⟨change_short_pairs d A (intrinsic_first M qp) _ _,fun hz => ?_⟩
  have back (V : Source p) : (u V).1 = (v V).1 + (-A) (V.degree • prime 8 V.image) := by
    rw [show (v V).1 = (u V).1 + A (V.degree • prime 8 V.image) from intrinsic_first M qp V,
      AddMonoidHom.neg_apply,add_neg_cancel_right]
  have h := change_short_pairs d (-A) back _ _ hz
  rwa [AddMonoidHom.neg_apply,add_neg_cancel_right] at h

#check mod_two_iff_intrinsic
#check short_iff_intrinsic
#print axioms intrinsic_gen
#print axioms intrinsic_of_drop
#print axioms mod_two_iff_intrinsic
#print axioms short_iff_intrinsic
end H4.Stacks433.B
end
