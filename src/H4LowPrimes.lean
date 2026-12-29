import H4LowLocalization

/-! Prime cycles of codimension two above a proper closed subset of V.
They are full fibers over codimension two, or divisors over a divisor. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag Product
variable {V T S Y D : Scheme.{0}}

def Graded (T : Scheme.{0}) : Prop :=
  ∀ x y : T, y ⋖ x → Order.coheight y = Order.coheight x + 1

theorem strict_generic [IsIntegral V] {x : V} (h : x ≠ genericPoint V) :
    x < genericPoint V :=
  ⟨genericPoint_specializes x, fun e => h (Specializes.antisymm e (genericPoint_specializes x)).eq⟩

theorem no_three {x y z w : T} (hx : Order.coheight x = 2)
    (a : x < y) (b : y < z) (c : z < w) : False := by
  have le : (3 : ℕ∞) ≤ Order.coheight x := by
    calc
      (3 : ℕ∞) ≤ Order.coheight w + 1 + 1 + 1 := by
        exact add_le_add_left (add_le_add_left (add_le_add_left (bot_le : (0 : ℕ∞) ≤ Order.coheight w) 1) 1) 1
      _ ≤ _ := le_trans (add_le_add_left (add_le_add_left (Order.coheight_add_one_le c) 1) 1)
        ((add_le_add_left (Order.coheight_add_one_le b) 1).trans (Order.coheight_add_one_le a))
  rw [hx] at le
  norm_num at le

private theorem one_of_top {x y : T} (h : x ⋖ y) (hy : ∀ z, z ≤ y) :
    Order.coheight x = 1 := by
  apply le_antisymm
  · rw [Order.coheight_eq_iSup_gt_coheight]
    refine iSup₂_le fun z hz => ?_
    have hm : IsMax z := by
      intro t ht
      exact (show y ≤ z from by_contra fun e => h.2 hz ⟨hy z,e⟩) |>.trans' (hy t)
    rw [Order.coheight_eq_zero.mpr hm,zero_add]
  · exact le_trans (by simp) (Order.coheight_add_one_le h.1)

section Lift
variable [IsIntegral V] (p : T ⟶ V) [∀ x, IrreducibleSpace (p.fiber x)]
  [Flat p] [LocallyOfFinitePresentation p]

theorem lift_dim (a : FiberConditions p) (g : Graded T) {x : V} {k : ℕ}
    (h : Order.coheight x = k) : Order.coheight (liftPoint p x) = k := by
  induction k generalizing x with
  | zero =>
    rw [Nat.cast_zero] at h ⊢
    rw [Order.coheight_eq_zero]
    have e : x = genericPoint V := (Specializes.antisymm
      ((Order.coheight_eq_zero.mp h) (genericPoint_specializes x)) (genericPoint_specializes x)).eq
    rw [e]
    exact fun y _ => (le_lift p _ _).mpr (genericPoint_specializes _)
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    obtain ⟨_,⟨y,hxy,hy⟩,hb⟩ := Order.coheight_eq_coe_add_one_iff.mp h
    have hc : x ⋖ y := by
      refine ⟨hxy,fun z hz hzy => ?_⟩
      have lt := Order.coheight_strictAnti hzy (by rw [hy]; simp)
      exact lt.not_ge ((hb _ hz).trans hy.ge)
    rw [g _ _ (a.covers hc),ih hy]

theorem prime_cases (a : FiberConditions p) (g : Graded T) {t : T}
    (ht : Order.coheight t = 2) (hv : p t ≠ genericPoint V) :
    (liftPoint p (p t) = t ∧ Order.coheight (p t) = 2) ∨
    (Order.coheight (p t) = 1 ∧ t < liftPoint p (p t)) := by
  have lt := strict_generic hv
  have hle : t ≤ liftPoint p (p t) := (le_lift p _ _).mpr le_rfl
  have ch : Order.coheight (p t) ≤ 2 := by
    exact (Order.coheight_le_coheight_apply_of_strictMono (liftPoint p)
      (fun _ _ h => lift_lt p h) _).trans ((Order.coheight_anti hle).trans ht.le)
  by_cases h : liftPoint p (p t) = t
  · left
    refine ⟨h,?_⟩
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) ch)
    have he := lift_dim p a g hk.symm
    rw [h,ht] at he
    exact hk.symm.trans he.symm
  · have hlt : t < liftPoint p (p t) := ⟨hle,fun e => h (Specializes.antisymm hle e).eq⟩
    exact Or.inr ⟨one_of_top ⟨lt,fun _ i j => no_three ht hlt (lift_lt p i) (lift_lt p j)⟩
      (fun _ => genericPoint_specializes _),hlt⟩

end Lift

variable (v : V ⟶ S) (s : Y ⟶ S) (i : D ⟶ V)

def overDivisor : total (i ≫ v) s ⟶ total v s :=
  (pullbackRightPullbackFstIso v s i).inv ≫ pullback.snd i (pullback.fst v s)

instance [IsClosedImmersion i] : IsClosedImmersion (overDivisor v s i) := by
  unfold overDivisor
  infer_instance

theorem over_fst (z : total (i ≫ v) s) :
    pullback.fst v s (overDivisor v s i z) = i (pullback.fst (i ≫ v) s z) := by
  rw [←Scheme.Hom.comp_apply,overDivisor,Category.assoc,pullbackRightPullbackFstIso_inv_snd_fst]
  rfl

theorem over_snd (z : total (i ≫ v) s) :
    pullback.snd v s (overDivisor v s i z) = pullback.snd (i ≫ v) s z := by
  rw [←Scheme.Hom.comp_apply,overDivisor,Category.assoc,pullbackRightPullbackFstIso_inv_snd_snd]

theorem over_range (t : total v s) :
    t ∈ Set.range (overDivisor v s i) ↔ pullback.fst v s t ∈ Set.range i := by
  unfold overDivisor
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
    (Scheme.Hom.surjective (pullbackRightPullbackFstIso v s i).inv).range_eq,
    Set.image_univ,Scheme.Pullback.range_snd]
  rfl

theorem dim_over [IsIntegral V] [IsIntegral D] [IsClosedImmersion i]
    [∀ x, IrreducibleSpace ((pullback.fst v s).fiber x)]
    [Flat (pullback.fst v s)] [LocallyOfFinitePresentation (pullback.fst v s)]
    {t : total v s} (ht : Order.coheight t = 2) (hv : pullback.fst v s t ≠ genericPoint V)
    (hi : i (genericPoint D) = pullback.fst v s t)
    (hl : t < liftPoint (pullback.fst v s) (pullback.fst v s t))
    {z : total (i ≫ v) s} (hz : overDivisor v s i z = t) :
    Order.coheight z = 1 := by
  let p := pullback.fst v s
  obtain ⟨w,hw⟩ := (over_range v s i (liftPoint p (p t))).mpr (by
    rw [projection]; exact ⟨_,hi⟩)
  have le (u : total (i ≫ v) s) : u ≤ w := by
    apply (show overDivisor v s i u ≤ overDivisor v s i w ↔ u ≤ w from
      (overDivisor v s i).isEmbedding.toIsInducing.specializes_iff).mp
    rw [hw,le_lift,over_fst,←hi]
    exact (genericPoint_specializes _).map i.continuous
  refine one_of_top ⟨(closed_lt_iff (overDivisor v s i)).mp (by rw [hz,hw]; exact hl),?_⟩ le
  intro u hzu huw
  have h1 := (closed_lt_iff (overDivisor v s i)).mpr hzu
  have h2 := (closed_lt_iff (overDivisor v s i)).mpr huw
  rw [hz] at h1
  rw [hw] at h2
  exact no_three ht h1 h2 (lift_lt p (strict_generic hv))

end H4.Generic.Cycles.Low
end
