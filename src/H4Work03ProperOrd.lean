import H4PrincipalProjection
import Mathlib.AlgebraicGeometry.OrderOfVanishing

/-! # 主因子の二つの定義と有理係数の点サイクル

openai/math の IntersectionTheory/ProjectionFormula/Affine/DivisorNorm と
CyclePushforward が使う座標に移す。整数サイクルの等式を回収してから係数を落とす。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles H4.LM H4.LM.LogModel
open H4.Generic.Cycles.Product
namespace H4.Work.T03
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] {X Y : Scheme.{0}}

def rational (X : Scheme.{0}) : Z X →+ (X →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom

@[simp] theorem rational_apply (z : Z X) (x : X) : rational X z x = (z x : ℚ) := rfl

theorem rational_injective (X : Scheme.{0}) : Function.Injective (rational X) := by
  intro z w h
  ext x
  exact Int.cast_injective (show (z x : ℚ) = (w x : ℚ) from DFunLike.congr_fun h x)

/-- 公開版の pointPushforward と同じ点ごとの線形結合。 -/
def pointPush (f : X ⟶ Y) : (X →₀ ℚ) →ₗ[ℚ] (Y →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun x => Finsupp.single (f x) (f.residueDegree x : ℚ))

theorem rational_single (x : X) (m : ℤ) :
    rational X (Finsupp.single x m) = Finsupp.single x (m : ℚ) := by
  classical
  ext y
  by_cases h : y = x <;> simp [h]

theorem rational_directImage (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (z : Z X) :
    rational Y (directImage f z) = pointPush f (rational X z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add]
  | single x m =>
    rw [directImage_single,rational_single,rational_single,pointPush,
      Finsupp.linearCombination_single,Finsupp.smul_single,smul_eq_mul]
    by_cases h : f.residueDegree x = 0
    · simp [h]
    · have e : Order.height x = Order.height (f x) :=
        (ResidueHeight.height_image p f x h).symm
      simp [e]

/-- 整数サイクルでの等式に戻す段階。Chow 群に対する単射性は使わない。 -/
theorem directImage_eq_iff (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (z : Z X) (w : Z Y) :
    directImage f z = w ↔ pointPush f (rational X z) = rational Y w := by
  rw [← rational_directImage p, (rational_injective Y).eq_iff]

variable [IsIntegral X] [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
private theorem colength_generic (y : X) (a : LocalRing y) :
    colength (genericPoint_specializes y) a = Ring.ord (LocalRing y) a := by
  have inj : Function.Injective (atGeneric y) :=
    IsFractionRing.injective (LocalRing y) X.functionField
  have eq : vanishing (genericPoint_specializes y) = ⊥ := by
    ext b
    change atGeneric y b ∈ IsLocalRing.maximalIdeal X.functionField ↔ b = 0
    rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot,map_eq_zero_iff _ inj]
  rw [colength,eq,sup_eq_right.mpr bot_le,Ring.ord,Module.length_quotient]

private theorem ord_germ {y : X} (hy : Order.coheight y = 1)
    {a : LocalRing y} (ha : IsUnit (atGeneric y a)) {m : ℕ}
    (e : colength (genericPoint_specializes y) a = m) :
    X.ord (atGeneric y a) y = (m : ℤ) := by
  have nn : a ≠ 0 := fun h => ha.ne_zero (by rw [h,map_zero])
  have : Ring.KrullDimLE 1 (LocalRing y) := krullDimLE_of_coheight_le hy.le
  rw [Scheme.ord_eq_iff hy ha.ne_zero]
  rw [colength_generic] at e
  change Ring.ordFrac (LocalRing y) (algebraMap (LocalRing y) X.functionField a) = _
  rw [Ring.ordFrac_eq_ord _ nn,
    Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_iff_ne_zero.mpr nn) e]

omit [IsLocallyNoetherian X] in
private theorem cov_iff (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (y : X) :
    y ⋖ genericPoint X ↔ Order.coheight y = 1 := by
  constructor
  · intro h
    rw [Low.graded_of_finiteType s _ _ h,Curve.generic_height,zero_add]
  · intro h
    have hne : y ≠ genericPoint X := by
      intro e
      rw [e,Curve.generic_height] at h
      exact zero_ne_one h
    have hg : y < genericPoint X :=
      ⟨genericPoint_specializes y,fun e => hne (Specializes.antisymm e (genericPoint_specializes y)).eq⟩
    refine ⟨hg,fun z hy hz => ?_⟩
    have a := Order.coheight_add_one_le hy
    have b := Order.coheight_add_one_le hz
    rw [h] at a
    rw [Curve.generic_height,zero_add] at b
    exact (show ¬(1:ℕ∞) + 1 ≤ 1 by norm_num) ((add_le_add_left b 1).trans a)

theorem hasOrder_iff (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {y : X}
    (h : y ⋖ genericPoint X) (u : (LocalRing (genericPoint X))ˣ) (r : ℤ) :
    HasOrder h.1.le u.val r ↔ X.ord u.val y = r := by
  have hy := (cov_iff s y).mp h
  have order (a b : LocalRing y) (ha : IsUnit (atGeneric y a)) (hb : IsUnit (atGeneric y b))
      (e : atGeneric y a = u.val * atGeneric y b) {m n : ℕ}
      (hm : colength h.1.le a = m) (hn : colength h.1.le b = n) :
      X.ord u.val y = (m : ℤ) - n := by
    rw [eq_sub_iff_add_eq,← ord_germ hy ha hm,← ord_germ hy hb hn,e]
    exact (Scheme.ord_mul u.ne_zero hb.ne_zero).symm
  constructor
  · rintro ⟨a,b,m,n,ha,hb,e,hm,hn,rfl⟩
    change atGeneric y a - u.val * atGeneric y b ∈ IsLocalRing.maximalIdeal X.functionField at e
    rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot,sub_eq_zero] at e
    exact order a b ha hb e hm hn
  · rintro rfl
    obtain ⟨a,b,ha,hb,e⟩ := local_fraction h.1.le u.val u.isUnit
    obtain ⟨m,hm⟩ := finite_colength _ _ h a ha
    obtain ⟨n,hn⟩ := finite_colength _ _ h b hb
    exact ⟨a,b,m,n,ha,hb,by rw [e,sub_self]; exact Ideal.zero_mem _,hm,hn,order a b ha hb e hm hn⟩

theorem divOf_iff_ord (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (u : (LocalRing (genericPoint X))ˣ) (z : Z X) :
    DivOf (genericPoint X) u z ↔ ∀ y, rational X z y = (X.ord u.val y : ℚ) := by
  simp only [rational_apply,Int.cast_inj]
  constructor
  · intro hz y
    by_cases h : y ⋖ genericPoint X
    · exact ((hasOrder_iff s h u _).mp (hz.2 y h)).symm
    · rw [Scheme.ord_eq_zero_of_coheight_neq_one (mt (cov_iff s y).mpr h)]
      exact not_ne_iff.mp (fun hn => h (hz.1 _ hn))
  · intro e
    refine ⟨fun y hy => (cov_iff s y).mpr ?_,fun y h => (hasOrder_iff s h u _).mpr (e y).symm⟩
    by_contra hn
    exact hy ((e y).trans (Scheme.ord_eq_zero_of_coheight_neq_one hn _))

#print axioms divOf_iff_ord
#print axioms rational_directImage
#print axioms directImage_eq_iff
end H4.Work.T03
end
