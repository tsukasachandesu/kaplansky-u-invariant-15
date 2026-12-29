import RatGrowth
import FiniteGrowth

/-!
# Quadratic bound on the dimensions over the second quadric

The total field has just one more transcendental parameter than the
first quadric. After extension to the field of the second quadric,
the section dimensions therefore have vanishing third differences.
-/

namespace Kap15.Hilbert
open Module Submodule Filter Kap15.Hilbert.Graded
open scoped Pointwise
variable {F K L E : Type} [Field F] [Field K] [Field L] [Field E]

theorem cubic_lower {r : Seq} (h : ∀ᶠ i in atTop, 0 < delta 3 r i) :
    ∀ᶠ i : ℕ in atTop, (i:ℤ)^3 ≤ 7 * r i := by
  let t : Seq := fun i => 7*r i - (i:ℤ)^3
  have ht : ∀ᶠ i in atTop, 0 < diff (diff (diff t)) i := by
    filter_upwards [h] with i hi
    change 0 < diff (diff (diff r)) i at hi
    simp only [t,diff_apply,Nat.cast_add,Nat.cast_one] at hi ⊢
    nlinarith
  exact (diff_pos (diff_pos (diff_pos ht))).mono fun i hi => (sub_pos.mp hi).le

theorem quadratic_bound {f g r : Seq} (hf : Lead 13 f 2) (hg : TailDeg 16 g)
    (hr : PolyTail r) (hf₀ : ∀ i, 0 ≤ f i) (hr₀ : ∀ i, 0 ≤ r i)
    (hl : ∀ᶠ i in atTop, r i * f i ≤ g i) : TailDeg 3 r := by
  have hpoly : PolyTail (delta 3 r) := hr.difference.difference.difference
  rcases hpoly.sign with p|z|n
  · have hx := hf.times_arg.times_arg.times_arg
    have hy := (tail_iff.mp hg).scale 7
    have he : ∀ᶠ i : ℕ in atTop, (i:ℤ) * (i * (i * f i)) ≤ 7 * g i := by
      filter_upwards [cubic_lower p,hl] with i hi hh
      rw [show (i:ℤ) * (i * (i * f i)) = (i:ℤ)^3 * f i by ring]
      exact (mul_le_mul_of_nonneg_right hi (hf₀ i)).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hh (by decide))
    have := hx.positive_compare hy he
    norm_num at this
  · exact tail_iff.mpr z
  · obtain ⟨i,hi,hj⟩ := (n.and (hr.nonneg (Eventually.of_forall hr₀) 3)).exists
    exact (not_lt.mpr hj hi).elim

variable [Algebra F K] [Algebra K L] [FiniteDimensional K L] [Algebra F L]
  [IsScalarTower F K L] {X : Submodule F K} {V U : Submodule F (RatFunc L)}

theorem rat_growth (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead 14 (growth X) 2)
    (hv : V.FG) : TailDeg 16 (growth V) := by
  obtain ⟨A,k,d,ha,hd,_,he⟩ := PolyBound.common V hv
  have hz : (F ∙ d) * V ≤ PolyBound.box A k := by
    intro z hz
    obtain ⟨x,hx',rfl⟩ := mem_span_singleton_mul.mp hz
    exact he x hx'
  have hf := tail_iff.mp (finite_growth hX h1 hg hx ha)
  have ht := (hf.times_arg.scale k).add (tail_iff.mp hf.next)
  simp only [mul_zero,zero_add] at ht
  apply tail_iff.mpr
  apply Lead.of_zero_bound (polynomial_growth hv) _ ht (fun i => Int.natCast_nonneg _)
  apply Eventually.of_forall
  intro n
  have hle := dim_le (pow_incl hz n) ((PolyBound.box_fg ha k).pow _)
  rw [scale_dim_pow hd,PolyBound.power,PolyBound.rank (ha.pow n)] at hle
  refine hle.trans_eq ?_
  rw [Pi.add_apply,Nat.cast_mul]
  unfold growth
  ring

variable [Algebra F E] [Algebra E (RatFunc L)] [IsScalarTower F E (RatFunc L)]
  {Z : Submodule F E}

theorem surface_bound (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead 14 (growth X) 2)
    (hv : V.FG) (hw : Z.FG) (h2 : 1 ≤ Z) (hg' : Generates Z)
    (hy : Lead 13 (growth Z) 2) (hu : U.FG) :
    TailDeg 3 (sectionDim (extend E V) (extend E U)) := by
  let p := IsScalarTower.toAlgHom F E (RatFunc L)
  let W := Z.map p.toLinearMap
  let A := (1 ⊔ W) ⊔ (V ⊔ U)
  have ha : A.FG := (finite_one.sup (hw.map _)).sup (hv.sup hu)
  have h₀ : 1 ≤ A := le_sup_left.trans le_sup_left
  have hW : W ≤ A := le_sup_right.trans le_sup_left
  have hV : V ≤ A := le_sup_left.trans le_sup_right
  have hU : U ≤ A := le_sup_right.trans le_sup_right
  have h := (tail_iff.mp (rat_growth hX h1 hg hx ha)).stride (show 0 < 3 by decide)
  rw [mul_zero] at h
  apply quadratic_bound hy (tail_iff.mpr h) (section_poly hv.span hu.span)
    (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle := section_lower hw h2 hg' ((hv.pow n).mul hu) n
  have hm : extend E (V^n * U) = (extend E V)^n * extend E U := by
    rw [←extend_pow]
    unfold extend
    rw [Submodule.mul_def,span_span_of_tower,span_mul_span]
  rw [hm] at hle
  refine hle.trans (dim_le ?_ (ha.pow (3*n)))
  change W^n * (V^n * U) ≤ A^(3*n)
  have hU' : U ≤ A^n := hU.trans (by simpa only [pow_one] using power_grows h₀ hn)
  rw [show 3*n = n+(n+n) by omega,_root_.pow_add,_root_.pow_add]
  exact mul_le_mul' (pow_incl hW _) (mul_le_mul' (pow_incl hV _) hU')

theorem surface_fiber (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead 14 (growth X) 2)
    (hV : X.map (IsScalarTower.toAlgHom F K (RatFunc L)).toLinearMap = V)
    (hw : Z.FG) (h2 : 1 ≤ Z) (hg' : Generates Z) (hy : Lead 13 (growth Z) 2) (hu : U.FG) :
    TailDeg 3 (sectionDim (extend E V) (extend E U)) :=
  surface_bound hX h1 hg hx (by rw [←hV]; exact hX.map _) hw h2 hg' hy hu

#print axioms surface_fiber
end Kap15.Hilbert
