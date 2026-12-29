import PlanePowers

/-!
# A common polynomial denominator for a finite space of rational functions

We bound the degrees and the coefficient spaces simultaneously,
then take products of these subspaces.
-/

namespace Kap15.Hilbert.PolyBound
open Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L]

noncomputable def line (F L : Type) [Field F] [Field L] [Algebra F L] :=
  span F ({1,RatFunc.X} : Set (RatFunc L))

noncomputable def box (A : Submodule F L) (n : ℕ) : Submodule F (RatFunc L) :=
  A.map (IsScalarTower.toAlgHom F L (RatFunc L)).toLinearMap * line F L ^ n

theorem line_fg : (line F L).FG := fg_span (Set.Finite.insert _ (Set.finite_singleton _))

theorem box_fg {A : Submodule F L} (ha : A.FG) (n : ℕ) : (box A n).FG :=
  (ha.map _).mul (line_fg.pow _)

theorem expand {A B : Submodule F L} {m n : ℕ} (hab : A ≤ B) (hmn : m ≤ n) :
    box A m ≤ box B n :=
  mul_le_mul' (Submodule.map_mono hab)
    (power_grows (Submodule.one_le.mpr (subset_span (Set.mem_insert _ _))) hmn)

theorem mul (A B : Submodule F L) (m n : ℕ) :
    box A m * box B n = box (A * B) (m+n) := by
  unfold box
  rw [Submodule.map_mul,_root_.pow_add,mul_mul_mul_comm]

theorem power (A : Submodule F L) (m n : ℕ) :
    box A m ^ n = box (A^n) (m*n) := by
  unfold box
  rw [Submodule.map_pow,mul_pow,pow_mul]

theorem rank {A : Submodule F L} (ha : A.FG) (n : ℕ) :
    dim (box A n) = (n+1 : ℤ) * dim A := by
  unfold box line dim
  rw [map_mul_eq_action,Submodule.span_pow,line_pow,
    rank_expansion _ _ (rat_pow_li L n) ha,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem poly (F : Type) [Field F] [Algebra F L] (p : Polynomial L) :
    ∃ (A : Submodule F L) (n : ℕ), A.FG ∧ algebraMap (Polynomial L) (RatFunc L) p ∈ box A n := by
  let f := algebraMap (Polynomial L) (RatFunc L)
  have hc (a : L) : f (Polynomial.C a) ∈ box (F ∙ a) 0 := by
    rw [box,pow_zero,mul_one]
    refine ⟨a,mem_span_singleton_self _,?_⟩
    change RatFunc.C a = _
    exact (RatFunc.algebraMap_C a).symm
  induction p using Polynomial.induction_on with
  | C a => exact ⟨_,_,fg_span_singleton _,hc a⟩
  | add p q hp hq =>
    obtain ⟨A,m,ha,hp⟩ := hp
    obtain ⟨B,n,hb,hq⟩ := hq
    refine ⟨A ⊔ B,max m n,ha.sup hb,?_⟩
    rw [map_add]
    exact add_mem (expand le_sup_left (le_max_left _ _) hp) (expand le_sup_right (le_max_right _ _) hq)
  | monomial n a _ =>
    refine ⟨F ∙ a,n+1,fg_span_singleton _,?_⟩
    rw [map_mul,map_pow,RatFunc.algebraMap_X]
    have h := hc a
    rw [box,pow_zero,mul_one] at h
    exact mul_mem_mul h ((line F L).pow_mem_pow (subset_span (by simp)) _)

theorem common (V : Submodule F (RatFunc L)) (hv : V.FG) :
    ∃ (A : Submodule F L) (n : ℕ) (d : RatFunc L), A.FG ∧ d ≠ 0 ∧
      d ∈ box A n ∧ ∀ x ∈ V, d*x ∈ box A n := by
  induction V,hv using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨A,m,ha,hp⟩ := poly F x.num
    obtain ⟨B,n,hb,hq⟩ := poly F x.denom
    let d := algebraMap (Polynomial L) (RatFunc L) x.denom
    have hd : d ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr x.denom_ne_zero
    refine ⟨A ⊔ B,max m n,d,ha.sup hb,hd,expand le_sup_right (le_max_right _ _) hq,?_⟩
    intro y hy
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
    rw [mul_smul_comm,mul_comm d,←(div_eq_iff hd).mp (RatFunc.num_div_denom x)]
    exact smul_mem _ _ (expand le_sup_left (le_max_left _ _) hp)
  | sup V W _ _ ihV ihW =>
    obtain ⟨A,m,a,ha,ha₀,hm,hv⟩ := ihV
    obtain ⟨B,n,b,hb,hb₀,hn,hw⟩ := ihW
    refine ⟨A*B,m+n,a*b,ha.mul hb,mul_ne_zero ha₀ hb₀,?_⟩
    rw [←mul]
    refine ⟨mul_mem_mul hm hn,?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hz
    rw [mul_add,mul_right_comm a b x,mul_assoc a b y]
    exact add_mem (mul_mem_mul (hv x hx) hn) (mul_mem_mul hm (hw y hy))

end Kap15.Hilbert.PolyBound
