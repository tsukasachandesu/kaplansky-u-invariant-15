import H4EighthAvoid

/-! # 中心を動かして双曲対を一つ減らす -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Stacks433.Eighth.Quadric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

variable {W : Scheme.{0}} {L : Frames W} {n : ℕ}
    {K : Type} [Field K] [CharZero K] (p : W ⟶ Spec (.of K)) [LocallyOfFiniteType p]

def dot (u v : Fin n → L.Section) (x : W) := ∑ i, val (u i) x * val (v i) x

def AllZero (u : Fin n → L.Section) (x : W) : Prop := ∀ i, val (u i) x = 0

theorem closed_all (u : Fin n → L.Section) : IsClosed {x | AllZero u x} := by
  rw [show {x | AllZero u x} = ⋂ i, {x | val (u i) x = 0} by
    ext; simp [AllZero]]
  exact isClosed_iInter fun i => closed_zero _

include p in
omit [LocallyOfFiniteType p] in
/-- 一つの切断を選ぶ際に、残る二次式が一般点で消える二つまでの値を避ける。 -/
theorem avoid_square (t z : L.Section) {x : W} (ht : val t x ≠ 0) (b : kappa x) :
    {c : ℕ | val (move z t c) x ^ 2 = b}.Finite := by
  have := residue_char p x
  let f := fun c : ℕ => val (move z t c) x
  have inj : Function.Injective f := by
    intro a b e
    simp only [f,move,val_plus,val_times] at e
    exact Nat.cast_injective (mul_right_cancel₀ ht (add_left_cancel e))
  have small (d : kappa x) : {c | f c = d}.Finite :=
    Set.Subsingleton.finite fun _ ha _ hb => inj (Eq.trans ha (Eq.symm hb))
  by_cases h : ∃ c, f c ^ 2 = b
  · obtain ⟨a,ha⟩ := h
    refine ((small (f a)).union (small (-f a))).subset ?_
    intro c hc
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((show f c ^ 2 = b from hc).trans ha.symm)
  exact Set.finite_empty.subset (fun c hc => (h ⟨c,hc⟩).elim)

def translate (t : L.Section) (u : Fin n → L.Section) (a : Fin n → ℕ) :=
  fun i => move (u i) t (a i)

/-- L の切断だけで二次式を保つ。 -/
def adjust (t s z : L.Section) (u v : Fin n → L.Section)
    (a b : Fin n → ℕ) (c : ℕ) : L.Section :=
  minus (minus s (times c (plus z (move z t c))))
    (total fun i => plus (times (a i) (v i)) (times (b i) ((translate t u a) i)))

theorem rotate (t s z : L.Section) (u v : Fin n → L.Section)
    (a b : Fin n → ℕ) (c : ℕ) (x : W) :
    val (adjust t s z u v a b c) x * val t x +
      dot (translate t u a) (translate t v b) x + val (move z t c) x ^ 2 =
      val t x * val s x + dot u v x + val z x ^ 2 := by
  have e : dot (translate t u a) (translate t v b) x = dot u v x +
      (∑ i, ((a i : kappa x) * val (v i) x +
        (b i : kappa x) * val (translate t u a i) x)) * val t x := by
    rw [dot,dot,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [translate,move,val_plus,val_times]
    ring
  rw [e]
  simp only [adjust,val_minus,val_total,val_plus,val_times,move]
  ring

variable [AlgebraicGeometry.IsNoetherian W]

include p in
theorem choose_center (t z : L.Section) (u v : Fin n → L.Section)
    (x : W) (ht : val t x ≠ 0) :
    ∃ (a b : Fin n → ℕ) (c : ℕ),
      val (move z t c) x ^ 2 ≠ -dot (translate t u a) (translate t v b) x ∧
      ∀ y ≤ x, val t y ≠ 0 → AllZero (translate t u a) y → AllZero (translate t v b) y →
        val (move z t c) y = 0 → dim y + 2*n + 1 ≤ dim x := by
  obtain ⟨a,ha⟩ := choose_many p u t (closure {x}) isClosed_closure
  let A := translate t u a
  obtain ⟨b,hb⟩ := choose_many p v t _ (isClosed_closure.inter (closed_all A) :
    IsClosed (closure {x} ∩ {y | AllZero A y}))
  let B := translate t v b
  obtain ⟨c,nc,hc⟩ := choose_one p z t
    ((isClosed_closure.inter (closed_all A)).inter (closed_all B) :
      IsClosed ((closure {x} ∩ {y | AllZero A y}) ∩ {y | AllZero B y}))
    _ (avoid_square p t z ht (-dot A B x))
  refine ⟨a,b,c,nc,?_⟩
  intro y hy ty ay by' zy
  obtain ⟨r,⟨hr,br⟩,tr,lr⟩ := hc y ⟨⟨specializes_iff_mem_closure.mp hy,ay⟩,by'⟩ ty zy
  obtain ⟨s,⟨hs,as'⟩,ts,ls⟩ := hb r hr tr br
  obtain ⟨w,hw,_,lw⟩ := ha s hs ts as'
  have le : w ≤ x := specializes_iff_mem_closure.mpr hw
  have bound : dim w ≤ dim x := by
    by_cases back : x ≤ w
    · exact le_of_eq (congrArg dim (Specializes.antisymm le back).eq.symm)
    exact (dim_lt p ⟨le,back⟩).le
  omega

#print axioms choose_center
#print axioms rotate
end H4.Stacks433.Eighth.Quadric
end
