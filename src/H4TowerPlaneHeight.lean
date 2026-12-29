import H4EulerLocalWord
import H4A3Coordinates

/-! # 切断後の次元に届かない共通零点を捨てる
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open EulerGeometry.LocalCut H4.Stacks433.Euler H4.LM.Bertini H4.Work.T04.Surface
open IsLocalRing
open scoped Classical
variable {ι : Type} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (q : QuasiProjective p)
    (L : ι → Line X) (s : ι → Values X) (hs : ∀ i, (L i).IsSection (s i))
    (gr : Low.Graded X)

include hs gr in
/-- `Euler.empty_at` with an upper bound on the codimension tested. -/
theorem empty_through (m : ℤ) (ls : List ι) (x : X)
    (cover : ∀ y : X, y ≤ x → Order.coheight y ≤ Order.coheight x + ls.length → ∃ i ∈ ls, IsUnit (s i y)) :
    word q L m ls (prime m x) = 0 := by
  suffices ∀ d : ℕ, ∀ (l : List ι), l.length ≤ d → ∀ t : X,
      (∀ y : X, y ≤ t → Order.coheight y ≤ Order.coheight t + l.length → ∃ i ∈ l, IsUnit (s i y)) → word q L m l (prime m t) = 0 from
    this _ ls le_rfl x cover
  intro d
  induction d with
  | zero =>
    intro l hl t hc
    obtain ⟨i,hi,_⟩ := hc t le_rfl le_self_add
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)] at hi
  | succ d ih =>
    intro l hl t hc
    obtain ⟨i,hi,hu⟩ := hc t le_rfl le_self_add
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
    rw [word_append,word_cons,(word_commute q L m i b).eq,← mul_assoc,← word_append,
      show ∀ (f g : AddMonoid.End (CH X m)) z, (f*g) z = f (g z) from fun _ _ _ => rfl,cap_slice q m (hs i) hu]
    apply Low.of_primes (word q L m (a ++ b)).ker
    intro y hy
    have step := slice_supp (hs i) hy
    have bad : ¬ IsUnit (s i y) := fun e =>
      hy ((slice_at (hs i) hu y).trans (coefficient_unit e t))
    apply ih (a ++ b) (by simp only [List.length_append,List.length_cons] at hl ⊢; omega) y
    intro z hz hdim
    rw [gr _ _ step, List.length_append,Nat.cast_add] at hdim
    obtain ⟨j,hj,unit⟩ := hc z (hz.trans step.1.le) (by
      rw [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_succ]
      convert hdim using 1
      ac_rfl)
    refine ⟨j,?_,unit⟩
    rw [List.mem_append,List.mem_cons] at hj
    rw [List.mem_append]
    rcases hj with ha|he|hb
    · exact Or.inl ha
    · subst j
      refine (bad ?_).elim
      rw [← Ideal.span_singleton_eq_top,← span_germ (hs i) hz]
      exact Ideal.span_singleton_eq_top.mpr (unit.map (germ hz))
    · exact Or.inr hb

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem restrict_through {x y z : X} {i : ι} {l : List ι}
    (hs : (L i).IsSection (s i))
    (cover : ∀ t : X, t ≤ x → t ≠ z → Order.coheight t ≤ Order.coheight z → ∃ j ∈ i :: l, IsUnit (s j t))
    (xy : y ≤ x) (bad : ¬ IsUnit (s i y)) :
    ∀ t : X, t ≤ y → t ≠ z → Order.coheight t ≤ Order.coheight z → ∃ j ∈ l, IsUnit (s j t) := by
  intro t ty ne ht
  obtain ⟨j,hj,u⟩ := cover t (le_trans ty xy) ne ht
  rcases List.mem_cons.mp hj with rfl|mem
  · have hn : ¬ IsUnit (germ ty (s j t)) := (section_mem hs ty).mpr bad
    exact (hn (u.map (germ ty))).elim
  exact ⟨j,mem,u⟩

include hs gr in
theorem discard_through {x y z : X} {i : ι} {l : List ι} {n : ℕ}
    (m : ℤ) (u : IsUnit (s i x))
    (coeff : slice (hs i) x y = n)
    (cod : Order.coheight z = Order.coheight x + (i :: l).length)
    (only : ∀ w : X, w ⤳ z → w ⋖ x → ¬ IsUnit (s i w) → w = y)
    (cover : ∀ t : X, t ≤ x → t ≠ z → Order.coheight t ≤ Order.coheight z → ∃ j ∈ i :: l, IsUnit (s j t)) :
    word q L m (i :: l) (prime m x) = (n : ℤ) • word q L m l (prime m y) := by
  rw [word_cons,(word_commute q L m i l).eq]
  change word q L m l (first (L i) q m (prime m x)) = _
  rw [cap_slice q m (hs i) u,← map_zsmul,← cl_single,← sub_eq_zero,← map_sub,← map_sub]
  apply Low.of_primes (word q L m l).ker
  intro w hw
  have ne : w ≠ y := by
    rintro rfl
    exact hw (by rw [Finsupp.sub_apply,Finsupp.single_eq_same,coeff,sub_self])
  rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne ne,sub_zero] at hw
  have adj := slice_supp (hs i) hw
  have v : ¬ IsUnit (s i w) := fun e => hw ((slice_at (hs i) u w).trans (coefficient_unit e x))
  apply empty_through q L s hs gr m l w
  intro t wt ht
  apply restrict_through L s (hs i) cover adj.1.le v t wt
  · rintro rfl
    exact ne (only w wt adj v)
  rw [cod,List.length_cons,Nat.cast_succ,add_comm (l.length : ℕ∞),← add_assoc,← gr _ _ adj]
  exact ht



include hs gr in
theorem from_generic (m : ℤ) {z : X} (a : ι → LocalRing z) (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) (l : List ι) {x : X} (h : x ⤳ z)
    [reg : IsRegularLocalRing (LocalRing z ⧸ vanishing h)]
    (cod : Order.coheight z = Order.coheight x + l.length)
    (chain : Along s z a d (vanishing h) l)
    (cover : ∀ t : X, t ≤ x → t ≠ z → Order.coheight t ≤ Order.coheight z → ∃ j ∈ l, IsUnit (s j t)) :
    word q L m l (prime m x) = ((l.map d).prod : ℤ) • prime m z := by
  induction l generalizing x with
  | nil =>
    have e : x = z := by
      by_contra ne
      obtain ⟨i,hi,_⟩ := cover x le_rfl ne (by rw [cod];exact le_self_add)
      exact List.not_mem_nil hi
    simp [e,Euler.word]
  | cons i l ih =>
    rw [LocalCut.Along] at chain
    obtain ⟨p,eq,rest⟩ := chain
    obtain ⟨u,y,k,hk,adj,bad,val,only⟩ := one_step (hd i) h (hs i) p eq
    have : IsRegularLocalRing (LocalRing z ⧸ vanishing k) := by
      rw [hk]
      exact p.regular
    rw [← hk] at rest
    rw [discard_through q L s hs gr m u val cod only cover,ih k
      (by rw [cod,List.length_cons,Nat.cast_succ,gr _ _ adj];ac_rfl) rest
      (restrict_through L s (hs i) cover adj.1.le bad),List.map_cons,List.prod_cons,
      Nat.cast_mul,mul_smul]



#print axioms empty_through
#print axioms from_generic
end H4.Stacks433.Plane
end
