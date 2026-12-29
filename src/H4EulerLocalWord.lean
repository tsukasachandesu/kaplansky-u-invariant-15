import H4EulerLocalPower
import H4A3Euler

/-!
# 一点での連続切断

各段で、指定された点 z を通らない余分な成分は残りの切断で消える。
よって z におけるパラメータの指数の積が、そのまま整数 Chow 群の係数となる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Bertini H4.Work.T04.Surface H4.Work.T06
namespace H4.Stacks433.EulerGeometry.LocalCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.Euler
open scoped Classical
variable {ι : Type} {k : Type} [Field k] [Infinite k] {X : Scheme.{0}}
    [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (q : QuasiProjective p)
    (L : ι → Line X) (s : ι → Values X) (hs : ∀ i, (L i).IsSection (s i))

def Along (z : X) (a : ι → LocalRing z) (d : ι → ℕ) :
    Ideal (LocalRing z) → List ι → Prop
  | _, [] => True
  | I, i :: l => Parameter I (a i) ∧
      I ⊔ Ideal.span {s i z} = I ⊔ Ideal.span {a i ^ d i} ∧
      Along z a d (I ⊔ Ideal.span {a i}) l

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem restrict_cover {x y z : X} {i : ι} {l : List ι}
    (hs : (L i).IsSection (s i))
    (cover : ∀ t : X, t ≤ x → t ≠ z → ∃ j ∈ i :: l, IsUnit (s j t))
    (xy : y ≤ x) (bad : ¬ IsUnit (s i y)) :
    ∀ t : X, t ≤ y → t ≠ z → ∃ j ∈ l, IsUnit (s j t) := by
  intro t ty ne
  obtain ⟨j,hj,u⟩ := cover t (le_trans ty xy) ne
  rcases List.mem_cons.mp hj with rfl|mem
  · have hn : ¬ IsUnit (germ ty (s j t)) := (section_mem hs ty).mpr bad
    exact (hn (u.map (germ ty))).elim
  exact ⟨j,mem,u⟩

include hs in
theorem discard {x y z : X} {i : ι} {l : List ι} {n : ℕ}
    (m : ℤ) (u : IsUnit (s i x))
    (coeff : slice (hs i) x y = n)
    (only : ∀ w : X, w ⤳ z → w ⋖ x → ¬ IsUnit (s i w) → w = y)
    (cover : ∀ t : X, t ≤ x → t ≠ z → ∃ j ∈ i :: l, IsUnit (s j t)) :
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
  apply empty_at q L s hs m l w
  intro t wt
  apply restrict_cover L s (hs i) cover adj.1.le v t wt
  rintro rfl
  exact ne (only w wt adj v)

#print axioms discard

include hs in
theorem from_point (m : ℤ) {z : X} (a : ι → LocalRing z) (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) (l : List ι) {x : X} (h : x ⤳ z)
    [reg : IsRegularLocalRing (LocalRing z ⧸ vanishing h)]
    (chain : Along s z a d (vanishing h) l)
    (cover : ∀ t : X, t ≤ x → t ≠ z → ∃ j ∈ l, IsUnit (s j t)) :
    word q L m l (prime m x) = ((l.map d).prod : ℤ) • prime m z := by
  induction l generalizing x with
  | nil =>
    have e : x = z := by
      by_contra ne
      obtain ⟨i,hi,_⟩ := cover x le_rfl ne
      exact List.not_mem_nil hi
    simp [e,Euler.word]
  | cons i l ih =>
    rw [Along] at chain
    obtain ⟨p,eq,rest⟩ := chain
    obtain ⟨u,y,k,hk,adj,bad,val,only⟩ := one_step (hd i) h (hs i) p eq
    have : IsRegularLocalRing (LocalRing z ⧸ vanishing k) := by
      rw [hk]
      exact p.regular
    rw [← hk] at rest
    rw [discard q L s hs m u val only cover,ih k rest
      (restrict_cover L s (hs i) cover adj.1.le bad),List.map_cons,List.prod_cons,
      Nat.cast_mul,mul_smul]

include hs in
/-- 途中に別成分があっても、共通零点の茎で計算した整数係数が残る。 -/
theorem at_only_zero (m : ℤ) {z : X} [IsRegularLocalRing (LocalRing z)]
    (a : ι → LocalRing z) (d : ι → ℕ) (hd : ∀ i, 0 < d i) (l : List ι)
    (chain : Along s z a d ⊥ l)
    (cover : ∀ t : X, (∀ j ∈ l, ¬ IsUnit (s j t)) → t = z) :
    word q L m l (prime m (genericPoint X)) = ((l.map d).prod : ℤ) • prime m z := by
  have : IsRegularLocalRing (LocalRing z ⧸ vanishing (genericPoint_specializes z)) := by
    rw [generic_zero]
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _).symm
  apply from_point q L s hs m a d hd l (genericPoint_specializes z)
  · rwa [generic_zero]
  intro t _ ne
  by_contra! bad
  exact ne (cover t bad)

#print axioms at_only_zero

end H4.Stacks433.EulerGeometry.LocalCut
end
