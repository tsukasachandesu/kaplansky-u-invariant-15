import H4Eq10Through
import H4TowerPlanePivot
import H4Eq10Reduced

/-! # 一般点ごとに最後の方程式が平方になる多成分の切断 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open EulerGeometry.LocalCut H4.Stacks433.Euler H4.LM.Bertini H4.Work.T04.Surface
open IsLocalRing
open scoped Classical
open Hironaka H4.Work.T17 H4.LM.BaseChange
section
variable {ι : Type} (s : ι → Values X) (z : X)
    (a : ι → LocalRing z) (i : ι)
    (linear : ∀ j, j ≠ i → s j z = a j)
    (thick : ∀ I : Ideal (LocalRing z), (∀ j, j ≠ i → a j ∈ I) →
      I ⊔ Ideal.span {s i z} = I ⊔ Ideal.span {a i ^ 2})

include linear thick in
/-- The other equations can be imposed in any order, followed by the square. -/
private theorem along_square (indep : ∀ (j : ι) (I : Ideal (LocalRing z)),
    I ≤ Ideal.span (a '' {j}ᶜ) → Parameter I (a j)) {l : List ι} (hl : l.Nodup) (ni : i ∉ l)
    {I : Ideal (LocalRing z)} (hi : ∀ j ∈ l ++ [i], I ≤ Ideal.span (a '' {j}ᶜ))
    (done : ∀ j, j ≠ i → j ∉ l → a j ∈ I) :
    LocalCut.Along s z a (fun j => if j = i then 2 else 1) I (l ++ [i]) := by
  induction l generalizing I with
  | nil =>
    exact ⟨indep i I (hi i (by simp)),by simpa using thick I (fun j e => done j e (by simp)),trivial⟩
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    simp only [List.mem_cons,not_or] at ni
    obtain ⟨ne,ni⟩ := ni
    have neq : j ≠ i := Ne.symm ne
    refine ⟨indep j I (hi j (by simp)),by simp [linear j neq,neq],
      ih hl ni ?_ ?_⟩
    · intro b hb
      refine sup_le (hi b (List.mem_cons_of_mem _ hb)) ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.subset_span ⟨j,?_,rfl⟩))
      rintro (e : j = b)
      subst b
      simp [hn,neq] at hb
    · intro b hb e
      by_cases v : b = j
      · subst b; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      exact Ideal.mem_sup_left (done b hb (by simp [e,v]))

end

variable {ι : Type} [Fintype ι] {P : Scheme.{0}} {q : P ⟶ Spec (.of k)} (W : Source q)
    {L : Line W.Y} {s : ι → Values W.Y}

theorem double_components (hs : ∀ j, L.IsSection (s j)) {C : Set W.Y} (hc : IsClosed C)
    (i : ι) (cover : ∀ z ∈ locus s, Order.coheight z ≤ Fintype.card ι → maximalIn C z)
    (atGen : ∀ z, maximalIn C z → ∃ a : ι → LocalRing z,
      Transverse.Free a ∧ (∀ j, j ≠ i → s j z = a j) ∧
      ∀ I : Ideal (LocalRing z), (∀ j, j ≠ i → a j ∈ I) →
        I ⊔ Ideal.span {s i z} = I ⊔ Ideal.span {a i ^ 2}) :
    letI := source_noetherian q W
    (c₁ W 8 L ^ Fintype.card ι) (prime 8 (genericPoint W.Y)) = (2 : ℤ) • reduced C := by
  have := source_noetherian q W
  let l := (Finset.univ.erase i).toList
  let d := fun j : ι => if j = i then 2 else 1
  have mem (j : ι) : j ∈ l ↔ j ≠ i := by simp [l]
  have len : (l ++ [i]).length = Fintype.card ι := by
    have := Fintype.card_pos_iff.mpr (Nonempty.intro i)
    simp [l,Finset.card_erase_of_mem]
    omega
  have pd : ((l ++ [i]).map d).prod = 2 := by
    have h1 : (l.map d).prod = 1 := List.prod_eq_one (by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
      exact if_neg ((mem u).mp hu))
    simp [List.map_append,List.prod_append,h1,d]
  have h : Through s C d (l ++ [i]) (genericPoint W.Y) := by
    constructor
    · intro z _ cod zeros
      apply cover z (fun j => zeros j (by simp [mem,or_iff_not_imp_left]))
      rwa [Order.coheight_eq_zero.mpr (show IsMax (genericPoint W.Y) from fun _ _ =>
        genericPoint_specializes _),zero_add,len] at cod
    intro z hz g
    obtain ⟨a,free,linear,thick⟩ := atGen z hz
    have := isRegularLocalRing_stalk_of_smooth (W.f ≫ₘ q) z
    rw [generic_zero]
    exact ⟨IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _).symm,a,
      along_square s z a i linear thick free (l:=l) (I:=⊥) (Finset.nodup_toList _)
        (by simp [mem]) (fun _ _ => bot_le) (fun j hj hn => (hn ((mem _).mpr hj)).elim)⟩
  have e : parts C (genericPoint W.Y) = components C := by
    ext z
    rw [parts,Finsupp.filter_apply,if_pos (show z ≤ genericPoint W.Y from genericPoint_specializes z)]
  have res := h.cycle W.qp (fun _ => L) hs (Low.graded_of_finiteType (W.f ≫ₘ q))
    hc (fun j => by unfold d;split <;> decide) 8
  rw [e,pd,Nat.cast_ofNat,Euler.word,List.map_const',List.prod_replicate,len] at res
  exact res

#print axioms double_components
end H4.Stacks433.Eq10
end
