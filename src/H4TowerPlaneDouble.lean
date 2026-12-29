import H4TowerPlaneHeight
import H4EulerSpreadParameter

/-! # 一般点で一つだけ平方になる切断の Chow 類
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
variable {ι : Type} [Fintype ι] (s : ι → Values X) (z : X)
    (a : ι → LocalRing z) (i : ι)
    (linear : ∀ j, j ≠ i → s j z = a j)
    (thick : ∀ I : Ideal (LocalRing z), (∀ j, j ≠ i → a j ∈ I) →
      I ⊔ Ideal.span {s i z} = I ⊔ Ideal.span {a i ^ 2})

include linear thick in
/-- The other equations can be imposed in any order, followed by the square. -/
private theorem along_last (indep : ∀ (j : ι) (I : Ideal (LocalRing z)),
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

variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (q : QuasiProjective p)
    {L : Line X} (hs : ∀ j, L.IsSection (s j))

include hs linear thick in
/-- A smooth ambient space, one generic component and a single quadratic
equation transverse to the other cuts suffice. No smoothness of the partial
intersections or constancy of the pivot at specializations is required. -/
theorem double_at [IsRegularLocalRing (LocalRing z)]
    (cod : Order.coheight z = Fintype.card ι)
    (red : Ideal.span (Set.range a) = maximalIdeal (LocalRing z))
    (cover : ∀ t : X, (∀ j, ¬ IsUnit (s j t)) → t ≤ z) (m : ℤ) :
    (first L q m ^ Fintype.card ι) (prime m (genericPoint X)) = (2 : ℤ) • prime m z := by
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
  have rank : (maximalIdeal (LocalRing z)).spanFinrank =
      (maximalIdeal (ResidueField (LocalRing z))).spanFinrank + Fintype.card ι := by
    rw [maximalIdeal_eq_bot,Submodule.spanFinrank_bot,zero_add]
    have e : ((maximalIdeal (LocalRing z)).spanFinrank : ℕ∞) = Fintype.card ι := by
      apply WithBot.coe_injective
      rw [← cod,← ringKrullDim_stalk_eq_coheight]
      exact IsRegularLocalRing.spanFinrank_maximalIdeal
    exact_mod_cast e
  have chain := along_last s z a i linear thick
    (Spread.equations (IsLocalRing.residue _) residue_surjective a
      (ker_residue.trans red.symm) rank)
    (l:=l) (I:=⊥) (Finset.nodup_toList _) (by simp [mem]) (fun _ _ => bot_le)
    (fun j hj hn => (hn ((mem _).mpr hj)).elim)
  have : IsRegularLocalRing (LocalRing z ⧸ vanishing (genericPoint_specializes z)) := by
    rw [generic_zero]
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _).symm
  have cg : Order.coheight z = Order.coheight (genericPoint X) + (l ++ [i]).length := by
    rw [Order.coheight_eq_zero.mpr (show IsMax (genericPoint X) from fun _ _ =>
      genericPoint_specializes _),zero_add,len,cod]
  have h := from_generic q (fun _ => L) s hs (Low.graded_of_finiteType p) m a d
    (fun j => by unfold d;split <;> decide) (l ++ [i]) (genericPoint_specializes z) cg
    (by rwa [generic_zero]) (by
      intro t _ ne ht
      by_contra! bad
      have tz := cover t (fun j => bad j (by simp [mem,or_iff_not_imp_left]))
      have lt : t < z := lt_of_le_not_ge tz (fun e => ne (Specializes.antisymm e tz).eq)
      have hz : Order.coheight z < ⊤ := by rw [cod]; simp
      exact (Order.coheight_strictAnti lt hz).not_ge ht)
  rw [pd,Nat.cast_ofNat,Euler.word,List.map_const',List.prod_replicate,len] at h
  exact h

#print axioms double_at
end H4.Stacks433.Plane
end
