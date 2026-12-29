import H4SchubertEight

/-! Intersection with the opposite Schubert cycle detects exactly the row (8).
The test is evaluated on actual cycles before passing to rational equivalence. -/
noncomputable section
open Module AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
namespace H4.Orthogonal.BigCell.Schubert
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

def row : Shape where
  part := fun i => if i = 0 then 8 else 0
  decreasing := by intro i j h; dsimp only; split <;> split <;> omega
  strict := by intro i j h; split <;> split <;> omega
  weight := by simp

theorem single_iff_row (p : Shape) : SingleRow p ↔ p = row := by
  constructor
  · intro h
    obtain ⟨h0,_,he⟩ := single_row_values p h
    have eq : p.part = row.part := by
      funext i
      by_cases hi : i = 0
      · subst i; exact h0
      · have hz := not_ne_iff.mp (mt (he i) hi)
        simp [row,hi,hz]
    cases p
    cases eq
    rfl
  · rintro rfl
    rfl

variable {K : Type} [Field K] {W : Scheme.{0}} {j : affine 5 K ⟶ W}
  (d : Realization j 15)

/-- A Schubert representative is specified by its flag equations on all residue fields. -/
def Represents (p : Shape) (x : W) : Prop :=
  ∀ w : W, ∃ L : Levels (d.frame w), w ∈ closure ({x} : Set W) ↔ Meets L p (d.plane w)

theorem rep_row {x : W} (h : Represents d row x) : x = j (incidencePt 5 K) := by
  have e : closure ({x} : Set W) = closure {j (incidencePt 5 K)} := by
    ext w
    obtain ⟨L,hl⟩ := h w
    rw [hl,single_iff L row ((single_iff_row _).mpr rfl),d.incidence]
  exact (specializes_iff_mem_closure.mpr (e.ge (subset_closure (Set.mem_singleton _)))).antisymm
    (specializes_iff_mem_closure.mpr (e.le (subset_closure (Set.mem_singleton _)))) |>.eq

theorem empty_meet {x : W} {p : Shape} (h : Represents d p x) (hp : p ≠ row) :
    closure ({x} : Set W) ∩ closure {j (schubertPt 5 K)} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨hl,hr⟩
  obtain ⟨L,he⟩ := h w
  exact excludes L p (mt (single_iff_row p).mp hp) _ (he.mp hl) ((d.schubert w).mp hr)

variable [AlgebraicGeometry.IsNoetherian W]

theorem components_nil : components (∅ : Set W) = 0 := by
  unfold components
  apply Finset.sum_eq_zero
  intro x _
  exact x.property.elim

/-- The intersection formula for every admissible shape of weight eight. -/
theorem delta_cycle [IsOpenImmersion j] {x : W} {p : Shape} (h : Represents d p x) :
    productCycle (𝟙 W) (𝟙 W) (Finsupp.single x 1)
      (Finsupp.single (j (schubertPt 5 K)) 1) =
    if p = row then Finsupp.single (j (originPt 5 K)) 1 else 0 := by
  by_cases hp : p = row
  · subst p
    rw [if_pos rfl,rep_row d h]
    have he := d.global_cycle 0
    rw [(intersection 5 K).2.2 0,one_smul] at he
    exact he
  · rw [if_neg hp,product_single,one_mul,one_smul]
    change components (closure ({x} : Set W) ∩ closure {j (schubertPt 5 K)}) = _
    rw [empty_meet d h hp,components_nil]

variable (π : W ⟶ Spec (.of K))

def testCycle (j : affine 5 K ⟶ W) (π : W ⟶ Spec (.of K)) : H4.Generic.Cycles.Cycle W →+ ZMod 8 where
  toFun z := ((pushCycle π (productCycle (𝟙 W) (𝟙 W) z (Finsupp.single
    (j (schubertPt 5 K)) 1)) (π (j (originPt 5 K))) : ℤ) : ZMod 8)
  map_zero' := by simp
  map_add' := by intros; simp

theorem delta [IsOpenImmersion j] (e : j ≫ π = chartBase K)
    {x : W} {p : Shape} (h : Represents d p x) :
    testCycle j π (Finsupp.single x 1) = if p = row then 1 else 0 := by
  simp only [testCycle,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [delta_cycle d h]
  split
  · rw [pushCycle_single,origin_degree π e,Finsupp.single_eq_same,Nat.cast_one,one_mul,Int.cast_one]
  · simp

#print axioms delta_cycle
#print axioms delta
end H4.Orthogonal.BigCell.Schubert
end
