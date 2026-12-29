import H4Eq10Height
import H4EulerLocalComponents
import H4EulerSpreadParameter

/-! # 単純切断と閉集合の被約サイクル -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open EulerGeometry.Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical
open H4.Work.T06
variable {ι : Type} {P : Scheme.{0}} {q : P ⟶ Spec (.of k)}

def locus (s : ι → Values X) : Set X := {x | ∀ j, ¬ IsUnit (s j x)}

theorem closed_locus {s : ι → Values X} (hs : ∀ j, L.IsSection (s j)) :
    IsClosed (locus s) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨j,hj⟩ : ∃ j, IsUnit (s j x) := by
    by_contra! h
    exact hx h
  obtain ⟨U,hu,t,ht⟩ := hs j x
  refine ⟨X.basicOpen t,?_,(X.basicOpen t).isOpen,?_⟩
  · intro z hz h
    have hz' := X.basicOpen_le t hz
    have he := (X.mem_basicOpen t z hz').mp hz
    rw [ht z hz'] at he
    exact h j (isUnit_of_mul_isUnit_left he)
  · apply (X.mem_basicOpen t x hu).mpr
    rw [ht x hu]
    exact hj.mul (Units.isUnit _)

def reduced [AlgebraicGeometry.IsNoetherian X] (C : Set X) : CH X 8 := cl 8 (components C)

theorem reduced_image [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (i : Y ⟶ X) [IsClosedImmersion i] {A : Set Y} {B : Set X} (ha : IsClosed A)
    (hb : IsClosed B) (bij : Set.BijOn i A B) :
    closedPush i 8 (reduced A) = reduced B := by
  unfold reduced
  rw [← image_components i ha hb bij (fun _ _ => residueDegree_one _ _),
    ← properPush_eq_closedPush]
  rfl

theorem reduced_range [AlgebraicGeometry.IsNoetherian X] (g : Y ⟶ X)
    [IsClosedImmersion g] [IsIntegral Y] :
    reduced (Set.range g) = prime 8 (g (genericPoint Y)) := by
  have e : components (Set.range g) = Finsupp.single (g (genericPoint Y)) 1 := by
    ext z
    rw [components_value g.isClosedMap.isClosed_range]
    by_cases hz : z = g (genericPoint Y)
    · subst z
      rw [if_pos ((maximal_range _).mpr ⟨trivial,fun w _ b =>
        (Specializes.antisymm b (genericPoint_specializes w)).eq⟩),Finsupp.single_eq_same]
    rw [if_neg,Finsupp.single_eq_of_ne hz]
    intro h
    obtain ⟨y,rfl⟩ := h.1
    exact hz (h.2 _ ⟨_,rfl⟩ ((genericPoint_specializes y).map g.continuous)).symm
  rw [reduced,e,cl_single,one_zsmul]

variable [Infinite k] [Fintype ι] (W : Source q) {M : Line W.Y} {s : ι → Values W.Y}

theorem single_power (hs : ∀ j, M.IsSection (s j))
    (free : ∀ z ∈ locus s, Free (fun l => s l z)) :
    letI := source_noetherian q W
    (c₁ W 8 M ^ Fintype.card ι) (prime 8 (genericPoint W.Y)) = reduced (locus s) := by
  have := source_noetherian q W
  have h : RegularCuts (s:=s) (locus s) (fun _ => 1) Finset.univ.toList := by
    refine ⟨fun z => by simp [locus],fun z hz => ?_⟩
    exact ⟨isRegularLocalRing_stalk_of_smooth (W.f ≫ₘ q) z,_,along_once s z _ (fun _ => rfl)
      (free z hz) Finset.univ.nodup_toList (fun _ _ => bot_le)⟩
  have ht := h.formula W.qp (fun _ => M) hs (closed_locus hs) (fun _ => Nat.zero_lt_one) 8
  simpa only [Euler.word,List.map_const',List.prod_replicate,Finset.length_toList,
    Finset.card_univ,one_pow,Nat.cast_one,one_zsmul] using! ht

theorem vanishing_power (hs : ∀ j, M.IsSection (s j)) (gen : ∀ z, ∃ j, IsUnit (s j z)) :
    (c₁ W 8 M ^ Fintype.card ι) (prime 8 (genericPoint W.Y)) = 0 := by
  have := source_noetherian q W
  have ht := Euler.empty_at W.qp (fun _ => M) s hs 8 Finset.univ.toList (genericPoint W.Y)
    (by intro z _; simpa using gen z)
  simpa only [Euler.word,List.map_const',List.prod_replicate,Finset.length_toList,
    Finset.card_univ] using! ht

#print axioms single_power
#print axioms vanishing_power
end H4.Stacks433.Eq10
end
