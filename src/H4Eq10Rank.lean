import H4Eq10Local

/-! # 独立なパラメータ列で切った局所商の正則性と次元差 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing H4.LM H4.LM.Bertini
open H4.Generic.Cycles H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.LocalCut
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000
variable {ι R S : Type} [CommRing R] [CommRing S]

theorem parameter_dimension [IsLocalRing R] {I : Ideal R} [IsRegularLocalRing (R ⧸ I)]
    {x : R} (h : Parameter I x) :
    ringKrullDim (R ⧸ (I ⊔ Ideal.span {x})) + 1 = ringKrullDim (R ⧸ I) := by
  let r := Ideal.Quotient.mk I
  have hm : (maximalIdeal R).map r = maximalIdeal (R ⧸ I) :=
    map_maximalIdeal_of_surjective r Ideal.Quotient.mk_surjective
  have hx : r x ∈ maximalIdeal (R ⧸ I) := hm ▸ Ideal.mem_map_of_mem r h.1
  rw [← (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x})).ringKrullDim,
    Ideal.map_span,Set.image_singleton]
  apply IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hx
  rw [← hm,← Ideal.map_pow]
  intro ha
  apply h.2
  have z : x ∈ Ideal.comap r (Ideal.map r (maximalIdeal R ^ 2)) := ha
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,sup_comm] at z
  change x ∈ RingHom.ker (Ideal.Quotient.mk I) ⊔ maximalIdeal R ^ 2 at z
  rwa [Ideal.mk_ker] at z

theorem Free.sequence [IsLocalRing R] {a : ι → R} (h : Free a) (l : List ι)
    (hl : l.Nodup) (I : Ideal R) [IsRegularLocalRing (R ⧸ I)]
    (hi : ∀ i ∈ l, I ≤ Ideal.span (a '' {i}ᶜ)) :
    let J := I ⊔ Ideal.span (a '' {i | i ∈ l})
    IsRegularLocalRing (R ⧸ J) ∧
      ringKrullDim (R ⧸ J) + l.length = ringKrullDim (R ⧸ I) := by
  induction l generalizing I with
  | nil =>
    dsimp only
    rw [show {i : ι | i ∈ ([] : List ι)} = ∅ by ext; simp, Set.image_empty,Ideal.span_empty,sup_bot_eq]
    exact ⟨inferInstance,by simp⟩
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hl
    have p := h _ _ (hi i List.mem_cons_self)
    have := p.regular
    have step := ih hl (I ⊔ Ideal.span {a i}) (fun j hj =>
      sup_le (hi j (.tail _ hj)) ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.subset_span ⟨i,fun e => hne ((show i = j from e).symm ▸ hj),rfl⟩)))
    dsimp only
    rw [show {j | j ∈ i::l} = insert i {j | j ∈ l} by ext; simp,
      Set.image_insert_eq,Ideal.span_insert,← sup_assoc]
    refine ⟨step.1,?_⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,← add_assoc,step.2,parameter_dimension p]

theorem Free.dimension [Fintype ι] [IsRegularLocalRing R] {a : ι → R} (h : Free a)
    (f : R →+* S) (hf : Function.Surjective f) (eq : RingHom.ker f = Ideal.span (Set.range a)) :
    IsRegularLocalRing S ∧ ringKrullDim S + Fintype.card ι = ringKrullDim R := by
  classical
  have := IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot R).symm
  have ht := h.sequence Finset.univ.toList Finset.univ.nodup_toList ⊥ (fun _ _ => bot_le)
  dsimp only at ht
  rw [show {i : ι | i ∈ Finset.univ.toList} = Set.univ by ext; simp,Set.image_univ,bot_sup_eq,
    Finset.length_toList,Finset.card_univ,← eq,(RingEquiv.quotientBot R).ringKrullDim] at ht
  let e := RingHom.quotientKerEquivOfSurjective hf
  have := ht.1
  exact ⟨IsRegularLocalRing.of_ringEquiv e,by rw [← e.ringKrullDim]; exact ht.2⟩

#print axioms Free.dimension
end H4.Stacks433.Eq10.Transverse
end
