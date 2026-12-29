import H4DeformBack

/-! # An integral section divisor has the corrected class of a single smooth model -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.LM.Truncated Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {I : V.Y.IdealSheafData} [IsIntegral I.subscheme]
    (s : MarkedSeq (V.f ≫ₘ p) I []) (hn : NonzeroOnComponents I) (L : PrimeLists V s hn)

theorem old_chain (i : Fin s.length) (e : StepPrime V s hn i) (he : e ∈ oldPrimes V s hn L i) :
    ∃ R : Source p, R.dim = e.c.D.dim ∧ B.ParityPencil.Projective ⟨R,[]⟩ ∧ PC e.c.D R := by
  classical
  let j := e.c.i ≫ₘ s.blowupMap i.val
  have h : IsClosedImmersion j := (residual_origin V s hn L i e (List.mem_filter.mp he).1).1
  have hj : j ≫ₘ s.structMap i.val ≫ₘ V.f = e.c.D.f := by
    have eq := e.c.overBase
    change e.c.i ≫ₘ s.structMap (i.val+1) ≫ₘ V.f = _ at eq
    rw [BlowupSeq.structMap_succ,Category.assoc,← Category.assoc e.c.i] at eq
    exact eq
  have hd := e.c.codim
  rw [level_dim] at hd
  exact vertical_chain V s hn L i.val i.isLt.le e.c.D j hj hd
    (of_decide_eq_true (List.mem_filter.mp he).2) (old_vertical V hn s L i e he _)

variable [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

theorem old_multiple (i : Fin s.length) (e : StepPrime V s hn i) (he : e ∈ oldPrimes V s hn L i) :
    let C := corrected (B.canonical p)
    C.gen e.c.D ∈ C.multiples (Corrected.codim V + 1) := by
  intro C
  obtain ⟨R,dr,hR,ch⟩ := old_chain V s hn L i e he
  have de := e.c.codim
  rw [level_dim] at de
  have h : Corrected.codim e.c.D = Corrected.codim V + 1 := by unfold Corrected.codim; omega
  have h' : Corrected.codim R = Corrected.codim V + 1 := by unfold Corrected.codim; omega
  obtain ⟨γ,hγ⟩ := chain_difference (Cotangent.models p) h h' ch
  have hdiff : C.gen e.c.D - C.gen R ∈ C.multiples (Corrected.codim V + 1) :=
    ⟨γ.val,γ.property,hγ.symm⟩
  have eq := (C.multiples _).add_mem hdiff (hR.generator h')
  rw [sub_add_cancel] at eq
  exact eq

theorem old_sum (i : Fin s.length) :
    let C := corrected (B.canonical p)
    ((oldPrimes V s hn L i).map fun e => C.gen e.c.D).sum ∈ C.multiples (Corrected.codim V + 1) := by
  intro C
  apply AddSubgroup.list_sum_mem
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact old_multiple V s hn L i e he

include hn in
/-- The model is constructed by principalizing the section ideal. No comparison
    with an independently prescribed resolution is assumed or asserted. -/
theorem integral_divisor (a : Line V.Y) {u : ∀ z : V.Y, LocalRing z}
    (hu : a.IsSection u) (he : ∀ z, stalkIdeal I z = Ideal.span {u z}) :
    let C := corrected (B.canonical p)
    let d := Corrected.codim V + 1
    ∃ (A : Source p) (r : A.Y ⟶ I.subscheme) (γ : C.M (d+3)),
      Corrected.codim A = d ∧ r ≫ₘ I.subschemeι ≫ₘ V.f = A.f ∧ IsProper r ∧
      r (genericPoint A.Y) = genericPoint I.subscheme ∧
      Function.Bijective (r.residueFieldMap (genericPoint A.Y)).hom ∧
      integral A6.charts d ⟨V,[a]⟩ - C.gen A = C.v γ.val := by
  intro C d
  let t := kollarPrincipalization k V.Y (V.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
  obtain ⟨K,i,e,r,γ,_,hr,hη,hb,hγ⟩ := fresh_difference V hn a hu he
  have hd : Corrected.codim e.c.D = d := by
    have hdim := e.c.codim
    rw [level_dim] at hdim
    unfold d Corrected.codim
    omega
  have ho : r ≫ₘ I.subschemeι ≫ₘ V.f = e.c.D.f := by
    rw [← Category.assoc,hr,Category.assoc,Category.assoc]
    have eq := e.c.overBase
    change e.c.i ≫ₘ t.structMap (i.val+1) ≫ₘ V.f = _ at eq
    rw [BlowupSeq.structMap_succ,Category.assoc] at eq
    exact eq
  have hp : IsProper r := by
    have : IsProper (r ≫ₘ I.subschemeι ≫ₘ V.f) := by rw [ho]; infer_instance
    exact IsProper.of_comp r (I.subschemeι ≫ₘ V.f)
  have h₁ : integral A6.charts d ⟨V,[a]⟩ - (C.gen e.c.D +
      ∑ j : Fin t.length, ((oldPrimes V t hn K j).map fun b => C.gen b.c.D).sum) ∈ C.multiples d :=
    ⟨γ.val,γ.property,hγ.symm⟩
  have h₂ := (C.multiples d).sum_mem (t := Finset.univ) fun j _ => old_sum V t hn K j
  have h := (C.multiples d).add_mem h₁ h₂
  rw [← sub_sub,sub_add_cancel] at h
  obtain ⟨δ,hδ,eq⟩ := h
  exact ⟨e.c.D,r,⟨δ,hδ⟩,hd,ho,hp,hη,hb,eq.symm⟩

#check @integral_divisor
#print axioms old_chain
#print axioms old_multiple
#print axioms old_sum
#print axioms integral_divisor
end H4.LM.Corrected.Pencil.Deformation
