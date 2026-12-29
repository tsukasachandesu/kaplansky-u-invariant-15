import H4DeformMeet

/-! # Trace a vertical divisor back to a positive-dimensional exceptional bundle -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open H4.LM.Truncated Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {M W A : Source p} {g : M.Y ⟶ W.Y} {Z : W.Y.IdealSheafData}

abbrev PC (A R : Source p) := Chain {w | B.ParityPencil.Projective w}
  (⟨A,[]⟩ : Decorated p) ⟨R,[]⟩

theorem previous_strict (hg : g ≫ₘ W.f = M.f) (hb : IsBlowupAlongIdealSheaf g Z)
    (j : A.Y ⟶ M.Y) [IsClosedImmersion j] (hj : j ≫ₘ M.f = A.f)
    (b : Prime W) (hd : A.dim = b.c.D.dim)
    (hm : g (j (genericPoint A.Y)) ∈ Set.range b.c.i)
    (ho : g (j (genericPoint A.Y)) ∉ Z.support)
    (hs : Smooth ((Z.comap b.c.i).subschemeι ≫ₘ b.c.i ≫ₘ W.f ≫ₘ p)) :
    g (j (genericPoint A.Y)) = b.c.i (genericPoint b.c.D.Y) ∧ PC A b.c.D := by
  obtain ⟨z,hz⟩ := hm
  have := b.c.closed
  let U : W.Y.Opens := Z.support.compl
  have h := hb.restrict U
  have htop : Z.comap U.ι = ⊤ := comap_eq_top_of_notMem_support _ _ (fun t => t.2)
  rw [htop] at h
  have := h.isIso_of_top
  let y : g ⁻¹ᵁ U := ⟨j (genericPoint A.Y),ho⟩
  let l := (g ⁻¹ᵁ U).ι
  have hl : IsOpenImmersion (l ≫ₘ g) := by
    unfold l
    rw [← morphismRestrict_ι]
    infer_instance
  have e : z = genericPoint b.c.D.Y := by
    apply equal_height_generic
    rw [height_closed b.c.i, hz]
    have he : Order.height (genericPoint A.Y) = Order.height (genericPoint b.c.D.Y) := by
      rw [← ENat.natCast_toNat A.finiteDim,← ENat.natCast_toNat b.c.D.finiteDim]
      exact congrArg (Nat.cast : ℕ → ℕ∞) hd
    exact (Low.height_open (W.f ≫ₘ p) (l ≫ₘ g) y).trans
      ((Low.height_open (M.f ≫ₘ p) l y).symm.trans ((height_closed j _).symm.trans he))
  subst z
  obtain ⟨f,hf,hb'⟩ := strict_step (M := M) (A := A) hb b j _ rfl hz.symm ho
  have hover : f ≫ₘ b.c.D.f = A.f := by
    rw [← b.c.overBase, ← Category.assoc,hf,Category.assoc,hg,hj]
  rw [← Category.assoc b.c.i,b.c.overBase] at hs
  exact ⟨hz.symm,snc_chain (U := A) (V := b.c.D) f hover hb'
    (snc_of_smooth (b.c.D.f ≫ₘ p) _) []⟩

omit [CharZero k] in
theorem same_prime (j : A.Y ⟶ M.Y) [IsClosedImmersion j] (hj : j ≫ₘ M.f = A.f)
    (e : Prime M) (hd : A.dim = e.c.D.dim) (hm : j (genericPoint A.Y) ∈ Set.range e.c.i) :
    j (genericPoint A.Y) = e.c.i (genericPoint e.c.D.Y) ∧ PC A e.c.D := by
  obtain ⟨x,hx⟩ := hm
  have := e.c.closed
  have eq : x = genericPoint e.c.D.Y := by
    apply equal_height_generic
    rw [height_closed e.c.i, hx,← height_closed j,
      ← ENat.natCast_toNat A.finiteDim,← ENat.natCast_toNat e.c.D.finiteDim]
    exact congrArg (Nat.cast : ℕ → ℕ∞) hd
  subst x
  have hr : Set.range j = Set.range e.c.i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      exact ((genericPoint_specializes y).map j.continuous).mem_closed
        e.c.i.isClosedEmbedding.isClosed_range ⟨_,hx⟩
    · rintro _ ⟨y,rfl⟩
      exact ((genericPoint_specializes y).map e.c.i.continuous).mem_closed
        j.isClosedEmbedding.isClosed_range ⟨_,hx.symm⟩
  have he : e.c.i.ker = j.ker := le_antisymm (ker_le_range _ _ hr.le) (ker_le_range _ _ hr.ge)
  let f := IsClosedImmersion.lift _ _ he.le
  have : IsIso f := IsClosedImmersion.isIso_lift _ _ he
  have hf : f ≫ₘ e.c.D.f = A.f := by
    rw [← e.c.overBase, ← Category.assoc,IsClosedImmersion.lift_fac,hj]
  exact ⟨hx.symm,.rel _ _ (.iso ⟨asIso f,hf,.nil⟩)⟩

variable (V : Source p) {I : V.Y.IdealSheafData} [IsIntegral I.subscheme]
    (s : MarkedSeq (V.f ≫ₘ p) I []) (hn : NonzeroOnComponents I) (L : PrimeLists V s hn)

/- Off the last exceptional divisor, descend by the blowup on a boundary piece.
    On it, either stop at a projective bundle or descend isomorphically to a
    centre component. Verticality rules out a fresh term in the latter case. -/
include L in
theorem vertical_chain (n : ℕ) (h : n ≤ s.length) (A : Source p) (j : A.Y ⟶ s.obj n)
    [IsClosedImmersion j] (hj : j ≫ₘ s.structMap n ≫ₘ V.f = A.f) (hd : A.dim + 1 = V.dim)
    (hf : ¬ Fresh s n (j (genericPoint A.Y)))
    (hv : s.structMap n (j (genericPoint A.Y)) ≠ I.subschemeι (genericPoint I.subscheme)) :
    ∃ R : Source p, R.dim = A.dim ∧ B.ParityPencil.Projective ⟨R,[]⟩ ∧ PC A R := by
  classical
  have := isNoetherian_of_locallyOfFiniteType (V.f ≫ₘ p)
  induction n generalizing A with
  | zero => exact (hf (by simp [Fresh,s.boundary_zero])).elim
  | succ n ih =>
    let i : Fin s.length := ⟨n,h⟩
    let W := level V s hn n i.isLt.le
    let M := level V s hn (n+1) h
    let g := s.blowupMap n
    let y := j (genericPoint A.Y)
    have hg : g ≫ₘ W.f = M.f := by
      change s.blowupMap n ≫ₘ s.structMap n ≫ₘ V.f = s.structMap (n+1) ≫ₘ V.f
      rw [BlowupSeq.structMap_succ,Category.assoc]
    rw [BlowupSeq.structMap_succ, Scheme.Hom.comp_apply] at hv
    by_cases hc : g y ∈ (s.center n).support
    · have hy : y ∈ (s.exceptional n).support := Scheme.IdealSheafData.mem_support_comap.mpr hc
      obtain ⟨e,he⟩ := List.length_eq_one_iff.mp (one_through V s hn L i y hy)
      have hem : e ∈ (L.primes i).filter (fun a => decide (y ∈ Set.range a.c.i)) := by rw [he]; exact List.mem_singleton_self _
      obtain ⟨hm,hm'⟩ := List.mem_filter.mp hem
      have de := e.c.codim
      rw [level_dim] at de
      have eq : A.dim = e.c.D.dim := by omega
      obtain ⟨hη,ch⟩ := same_prime (A := A) (M := M) j hj e eq (of_decide_eq_true hm')
      by_cases hs : Survives V s hn i e
      · have hr : e ∈ residual V s hn L i := List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩
        let a := e.c.i ≫ₘ s.blowupMap i.val
        have ha : IsClosedImmersion a := (residual_origin V s hn L i e hr).1
        have ho : a ≫ₘ s.structMap n ≫ₘ V.f = e.c.D.f := by
          change (e.c.i ≫ₘ g) ≫ₘ W.f = _
          rw [Category.assoc,hg,e.c.overBase]
        change s.structMap n (g y) ≠ _ at hv
        change y = _ at hη
        rw [hη] at hv
        have hn' : ¬ Fresh s n (a (genericPoint e.c.D.Y)) := by
          intro fresh
          obtain ⟨r,hr,hx,_⟩ := (residual_birational V s hn L i e hr).resolve_left
            (fun ⟨D,hD,H⟩ => fresh D hD H)
          apply hv
          change (a ≫ₘ s.structMap i.val) (genericPoint e.c.D.Y) = _
          rw [← hr,Scheme.Hom.comp_apply,hx]
        obtain ⟨R,dr,hR,c⟩ := ih i.isLt.le _ a ho de hn' hv
        exact ⟨R,dr.trans eq.symm,hR,.trans _ _ _ ch c⟩
      · exact ⟨_,eq.symm,removed_projective V s hn L i e hm hs,ch⟩
    · have hf' : ¬ Fresh s n (g y) := fun H => hf ((fresh_succ s n h _).mpr ⟨H,hc⟩)
      unfold Fresh at hf'
      push Not at hf'
      obtain ⟨D,hD,hm⟩ := hf'
      have hsn : HasSNCWith (W.f ≫ₘ p) (s.center n) (s.boundary n) := by
        change HasSNCWith ((s.structMap n ≫ₘ V.f) ≫ₘ p) _ _
        rw [Category.assoc]; exact s.center_snc n h
      have hsm : IsSmoothDivisor (W.f ≫ₘ p) D := by
        change IsSmoothDivisor ((s.structMap n ≫ₘ V.f) ≫ₘ p) _
        rw [Category.assoc]
        exact (s.isSNCPosition_boundary_of_isNoetherian (isSNCPosition_nil _) n i.isLt.le).1 D hD
      obtain ⟨b,hb,hs⟩ := boundary_piece (W := W) hsn hD hsm _ hm
      have db : b.c.D.dim + 1 = V.dim := b.c.codim.trans (level_dim V s hn n i.isLt.le)
      have eq : A.dim = b.c.D.dim := by omega
      obtain ⟨hη,ch⟩ := previous_strict (A := A) (W := W) (M := M) hg
        (s.isBlowup_blowupMap n h) j hj b eq hb hc hs
      change g y = _ at hη
      have hn' : ¬ Fresh s n (b.c.i (genericPoint b.c.D.Y)) := fun H =>
        H D hD (by rw [← hη]; exact hm)
      change s.structMap n (g y) ≠ _ at hv
      rw [hη] at hv
      have := b.c.closed
      obtain ⟨R,dr,hR,c⟩ := ih i.isLt.le _ b.c.i b.c.overBase db hn' hv
      exact ⟨R,dr.trans eq.symm,hR,.trans _ _ _ ch c⟩

#print axioms previous_strict
#print axioms same_prime
#print axioms vertical_chain
end H4.LM.Corrected.Pencil.Deformation
