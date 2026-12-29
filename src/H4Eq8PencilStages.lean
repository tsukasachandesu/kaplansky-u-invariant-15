import H4Eq8MixedPencil
import H4Eq8Square
import H4Eq8ResidualValue
import H4Eq8ResolvedFibre

/-! # Three geometric squarings for every term of the residual line

The same field, endomorphism and point of the base persist. This does not yet
identify the class of the upper quadratic divisor with twice the lower class.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.Truncated H4.Stacks433 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {V D : Source p} {g : D.Y ⟶ V.Y}

theorem MixedOver.stage (h : MixedOver V D g) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ρ : L →ₐ[k] L) (x : Spec (.of L) ⟶ V.Y)
      (s : Stage V D ρ x), s.f = g := by
  obtain ⟨hg,m,j,e,cl,L,fl,al,ρ,z,gen,scalar,fixed,v,u,w,row,ne,inj,sc,mix⟩ := h
  have eq : (z ≫ₘ g) ≫ₘ V.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [Category.assoc,← Category.assoc g,hg,scalar]
  exact ⟨L,fl,al,ρ,z ≫ₘ g,⟨g,hg,m,j,e,cl,z,rfl,gen,eq,fixed,v,u,w,row,ne,inj,sc,mix⟩,rfl⟩

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

def ThreeSquares (d : ℤ) (V D : Source p) (g : D.Y ⟶ V.Y) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ρ : L →ₐ[k] L) (x : Spec (.of L) ⟶ V.Y)
    (s : Stage V D ρ x) (Q : Square s d) (t : Stage V Q.B ρ x) (R : Square t d)
    (u : Stage V R.B ρ x) (S : Square u d), s.f = g ∧ Nonempty (Stage V S.B ρ x)

theorem MixedOver.three (h : MixedOver V D g) (d : ℤ) : ThreeSquares d V D g := by
  obtain ⟨L,fl,al,ρ,x,s,hs⟩ := h.stage
  obtain ⟨Q⟩ := s.square d
  obtain ⟨t⟩ := Q.again
  obtain ⟨R⟩ := t.square d
  obtain ⟨u⟩ := R.again
  obtain ⟨S⟩ := u.square d
  exact ⟨L,fl,al,ρ,x,s,Q,t,R,u,S,hs,S.again⟩

/-- No assumed parity, divisibility, or geometric model for the singular deformation. -/
theorem pencil_terms (d : ℤ) (V : Source p) (J : V.Y.IdealSheafData)
    (off : genericPoint V.Y ∉ J.support) :
    ∃ (X : Scheme.{0}) (π : X ⟶ total V) (W : Source p) (u : W.Y ⟶ X),
      IsBlowupAlongIdealSheaf π (centreIdeal V J) ∧ IsIntegral X ∧ IsProper u ∧
      ∃ _ : IsProper π, IsIso (u ∣_ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus) ∧
      let f := u ≫ₘ π
      let I := (centreIdeal V J).comap f
      f ≫ₘ (ambient V).f = W.f ∧ f (genericPoint W.Y) = genericPoint (total V) ∧
      (∃ j : V.Y ⟶ W.Y, IsClosedImmersion j ∧ j ≫ₘ f = infinitySection V ∧
        j.ker = (infinitySection V).ker.comap f) ∧
      ∃ hn : NonzeroOnComponents I,
      let s := kollarPrincipalization k W.Y (W.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
      s.finalIdeal = ⊤ ∧ ∃ (L : PrimeLists W s hn) (c : Line W.Y) (r : ∀ z : W.Y, LocalRing z),
        c.IsSection r ∧ (∀ z, stalkIdeal I z = Ideal.span {r z}) ∧
        lineValue d W c = (∑ i : Fin s.length, ((L.primes i).map fun e => bareValue d e.c.D).sum) ∧
        ∀ i, ∀ e ∈ L.primes i, ThreeSquares d V e.c.D (e.c.i ≫ₘ s.structMap (i.val+1) ≫ₘ f ≫ₘ Deformation.down V) := by
  obtain ⟨X,π,W,u,hb,ix,pu,pr,iso,wo,gen,hn,fin,L,H⟩ := mixed_pencil V J off
  obtain ⟨c,r,hc,he,hv⟩ := residual_sum d V W hb u hn _ fin L
  exact ⟨X,π,W,u,hb,ix,pu,pr,iso,wo,gen,resolved_infinity V J π hb u,hn,fin,L,c,r,hc,he,hv,
    fun i e h => (H i e h).three d⟩

#check pencil_terms
#print axioms MixedOver.stage
#print axioms MixedOver.three
#print axioms pencil_terms
end H4.LM.Corrected.Pencil.Diagonal
end
