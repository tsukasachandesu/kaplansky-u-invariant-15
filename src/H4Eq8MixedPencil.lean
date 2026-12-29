import H4Eq8PencilMotion
import H4Eq8PrimeRow

/-! # Every term of the actual residual divisor admits the parity construction -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.Stacks433
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    [LocallyOfFiniteType p] [QuasiCompact p]

/-- The field point and even and odd coordinates are constructed for **each** listed prime,
not just a component generic over a fresh centre. The map to `V` is the actual composite. -/
theorem mixed_pencil (V : Source p) (J : V.Y.IdealSheafData) (off : genericPoint V.Y ∉ J.support) :
    ∃ (X : Scheme.{0}) (π : X ⟶ total V) (W : Source p) (u : W.Y ⟶ X),
      IsBlowupAlongIdealSheaf π (centreIdeal V J) ∧ IsIntegral X ∧ IsProper u ∧
      ∃ _ : IsProper π, IsIso (u ∣_ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus) ∧
      let f := u ≫ₘ π
      let I := (centreIdeal V J).comap f
      f ≫ₘ (ambient V).f = W.f ∧ f (genericPoint W.Y) = genericPoint (total V) ∧
      ∃ hn : NonzeroOnComponents I,
      let s := kollarPrincipalization k W.Y (W.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
      s.finalIdeal = ⊤ ∧ ∃ L : PrimeLists W s hn, ∀ i, ∀ e ∈ L.primes i,
        Diagonal.MixedOver V e.c.D (e.c.i ≫ₘ s.structMap (i.val+1) ≫ₘ f ≫ₘ down V) := by
  obtain ⟨X,π,W,u,σ,hb,ix,pu,pr,iso,wo,top,_,hs,_,_,_,_,hn,final,l,L,emb,H⟩ := moving_pencil V J off
  let f := u ≫ₘ π
  let s := kollarPrincipalization k W.Y (W.f ≫ₘ p) ((centreIdeal V J).comap f) hn [] (isSNCPosition_nil _)
  refine ⟨X,π,W,u,hb,ix,pu,pr,iso,wo,top,hn,final,L,?_⟩
  intro i e he
  let A := level W s hn (i.val+1) i.isLt
  let g := s.structMap (i.val+1) ≫ₘ f ≫ₘ down V
  let x := e.c.i (genericPoint e.c.D.Y)
  let j := A.Y.fromSpecResidueField x
  let b := l.map (i.val+1) i.isLt
  have hg : g ≫ₘ V.f = A.f := by
    change (s.structMap (i.val+1) ≫ₘ f ≫ₘ down V) ≫ₘ V.f = s.structMap (i.val+1) ≫ₘ W.f
    rw [Category.assoc,Category.assoc]
    exact congrArg (fun z => s.structMap (i.val+1) ≫ₘ z) wo
  have act : b ≫ₘ A.f = A.f := by
    change b ≫ₘ s.structMap (i.val+1) ≫ₘ W.f = s.structMap (i.val+1) ≫ₘ W.f
    have sq : b ≫ₘ s.structMap (i.val+1) = s.structMap (i.val+1) ≫ₘ σ := (l.square _ i.isLt).w
    rw [← Category.assoc,sq,Category.assoc,hs]
  obtain ⟨n,ρ,v,_,_,_,gen,ev,eq,fix,_,y,_,_,_,move⟩ := H i e he
  exact Diagonal.prime_mixed (A := A) (V := V) e g hg act (emb _ i.isLt)
    (L := A.Y.residueField x) (f := j) n ρ v gen ev eq fix ⟨y,move⟩

#check mixed_pencil
#print axioms mixed_pencil
end H4.LM.Corrected.Pencil.Deformation
end
