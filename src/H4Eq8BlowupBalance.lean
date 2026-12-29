import H4Eq8PencilStages
import H4Eq8ZeroTransform
import H4Eq8FibrePrime
import H4DeformTransform

/-! # The whole correction difference of a blowup with arbitrary centre

The smooth specified blowup is the strict zero fibre. Every summand, including
repetitions and old boundary terms, admits the three geometric squarings. No
comparison of the upper and lower values is assumed or claimed here.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.Truncated H4.Stacks433 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P X : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {V U : Source p} {J : V.Y.IdealSheafData} {g : U.Y ⟶ V.Y} {π : X ⟶ total V}

theorem resolved_zero [LocallyOfFiniteType p] [IsIntegral X] [IsProper π]
    (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hg : g ≫ₘ V.f = U.f)
    (hy : IsBlowupAlongIdealSheaf g J) {Z : Scheme.{0}} (u : Z ⟶ X)
    [IsIso (u ∣_ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus)] :
    ∃ j : U.Y ⟶ Z, IsClosedImmersion j ∧ j ≫ₘ u ≫ₘ π = g ≫ₘ zeroSection V ∧
      (zeroSection V).ker.comap (u ≫ₘ π) = j.ker * (centreIdeal V J).comap (u ≫ₘ π) := by
  have : Smooth (g ≫ₘ V.f ≫ₘ p) := by rw [← Category.assoc,hg]; exact U.smooth
  obtain ⟨i,ci,ei,sm,ideal⟩ := zero_transform hb hy
  obtain ⟨j,cj,ej,kj⟩ := lift_in_open u _ i sm
  refine ⟨j,cj,by rw [← Category.assoc,ej,ei],?_⟩
  rw [Scheme.IdealSheafData.comap_comp,ideal,Scheme.IdealSheafData.comap_mul,kj,
    Scheme.IdealSheafData.comap_comp]

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] (d : ℤ)

theorem resolved_balance [IsIntegral X] [IsProper π]
    (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hg : g ≫ₘ V.f = U.f)
    (hy : IsBlowupAlongIdealSheaf g J) (W : Source p) (u : W.Y ⟶ X)
    [IsIso (u ∣_ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus)]
    (wo : (u ≫ₘ π) ≫ₘ (ambient V).f = W.f) (gen : (u ≫ₘ π) (genericPoint W.Y) = genericPoint (total V))
    (j : V.Y ⟶ W.Y) [IsClosedImmersion j] (ej : j ≫ₘ u ≫ₘ π = infinitySection V)
    (kj : j.ker = (infinitySection V).ker.comap (u ≫ₘ π))
    (hn : NonzeroOnComponents ((centreIdeal V J).comap (u ≫ₘ π)))
    (c : Line W.Y) {r : ∀ z : W.Y, LocalRing z} (hc : c.IsSection r)
    (he : ∀ z, stalkIdeal ((centreIdeal V J).comap (u ≫ₘ π)) z = Ideal.span {r z}) :
    bareValue d V = bareValue d U + lineValue d W c := by
  obtain ⟨i,ci,ei,ki⟩ := resolved_zero hb hg hy u
  have bj : j ≫ₘ W.f = V.f := by
    rw [← wo,← Category.assoc,ej]
    exact (infinityPrime V).c.overBase
  have bi : i ≫ₘ W.f = U.f := by
    rw [← wo,← Category.assoc,ei,Category.assoc]
    exact (congrArg (g ≫ₘ ·) (zeroPrime V).c.overBase).trans hg
  have cj : IsLocallyGeneratedByNonZeroDivisor j.ker := by
    rw [kj]; exact pull_fibre_cartier W (infinityPrime V) (infinity_smooth V) (u ≫ₘ π) gen
  have cd : IsLocallyGeneratedByNonZeroDivisor i.ker := by
    have hr : IsLocallyGeneratedByNonZeroDivisor ((centreIdeal V J).comap (u ≫ₘ π)) := by
      rw [Scheme.IdealSheafData.comap_comp] at hn ⊢
      exact cartier_pull u hb.1 hn
    apply cartier_factor _ hr
    rw [← ki]; exact pull_fibre_cartier W (zeroPrime V) (zero_smooth V) (u ≫ₘ π) gen
  obtain ⟨a,ka,va⟩ := fibre_prime d V W j bj cj
  obtain ⟨b,kb,vb⟩ := fibre_prime d U W i bi cd
  rw [← va,← vb]
  exact fibre_balance d V W (u ≫ₘ π) a b (kj.symm.trans ka.symm) (by rw [kb]; exact ki) hn c hc he

/-- The right side uses the actual principalization lists on one resolution. -/
theorem blowup_balance (hg : g ≫ₘ V.f = U.f) (hy : IsBlowupAlongIdealSheaf g J)
    (off : genericPoint V.Y ∉ J.support) :
    ∃ (W : Source p) (f : W.Y ⟶ total V), f ≫ₘ (ambient V).f = W.f ∧
      let I := (centreIdeal V J).comap f
      ∃ hn : NonzeroOnComponents I,
      let s := kollarPrincipalization k W.Y (W.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
      s.finalIdeal = ⊤ ∧ ∃ L : PrimeLists W s hn,
        bareValue d V = bareValue d U + ∑ i : Fin s.length, ((L.primes i).map fun e => bareValue d e.c.D).sum ∧
        ∀ i, ∀ e ∈ L.primes i, Diagonal.ThreeSquares d V e.c.D (e.c.i ≫ₘ s.structMap (i.val+1) ≫ₘ f ≫ₘ down V) := by
  obtain ⟨X,π,W,u,hb,hx,pu,pp,iso,wo,gen,⟨j,cj,ej,kj⟩,hn,fin,L,c,r,hc,he,hv,H⟩ :=
    Diagonal.pencil_terms d V J off
  refine ⟨W,u ≫ₘ π,wo,hn,fin,L,?_,H⟩
  rw [← hv]
  exact resolved_balance d hb hg hy W u wo gen j ej kj hn c hc he

#check blowup_balance
#print axioms resolved_zero
#print axioms resolved_balance
#print axioms blowup_balance
end H4.LM.Corrected.Pencil.Deformation
end
