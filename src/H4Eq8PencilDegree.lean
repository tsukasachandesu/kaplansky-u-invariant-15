import H4Eq8BlowupBalance
import H4Eq8Doubling
import H4Eq8ResidueModel
import H4BShort

/-! # Arbitrary-centre blowup invariance and the degree formula

The pencil comparison and the pointed field tower meet only after the
residual classes have vanished. No kernel formula is used to obtain a degree.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.Truncated H4.Stacks433 H4.Generic.Cycles H4.Work.T06
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k K : Type} [Field k] [Field K] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] (d : ℤ)

theorem blowup_value (U V : Source p) (g : U.Y ⟶ V.Y) (hg : g ≫ₘ V.f = U.f)
    {J : V.Y.IdealSheafData} (hy : IsBlowupAlongIdealSheaf g J) (off : genericPoint V.Y ∉ J.support) :
    bareValue d U = bareValue d V := by
  obtain ⟨W,f,_,hn,_,L,e,H⟩ := blowup_balance d hg hy off
  rw [e,eq_comm,add_eq_left]
  apply Finset.sum_eq_zero
  intro i _
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hz
  obtain ⟨K,fl,al,ρ,x,s,_⟩ := H i b hm
  exact s.vanish d

theorem two_models_value (V T : Source p) (x : Spec (.of K) ⟶ V.Y) [SurjectiveOnStalks x]
    (v : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks v] (hv : v ≫ₘ T.f = x ≫ₘ V.f)
    (η : Spec (.of K)) (hx : x η = genericPoint V.Y) (ht : v η = genericPoint T.Y) :
    bareValue d V = bareValue d T := by
  obtain ⟨A,g,h,z,J,eg,eh,_,_,_,_,_,_,_,off,bl,_,ch⟩ := two_models V T x v hv η hx ht
  exact (value_chain d (ch [])).symm.trans (blowup_value d A T h eh bl off)

theorem degree_value (V : Source p) (r : Resolution p) :
    bareValue d V = V.degree • bareValue d (r.model V.image) := by
  obtain ⟨T,A,h,J,eh,_,_,_,off,bl,_,_,va,vt,_⟩ := degree_blowup V r d
  exact va.symm.trans ((blowup_value d A T h eh bl off).trans vt)

theorem pencil_degree (r : Resolution p) : (corrected (B.canonical p)).DegreeFormula r d := by
  exact degree_of_values d r (fun V _ => degree_value d V r)

theorem pencil_short (r : Resolution p) : B.ShortTest (B.canonical p) r d := by
  exact (B.degree_iff_short (Cotangent.models p) r d).mp (pencil_degree d r)

#check @blowup_value
#check @two_models_value
#check @pencil_degree
#check @pencil_short
#print axioms blowup_value
#print axioms two_models_value
#print axioms degree_value
#print axioms pencil_degree
#print axioms pencil_short
end H4.LM.Corrected.Pencil.Deformation
end
