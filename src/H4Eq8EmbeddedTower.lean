import H4Eq8Equivariant
import H4Eq8Self
import H4DeformWeights
import H4DeformPrincipal

/-! # Coordinate weights on a specified tower lift, including every marked level -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open H4.LM H4.Stacks433
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X P : Scheme.{0}} {σ : X ⟶ X} {q : X ⟶ Spec (.of k)}
    {s : BlowupSeq X} {u : k}

theorem Embedded.levels (h : Embedded u q σ) (hu : u ≠ 0)
    (inj : Function.Injective fun a : ℤ => u ^ a) (hs : σ ≫ₘ q = q) (l : TowerLift σ s)
    (int : ∀ i, i ≤ s.length → IsIntegral (s.obj i))
    (off : ∀ i (hi : i < s.length),
      letI := int i hi.le
      genericPoint (s.obj i) ∉ (s.center i).support) (i : ℕ) (hi : i ≤ s.length) :
    Embedded u (s.structMap i ≫ₘ q) (l.map i hi) := by
  induction i with
  | zero =>
    obtain ⟨m,j,w,ij,hj,ha⟩ := h
    have : IsIso (s.structMap 0) := by rw [s.structMap_zero]; infer_instance
    exact ⟨m,s.structMap 0 ≫ₘ j,w,inferInstance,by rw [Category.assoc,hj],
      ha.precomp (l.square 0 hi).w⟩
  | succ i ih =>
    have hle := Nat.le_of_succ_le hi
    have := int i hle
    have := int (i+1) hi
    rw [s.structMap_succ, Category.assoc]
    exact (ih hle).blowup hu inj (by rw [← Category.assoc, (l.square i hle).w, Category.assoc, hs])
      (l.step i hi).w (s.isBlowup_blowupMap i hi) (l.center i hi) (off i hi)

variable {p : P ⟶ Spec (.of k)} (V : Source p) {I : V.Y.IdealSheafData}
    (t : MarkedSeq (V.f ≫ₘ p) I []) (hn : NonzeroOnComponents I)

/-- No compatible choice of embeddings, or of different resolutions, is assumed. -/
theorem principal_embeddings [CharZero k] {b : V.Y ⟶ V.Y}
    (h : Embedded 2 (V.f ≫ₘ p) b) (hs : b ≫ₘ V.f = V.f) (l : TowerLift b t.toBlowupSeq)
    (i : ℕ) (hi : i ≤ t.length) :
    Embedded 2 ((level V t hn i hi).f ≫ₘ p) (l.map i hi) := by
  change Embedded 2 ((t.structMap i ≫ₘ V.f) ≫ₘ p) _
  rw [Category.assoc]
  refine h.levels (by norm_num) Parity.powers_two (by rw [← Category.assoc, hs]) l
    (fun j hj => (level_geometry V t hn j hj).1) ?_ i hi
  intro j hj
  have := (level_geometry V t hn j hj.le).1
  intro bad
  apply level_nonzero V t hn j hj.le Set.univ
    (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
  intro y _
  exact Scheme.IdealSheafData.support_antitone (t.ideal_vanishes j hj)
    ((genericPoint_specializes y).mem_closed (t.center j).support.isClosed bad)

#print axioms Embedded.levels
#print axioms principal_embeddings
end H4.LM.Corrected.Pencil.Diagonal
end
