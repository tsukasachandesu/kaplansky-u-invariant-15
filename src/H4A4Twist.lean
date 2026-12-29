import H4A4Clearing
import H4A3LocalFrames

/-! # 局所斉次座標を一つの射影空間の座標に延長する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

open H4.LM.LogModel H4.LM.Bertini
namespace Clearing
variable [IsIntegral X] {ι : Type} {l : Line X}

theorem at_generic {s : Values X} {z : X}
    (h : H4.LM.GermAt z (fun w => s w * ((l.frame z w)⁻¹).val)) :
    atGeneric z (s z * ((l.frame z z)⁻¹).val) = s (genericPoint X) * ((frame l z)⁻¹).val := by
  obtain ⟨U,hz,f,hf⟩ := h
  exact (congrArg (atGeneric z) (hf z hz).symm).trans
    ((germ_of_section (genericPoint_specializes z) hz f).trans (hf _ _))

private theorem section_of_defined {F : X → Rat X} (h : Coords l F) (v : K X)
    (a : ∀ z, Defined z (v * ((F z)⁻¹).val)) :
    ∃ s : Values X, l.IsSection s ∧ ∀ z, atGeneric z (s z * ((l.frame z z)⁻¹).val) =
      v * ((F z)⁻¹).val := by
  choose t ht using a
  let s : Values X := fun z => t z * (l.frame z z).val
  refine ⟨s,fun y => ?_,fun z => ?_⟩
  · refine germAt_of_constant _ y (l.chart y) (l.mem y) (v * ((F y)⁻¹).val) ?_
    intro z hz
    change atGeneric z (t z * (l.frame z z).val * ((l.frame y z)⁻¹).val) = _
    rw [mul_assoc,map_mul,ht]
    change v * ((F z)⁻¹).val * (atGenericUnit z (l.frame z z / l.frame y z)).val = _
    rw [h y z hz,mul_assoc,← Units.val_mul,div_eq_mul_inv,inv_mul_cancel_left]
  · unfold s
    rw [mul_assoc,Units.mul_inv,mul_one,ht]

theorem extend [CompactSpace X] [Fintype ι] (l : Line X) (V : ι → X.Opens) (H : ι → Rat X)
    (ratio : ∀ i j z, z ∈ V j → ∃ f : LocalRing z, atGeneric z f = (H i / H j).val ∧
      (IsUnit f ↔ z ∈ V i)) (cov : ∀ z : X, ∃ j, z ∈ V j)
    (s : ι → Family X n)
    (reg : ∀ i a z, z ∈ V i → H4.LM.GermAt z (fun w => s i a w * ((l.frame z w)⁻¹).val)) :
    ∃ (M : Line X) (t : ι → Family X n), (∀ i a, M.IsSection (t i a)) ∧
      ∀ i z, z ∈ V i → ∃ c : (LocalRing z)ˣ, ∀ a, t i a z = c.val * s i a z := by
  classical
  choose J hJ using cov
  let u := fun i a => s i a (genericPoint X)
  have hv (i : ι) (a : Fin (n+1)) (z : X) (hz : z ∈ V i) :
      Defined z (u i a * ((frame l z)⁻¹).val) := ⟨_,at_generic (reg i a z hz)⟩
  choose N hN using fun i a => common_power l V H ratio J hJ i (hv i a)
  let m := Finset.univ.sup fun i => Finset.univ.sup (N i)
  let G (z : X) := H (J z) ^ m
  have un (i : ι) (z : X) (hz : z ∈ V i) : UnitAt z (H i ^ m / G z) := by
    obtain ⟨f,hf,hu⟩ := ratio i (J z) z (hJ z)
    have e : UnitAt z (H i / H (J z)) := ⟨(hu.mpr hz).unit,Units.ext hf⟩
    simpa only [G,div_pow] using e.pow m
  obtain ⟨B,hB⟩ := from_ratios (fun x => V (J x)) hJ G (fun x => un (J x))
  let M := l.tensor B
  let v := fun i a => u i a * (H i ^ m).val
  have h (i : ι) (a : Fin (n+1)) (z : X) :
      Defined z (v i a * ((frame l z * G z)⁻¹).val) := by
    have le : N i a ≤ m := (Finset.le_sup (f:=N i) (Finset.mem_univ a)).trans
      (Finset.le_sup (f:=fun j => Finset.univ.sup (N j)) (Finset.mem_univ i))
    have e := hN i a m le z
    rw [div_pow] at e
    unfold v
    simp only [G,div_eq_mul_inv,mul_inv_rev,Units.val_mul] at e ⊢
    convert e using 1
    ring
  choose t ht he using fun i a => section_of_defined ((coords l).tensor hB) (v i a) (h i a)
  refine ⟨M,t,ht,fun i z hz => ?_⟩
  obtain ⟨c,hc⟩ := un i z hz
  refine ⟨(B.frame z z) * c,fun a => ?_⟩
  apply ((M.frame z z)⁻¹).isUnit.mul_left_inj.mp
  apply (show Function.Injective (atGeneric z) from IsFractionRing.injective (LocalRing z) X.functionField)
  have eq : (B.frame z z * c).val * s i a z * ((M.frame z z)⁻¹).val =
      (s i a z * ((l.frame z z)⁻¹).val) * c.val := by
    simp only [M,Line.tensor,Pi.mul_apply,mul_inv_rev,Units.val_mul]
    calc
      _ = s i a z * ((l.frame z z)⁻¹).val * c.val *
          ((B.frame z z).val * ((B.frame z z)⁻¹).val) := by ring
      _ = _ := by rw [Units.mul_inv,mul_one]
  rw [he,eq,map_mul,at_generic (reg i a z hz),show atGeneric z c.val = _ from congrArg Units.val hc]
  simp only [v,u,div_eq_mul_inv,mul_inv_rev,Units.val_mul]
  ring

end Clearing
#print axioms Clearing.extend

end H4.Stacks433.Cotangent
end
