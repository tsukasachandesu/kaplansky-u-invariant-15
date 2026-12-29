import H4DeformTwoModels
import H4BFour

/-! # Four-divisible classes of zero ordinary component, without a kernel formula -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {X Y : Scheme.{0}} {K : Type} [Field K]
open Truncated H4.Stacks433.A3 H4.Generic.Cycles.Product
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
  (M : H4.Work.T06.Models p) (d : ℤ)

theorem tail_degrees {x : Carrier P} (h : x ∈ (corrected (chernData M).terms).M d) :
    x.2.1 ∈ chow P (d+3) ∧ x.2.2 ∈ chow P (d+6) := by
  let u := (chernData M).terms
  let C := corrected u
  let N (e : ℤ) : AddSubgroup (Carrier P) :=
    (⊤ : AddSubgroup (CH P 8)).prod ((chow P (e+3)).prod (chow P (e+6)))
  have gen (e : ℤ) (V : Source p) (hv : Corrected.codim V = e) : C.gen V ∈ N e :=
    ⟨AddSubgroup.mem_top _,hv ▸ B.term_degrees M V⟩
  have fst (e : ℤ) {a : Carrier P} (ha : a ∈ C.M e) : a.2.1 ∈ chow P (e+3) := by
    let L : AddSubgroup (Carrier P) := (⊤ : AddSubgroup (CH P 8)).prod
      ((chow P (e+3)).prod ⊤)
    have he : (C.M e).toAddSubgroup ≤ L := by
      apply C.M_le
      · exact fun V hv => ⟨AddSubgroup.mem_top _,(gen e V hv).2.1,AddSubgroup.mem_top _⟩
      · rintro _ ⟨y,hy,rfl⟩
        exact ⟨AddSubgroup.mem_top _,(chow P _).zsmul_mem ((reduction u).red_mem _ hy) (-2),
          AddSubgroup.mem_top _⟩
    exact (he ha).2.1
  have hd : (C.M d).toAddSubgroup ≤ N d := by
    apply C.M_le d _ (gen d)
    rintro _ ⟨y,hy,rfl⟩
    have h2 := fst _ hy
    rw [show d+3+3 = d+6 by omega] at h2
    exact ⟨AddSubgroup.mem_top _,(chow P _).zsmul_mem ((reduction u).red_mem _ hy) (-2),
      (chow P _).zsmul_mem h2 (-2)⟩
  exact (hd h).2

variable (r : Resolution p)

include r in
/-- Vanishing of the ordinary component kills four times a graded class, even
modulo an arbitrary `v`-multiple. This does not use the kernel formula. -/
theorem four_cancel {z w : Carrier P} (hz : z.1 = 0)
    (hw : w ∈ (corrected (chernData M).terms).M d)
    (e : z - (4 : ℤ) • w ∈ (corrected (chernData M).terms).multiples d) :
    z ∈ (corrected (chernData M).terms).multiples d := by
  let u := (chernData M).terms
  let C := corrected u
  have he : (z - (4 : ℤ) • w).1 = 0 := by
    obtain ⟨a,_,ha⟩ := e
    rw [← ha]
    rfl
  change z.1 - (4 : ℤ) • w.1 = 0 at he
  have h0 := (sub_eq_zero.mp he).symm.trans hz
  obtain ⟨h1,h2⟩ := tail_degrees M d hw
  have hp : (4 : ℤ) • w ∈ C.multiples d := by
    rw [show (4 : ℤ) • w = (0,(4 : ℤ) • w.2) from Prod.ext h0 rfl]
    apply (B.multiples_pairs u r d _).mpr
    apply (B.pairs_iff_short M d _ ((chow P _).zsmul_mem h2 (4 : ℤ))).mpr
    exact B.four_mem_short u r d w.2 h1
  have h := (C.multiples d).add_mem e hp
  rwa [sub_add_cancel] at h

#print axioms tail_degrees
#print axioms four_cancel
end H4.LM.Corrected.Pencil.Deformation
end
