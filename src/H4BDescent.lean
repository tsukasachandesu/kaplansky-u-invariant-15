import H4BModTwo

/-! # B1　必要な成分だけを通常の Chow 群へ降ろす

係数を読み取った後の次数公式だけを使って主因子を消す。
とくに一次項の法 2 降下には二次項の比較を必要としない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)}

namespace Projected
variable {A T : Type*} [AddCommGroup A] [Module (ZMod 8) A] [AddCommGroup T]
    {C : Corrected p A} (r : Resolution p) {d : ℤ}
    (L : A ⧸ C.multiples d →+ T)

def cycle : Cycles.Cycle P →+ T :=
  L.comp ((QuotientAddGroup.mk' _).comp (C.liftCycle r d))

def Degree : Prop := ∀ W : Source p, codim W = d →
  L (QuotientAddGroup.mk (C.gen W)) =
    W.degree • L (QuotientAddGroup.mk (C.gen (r.model W.image)))

theorem single (x : P) (n : ℤ) :
    cycle r L (Finsupp.single x n) =
      n • L (QuotientAddGroup.mk (if pointCodim x = d then C.gen (r.model x) else 0)) := by
  change L (QuotientAddGroup.mk (C.liftCycle r d (Finsupp.single x n))) = _
  rw [liftCycle,Finsupp.liftAddHom_apply_single]
  change L (QuotientAddGroup.mk
    (n • (if pointCodim x = d then C.gen (r.model x) else 0))) = _
  rw [QuotientAddGroup.mk_zsmul,map_zsmul]

variable (law : C.DivisorLaw d) (h : Degree r L)
include h

theorem push (W : Source p) :
    cycle r L ((images p).push W) =
      L (QuotientAddGroup.mk (if codim W = d then C.gen W else 0)) := by
  change cycle r L (Finsupp.single W.image W.degree) = _
  rw [single]
  by_cases hz : W.degree = 0
  · rw [hz,zero_zsmul]
    split
    · next hw => rw [h W hw,hz,zero_zsmul]
    · rw [QuotientAddGroup.mk_zero,map_zero]
  rw [pointCodim_image W hz]
  split
  · next hw => exact (h W hw).symm
  · rw [QuotientAddGroup.mk_zero,map_zero,smul_zero]

theorem divisor {W : (system p).Obj} {a : (system p).B W} {z : Cycles.Cycle P}
    (hz : (images p).Divisor W a z) :
    cycle r L z = L (law.first W a) := by
  induction hz with
  | empty he => rw [map_zero,law.empty he,map_zero]
  | @component a D he =>
    rw [push r L h, law.component (W := W) (a := a) (D := D.1) (f := D.2) he]
  | add _ _ ha hb =>
    rw [map_add,ha,hb,← map_add]
    exact congrArg L (law.add ..).symm
  | change he _ ih => rw [ih,law.change he]

include law
theorem principal [CharZero k] [LocallyOfFiniteType p] (z : Cycles.Cycle P) (hz : Principal z) :
    cycle r L z = 0 := by
  have graph := graph_of_norm (IAS.principalization r).log
    (fun W => Work.T03.norm_formula p W.f)
  obtain ⟨W,a,u,v,hu,hv,rfl⟩ := graph z hz
  rw [map_sub,divisor r L law h hu,divisor r L law h hv,sub_self]

variable [CharZero k] [LocallyOfFiniteType p] {m : ℤ} (tor : ∀ b : T, m • b = 0)

def descend (law : C.DivisorLaw d) (h : Degree r L) (tor : ∀ b : T, m • b = 0) :
    CH P m →+ T :=
  QuotientAddGroup.lift (relations P m) (cycle r L) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change cycle r L z = 0
    rcases hz with hp | ⟨y,rfl⟩
    · exact principal r L law h z hp
    · rw [map_zsmul,tor])

theorem on_prime (x : P) :
    descend r L law h tor (prime m x) =
      L (QuotientAddGroup.mk (if pointCodim x = d then C.gen (r.model x) else 0)) := by
  change cycle r L (Finsupp.single x 1) = _
  rw [single,one_zsmul]

theorem on_source (W : Source p) (hw : codim W = d) :
    descend r L law h tor (W.degree • prime m W.image) =
      L (QuotientAddGroup.mk (C.gen W)) := by
  rw [map_zsmul,on_prime,h W hw]
  by_cases hz : W.degree = 0
  · rw [hz,zero_zsmul,zero_zsmul]
  rw [if_pos ((pointCodim_image W hz).trans hw)]

#print axioms on_source
end Projected
end H4.Stacks433.B
end
