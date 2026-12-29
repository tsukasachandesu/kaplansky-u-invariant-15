import H4CommonTower
import H4Work09GrCongruences

/-! # 共通模型での初期値を普通の Gr 上の合同式から得る

比較には generic_square を使う。保存と終端にも同じ複素模型の同じ試験を渡す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.IAS
open H4.Work.T10 H4.Work.T10.Family H4.Work.T09
namespace H4.CommonField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local notation "ι₀" => RingHom.id K₀

variable {τ : Symmetric.F →+* ℂ}
    (terms : ∀ {L : Type} [Field L] (f : K₀ →+* L), Terms (Family.proj f))
    (b : Direct.Tests (Target τ)) (m : GrNumbers.Tests)
    (table : GrNumbers.TableMod m (Direct.after b (fromGeneric τ 8)))
    (two : GrNumbers.TwoTests m (terms ι₀)) (five : GrNumbers.FiveTest m (terms ι₀))
include table two five

theorem seed_of_gr (x : Family.M₂ @terms ι₀) :
    Valid (raw @terms b (σ:=root τ) rfl x) ∧
    ∃ i j, same (coords @terms b (σ:=root τ) rfl x) (generated i j) := by
  refine GrNumbers.initial_mod m _ table @terms two five
    (Direct.after b (baseRes ι₀ (root τ) 8)) ?_ x
  intro y
  apply congrArg GrNumbers.obstruction
  change _ = Direct.probe b (fromGeneric τ 8 (Initial.h 8 y.val.1),
    fromGeneric τ 8 (Initial.h 8 y.val.2.1),fromGeneric τ 8 (Initial.h 8 y.val.2.2))
  rw [generic_square,generic_square,generic_square]
  rfl

theorem fifteen_of_gr (pres : Preservation @terms b) (test : detects b) :
    KaplanskyUInvariant.IsUInvariant 15 :=
  fifteen @terms b (seed_of_gr @terms b m table two five) pres test

#print axioms seed_of_gr
#print axioms fifteen_of_gr
end H4.CommonField
end
