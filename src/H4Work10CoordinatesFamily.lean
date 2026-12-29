import H4Work10CoordinatesOrdinary
import H4SeedGrGround

/-! # すべての体で同じ対角模型を使う次数 2 の群と座標 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated
namespace H4.Work.T10
open H4.Work.T09
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- 全ての拡大体で定義できるように次元を点の高さの上限で書く。 -/
def degreeTwo (t : Terms p) : Submodule (ZMod 8) (Carrier P) :=
  Submodule.span (ZMod 8) {x | ∃ (a : Source p) (i : ℕ),
    i < 3 ∧ ((⨆ y : P, Order.height y).toNat : ℤ) - a.dim = 2 + 3 * i ∧
      x = ((corrected t).v ^ i) ((corrected t).gen a)}

theorem degreeTwo_eq [IsIntegral P] (t : Terms p) : degreeTwo t = (corrected t).M 2 := by
  have h : (⨆ y : P, Order.height y) = Order.height (genericPoint P) :=
    le_antisymm (iSup_le fun y => Order.height_mono
      (show y ≤ genericPoint P from (genericPoint_spec P).specializes trivial))
      (le_iSup (fun y : P => Order.height y) (genericPoint P))
  unfold degreeTwo
  rw [h]
  rfl

def identify [IsIntegral P] (t : Terms p) : degreeTwo t ≃ (corrected t).M 2 where
  toFun x := ⟨x.val,by rw [← degreeTwo_eq]; exact x.property⟩
  invFun x := ⟨x.val,by rw [degreeTwo_eq]; exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Family
variable {F E : Type} [Field F] [Field E]

abbrev toBase (f : K₀ →+* F) : Spec (.of F) ⟶ Gr.initial :=
  Spec.map (CommRingCat.ofHom f)
abbrev model (f : K₀ →+* F) := pullback (toBase f) Gr.groundMap
abbrev proj (f : K₀ →+* F) : model f ⟶ Spec (.of F) := pullback.fst _ _

variable (terms : ∀ {L : Type} [Field L] (f : K₀ →+* L), Terms (proj f))
    (split : ∀ {L : Type} [Field L], (K₀ →+* L) → Scheme.{0})
    (basis : ∀ {L : Type} [Field L] (f : K₀ →+* L), Ordinary (split f))
    (res : ∀ {L : Type} [Field L] (f : K₀ →+* L), CH (model f) 8 →+ CH (split f) 8)

def M₂ (f : K₀ →+* F) : Type := ↥(degreeTwo (terms f))

def coord (f : K₀ →+* F) (x : M₂ @terms f) : Coeff :=
  decode (after (basis f) (res f) x.val)

variable {f : K₀ →+* F} {g : K₀ →+* E}

def baseChange [IsIntegral (model f)] [IsIntegral P] (t : Terms p)
    (h : CH (model f) 8 →+ CH P 8)
    (src : ∀ a : Source (proj f), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll h ((corrected (terms f)).gen a) ∈ (corrected t).M (codim a))
    (x : M₂ @terms f) : (corrected t).M 2 :=
  ⟨restrictAll h x.val,maps_two h src (identify (terms f) x).property⟩

/-- 共通の分裂拡大で二つの通常の基底が一致すれば整数代表も一致する。 -/
theorem natural {T : Scheme.{0}} (d : Ordinary T)
    (r : CH (split f) 8 →+ CH T 8) (r' : CH (split g) 8 →+ CH T 8)
    (hr : ∀ i, r (basis f i) = d i) (hr' : ∀ i, r' (basis g i) = d i)
    (h : CH (model f) 8 →+ CH (model g) 8)
    (sq : ∀ y, r' (res g (h y)) = r (res f y))
    (x : M₂ @terms f) (y : M₂ @terms g) (hy : y.val = restrictAll h x.val) :
    coord @terms @split @basis @res g y = coord @terms @split @basis @res f x := by
  unfold coord
  rw [hy,← after_natural (basis g) d (res g) r' hr',
    T09.compare (basis f) d (res f) (r'.comp (res g)) h r hr sq]

#print axioms degreeTwo_eq
#print axioms baseChange
#print axioms natural
end Family
end H4.Work.T10
end
