import H4Eq10Action

/-! # 同じ旗体上で三証人を保持したまま生成元から線形包へ移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Truncated H4.LM.Corrected H4.Work
variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E]
    {p : X ⟶ Spec (.of F)} {q : Y ⟶ Spec (.of k)} {u : Z ⟶ Spec (.of E)}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [Smooth p] [Smooth q] [Smooth u]
    {r : CH X 8 →+ CH Y 8} {g : CH Z 8 →+ CH Y 8}

def Formula (r : CH X 8 →+ CH Y 8) (z : Carrier X) (U P γ : Carrier Y) :=
  restrictAll r z = (2:ℤ) • P + (22:ℤ) • S Y γ ∧ U = P + (12:ℤ) • S Y γ

omit [IsIntegral X] [IsIntegral Y] in
theorem Formula.transfer {z : Carrier X} {U P γ : Carrier Y} (h : Formula r z U P γ) :
    restrictAll r z = (2:ℤ) • U + timesV _ γ := by
  have e : timesV _ γ = (-2:ℤ) • S Y γ := by
    change ((0 : CH Y 8),(-2:ℤ) • γ.1,(-2:ℤ) • γ.2.1) =
      (-2:ℤ) • ((0 : CH Y 8),γ.1,γ.2.1)
    rw [Prod.smul_mk,Prod.smul_mk,smul_zero]
  rw [h.1,h.2,e]
  abel

/-- U と z の次数を同時に指定する。P は周囲の三成分でよい。 -/
def Witness (p : X ⟶ Spec (.of F)) (q : Y ⟶ Spec (.of k)) [Smooth p] [Smooth q]
    (r : CH X 8 →+ CH Y 8) (d : ℤ) (γ : Carrier Y) : Prop :=
  ∃ (z : (group p).M d) (U : (group q).M d) (P : Carrier Y), Formula r z.val U.val P γ

omit [IsIntegral X] [IsIntegral Y] in
theorem restrict_v (r : CH X 8 →+ CH Y 8) (z : Carrier X) :
    restrictAll r (timesV _ z) = timesV _ (restrictAll r z) := T06.lift_v r z

omit [IsIntegral X] in
theorem shift_v (z : Carrier X) : S X (timesV X z) = timesV X (S X z) := by
  change ((0 : CH X 8),0,(-2:ℤ) • z.1) = (0,(-2:ℤ) • (0 : CH X 8),(-2:ℤ) • z.1)
  rw [smul_zero]

theorem Witness.v {d : ℤ} {γ : Carrier Y} (h : Witness p q r (d+3) γ) :
    Witness p q r d (timesV _ γ) := by
  obtain ⟨z,U,P,eq,hU⟩ := h
  refine ⟨⟨_,(group p).v_mem d z.property⟩,⟨_,(group q).v_mem d U.property⟩,
    timesV _ P,?_⟩
  change Formula r (timesV _ z.val) (timesV _ U.val) _ _
  unfold Formula
  rw [restrict_v,eq,hU,shift_v,map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
  exact ⟨rfl,rfl⟩

omit [IsIntegral Z] in
theorem Witness.power {d : ℤ} {γ : Carrier Z} (n : ℕ)
    (h : Witness p q r (d+3*n) (restrictAll g γ)) :
    Witness p q r d (restrictAll g ((timesV _ ^ n) γ)) := by
  induction n generalizing d with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,restrict_v]
    exact (ih (d:=d+3) (by rw [show d+3+3*n = d+3*↑(n+1 : ℕ) by omega]; exact h)).v

theorem transfer_span
    (source : ∀ a : Source u, ∀ i : ℕ, i < 3 → codim a = 5 + 3*i →
      Witness p q r (codim a - 3) (restrictAll g ((group u).gen a)))
    (γ : (group u).M 5) : Witness p q r 2 (restrictAll g γ.val) := by
  refine Submodule.span_induction (p:=fun y _ ↦ Witness p q r 2 (restrictAll g y))
    ?_ ?_ ?_ ?_ γ.property
  · rintro _ ⟨a,i,hi,hd,rfl⟩
    apply Witness.power
    rw [show (2:ℤ) + 3*i = codim a - 3 by omega]
    exact source a i hi hd
  · refine ⟨0,0,0,?_⟩
    simp [Formula]
  · rintro a b _ _ ⟨z,U,P,hz,hU⟩ ⟨w,V,Q,hw,hV⟩
    refine ⟨z+w,U+V,P+Q,?_⟩
    simp only [Formula,Submodule.coe_add,map_add,hz,hU,hw,hV]
    constructor <;> abel
  rintro a x _ ⟨z,U,P,hz,hU⟩
  refine ⟨a • z,a • U,a • P,?_⟩
  have lin (y : Carrier Y) : S Y (a • y) = a • S Y y :=
    map_smul ((S Y).toZModLinearMap 8) a y
  have dist (v w : Carrier Y) : a • (v+w) = a • v + a • w := smul_add a v w
  have comm (d : ℤ) (v : Carrier Y) : a • d • v = d • a • v := smul_comm _ _ _
  simp only [Formula,Submodule.coe_smul_of_tower,map_smul,hz,hU,lin,dist,comm,and_self]

#print axioms Formula.transfer
#print axioms transfer_span
end H4.Stacks433.Eq10
end
