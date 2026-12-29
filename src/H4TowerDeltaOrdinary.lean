import H4TowerDeltaLoss
import H4TowerOnto

/-! # 式 (8) の通常 CH² 降下を補正群の定数項に適用する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 Kaplansky
open H4.Generic.Cycles.Low


open Kap15.LowFlag

/-- 体を変えても同じ三成分の差を使う。 -/
theorem split_over {g : F →+* E} (onto : H4.Tower.Onto f g 8)
    (y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f)) :
    ∃ (x : Family.M₂ (@D5.terms @D5.allModels) f)
      (z : Family.M₂ (@D5.terms @D5.allModels) (g.comp f)),
      z.val.1 = 0 ∧ y.val = restrictAll (baseRes f g 8) x.val + z.val := by
  let T := D5.terms @D5.allModels (g.comp f)
  let T₀ := D5.terms @D5.allModels f
  obtain ⟨u,hu⟩ := onto (twoMap (reduction T) (identify T y))
  obtain ⟨w,hw⟩ := twoMap_onto (reduction T₀) (resolve f) u
  let x := (identify T₀).symm w
  have e : x.val.1 = u.val := congrArg Subtype.val hw
  let a := restrictAll (baseRes f g 8) x.val
  have ha : a ∈ degreeTwo T := TowerScalar.restrict_mem g x
  refine ⟨x, ⟨y.val - a, (degreeTwo T).sub_mem y.property ha⟩, ?_, ?_⟩
  · change y.val.1 - baseRes f g 8 x.val.1 = 0
    rw [e, sub_eq_zero]
    exact hu.symm
  change y.val = a + (y.val - a)
  rw [add_comm, sub_add_cancel]

/-- 補正類から初期体の補正類の制限を一度引けば、差の第一成分は厳密に零になる。 -/
theorem split_at_root (hist : Reached F f) (y : Family.M₂ (@D5.terms @D5.allModels) f) :
    ∃ (x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀))
      (z : Family.M₂ (@D5.terms @D5.allModels) f),
      z.val.1 = 0 ∧ y.val = restrictAll (baseRes (RingHom.id K₀) f 8) x.val + z.val :=
  split_over (f:=RingHom.id K₀) (g:=f) (H4.Tower.onto_reached hist 8) y

/-- 通常の素サイクルで妨げられる枝を除去する。旧段の総和と異方性を残す。 -/
theorem corrected_obstruction (bad : ¬ H4) :
    ¬ Initial ∨
    ∃ (F : Type) (_ : Field F) (f : K₀ →+* F) (q : Fin 16 → F)
      (_ : Fact (∀ r : Rat14 F, r^2 ≠ rad q + 0*r)),
      Reached F f ∧ Aniso (Kap15.coeff f) ∧ Aniso q ∧
        (∀ x : Family.M₂ (@D5.terms @D5.allModels) f,
          reading f 8 x.val.2.2 + 4 * reading f 1 x.val.1 = 0) ∧
        Failure ((algebraMap F (Quad q)).comp f) := by
  rcases obstruction bad with h|⟨F,i,f,q,hn,hist,hf,hq,old,h⟩
  · exact .inl h
  refine .inr ⟨F,i,f,q,hn,hist,hf,hq,old,?_⟩
  rcases h with ⟨y,hy,ne⟩|fail
  · obtain ⟨x,hx⟩ := H4.Tower.onto_sixteen f q hq 2
      ⟨prime 2 y,_,Low.single_hom (k:=2) (by simpa using hy),rfl⟩
    exact (ne ⟨x.val,hx⟩).elim
  exact fail

/-- 各到達体での総和を、初期条件とその体の核だけで判定する。 -/
theorem sum_iff (hist : Reached F f) :
    (∀ y : Family.M₂ (@D5.terms @D5.allModels) f,
      reading f 8 y.val.2.2 + 4 * reading f 1 y.val.1 = 0) ↔
      Initial ∧ ¬ Failure f := by
  obtain ⟨τ⟩ := H4.CommonField.generic
  have := countableBase
  have := countableStage hist
  obtain ⟨σ,h⟩ := H4.CommonField.extend f (H4.CommonField.root τ)
  let f₀ := RingHom.id K₀
  have base (b : K₀ →+* ℂ) (e : b = H4.CommonField.root τ) :
      (∀ x : Family.M₂ (@D5.terms @D5.allModels) f₀,
        TowerScalar.value (σ:=b) (f:=f₀) (τ:=τ) e x.val = 0) ↔ Initial := by
    subst b
    exact (TowerScalar.initial_iff τ).trans (initial_iff τ)
  have one (x : CH (model f) 8) : TowerScalar.test h 1 x = reading f 1 x := by
    suffices u : ∀ {a : K₀ →+* ℂ} (w : σ.comp f = a),
        Direct.read (closedTests a) 1 (toTarget w 8 x) = reading f 1 x from u h
    rintro a rfl
    exact read_closed f _ 1 _
  have ev (x : Carrier (model f)) :
      TowerScalar.value h x = reading f 8 x.2.2 + 4 * reading f 1 x.1 := by
    change TowerScalar.test h 8 _ + 4 * TowerScalar.test h 1 _ = _
    rw [test_eq h,one]
  have from_base (x : Carrier (model f₀)) :
      TowerScalar.value h (restrictAll (baseRes f₀ f 8) x) =
      TowerScalar.value (σ:=σ.comp f) (f:=f₀) (τ:=τ) h x :=
    TowerScalar.value_base (f:=f₀) (ρ:=σ) f h x
  constructor
  · intro good
    constructor
    · apply (base _ h).mp
      intro x
      rw [← from_base,ev]
      exact good ⟨_,TowerScalar.restrict_mem f x⟩
    intro fail
    obtain ⟨z,hz,bad⟩ := (fail_iff h hist).mp fail
    have eq := good z
    rw [hz,map_zero,mul_zero,add_zero,← test_eq h,bad] at eq
    exact (by decide : (4 : ZMod 8) ≠ 0) eq
  rintro ⟨start,safe⟩ y
  obtain ⟨x,z,hz,e⟩ := split_at_root hist y
  have zero : TowerScalar.test h 8 z.val.2.2 = 0 := by
    by_contra ne
    exact safe ((fail_iff h hist).mpr (TowerScalar.kernel_four h z hz ne))
  rw [← ev,e,map_add,from_base,(base _ h).mpr start x,zero_add,ev,hz,map_zero,mul_zero,
    add_zero,← test_eq h]
  exact zero

#check sum_iff
#print axioms sum_iff

#check H4.Tower.onto_reached
#check split_at_root
#check corrected_obstruction
#print axioms split_over
#print axioms split_at_root
#print axioms corrected_obstruction
end H4.Stacks433.TowerDelta
end
