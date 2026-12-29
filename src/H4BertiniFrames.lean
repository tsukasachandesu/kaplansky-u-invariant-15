import H4BertiniSections
import H4LogRegular

/-!
# 有理関数で局所枠と大域切断を作る

各点の枠を一般点で測る。分母のある有理関数を直線束の切断として
使うには、各点で指定された枠との比が局所環に入れば十分。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace H4.Generic.Cycles
namespace H4.LM.Bertini
open LogModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}

abbrev Rat (X : Scheme.{0}) [IsIntegral X] := (LocalRing (genericPoint X))ˣ
def Reg (x : X) (u : Rat X) : Prop := ∃ a, atGeneric x a = u.val

theorem reg_of_unit {x : X} {u : Rat X} (h : UnitAt x u) : Reg x u := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a.val,congrArg Units.val ha⟩

theorem Reg.mul {x : X} {u v : Rat X} (h : Reg x u) (g : Reg x v) : Reg x (u*v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,by rw [map_mul,ha,hb]; rfl⟩

theorem Reg.pow {x : X} {u : Rat X} (h : Reg x u) (n : ℕ) : Reg x (u^n) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a^n,by rw [map_pow,ha]; rfl⟩

theorem Reg.near {x : X} {u : Rat X} (h : Reg x u) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ z ∈ U, Reg z u := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨U,hx,t,rfl⟩ := X.presheaf.exists_germ_eq a
  refine ⟨U,hx,fun z hz => ⟨X.presheaf.germ U z hz t,?_⟩⟩
  exact (germ_of_section (genericPoint_specializes z) hz t).trans
    ((germ_of_section (genericPoint_specializes x) hx t).symm.trans ha)

theorem unit_of_reg {x : X} {u : Rat X} {a : LocalRing x} (ha : atGeneric x a = u.val)
    (h : UnitAt x u) : IsUnit a := by
  obtain ⟨v,hv⟩ := h
  have inj : Function.Injective (atGeneric x) := IsFractionRing.injective (LocalRing x) X.functionField
  exact (inj (ha.trans (congrArg Units.val hv.symm)) : a = v.val).symm ▸ v.isUnit

def Coords (l : Line X) (F : X → Rat X) : Prop :=
  ∀ x z, z ∈ l.chart x → atGenericUnit z (l.frame z z / l.frame x z) = F z / F x

theorem coords (l : Line X) : Coords l (fun x => l.frame x (genericPoint X)) := by
  intro x z hz
  obtain ⟨U,h,t,e⟩ := (l.regular z x z (l.mem z) hz).1
  apply Units.ext
  change atGeneric z ((l.frame z / l.frame x) z).val =
    ((l.frame z / l.frame x) (genericPoint X)).val
  refine (congrArg (atGeneric z) (e z h).symm).trans ?_
  exact (germ_of_section (genericPoint_specializes z) h t).trans (e _ _)

theorem Coords.tensor {a b : Line X} {F G : X → Rat X} (h : Coords a F) (g : Coords b G) :
    Coords (a.tensor b) (fun z => F z * G z) := by
  intro x z hz
  change atGenericUnit z (a.frame z z * b.frame z z / (a.frame x z * b.frame x z)) = _
  rw [mul_div_mul_comm,map_mul,h x z hz.1,g x z hz.2,mul_div_mul_comm]

theorem from_ratios (V : X → X.Opens) (hv : ∀ x, x ∈ V x) (F : X → Rat X)
    (units : ∀ x z, z ∈ V x → UnitAt z (F x / F z)) :
    ∃ a : Line X, Coords a F := by
  classical
  let r (x : X) : Frames X := fun z => if h : z ∈ V x then (units x z h).choose else 1
  have e (x z : X) (hz : z ∈ V x) : atGenericUnit z (r x z) = F x / F z := by
    simp only [r,dif_pos hz]
    exact (units x z hz).choose_spec
  let a : Line X := {
    chart := V
    mem := hv
    frame := r
    regular := by
      intro x y z hx hy
      refine regular_of_constant _ z (V x ⊓ V y) ⟨hx,hy⟩ (F x / F y) ?_
      intro w hw
      rw [Pi.div_apply,map_div,e _ _ hw.1,e _ _ hw.2,div_div_div_cancel_right] }
  refine ⟨a,?_⟩
  intro x z hz
  change atGenericUnit z (r z z / r x z) = _
  rw [map_div,e _ _ (hv z),e _ _ hz,div_div_div_cancel_right]

theorem generated_of_ratios [Fintype ι] {a : Line X} {F : X → Rat X} (h : Coords a F)
    (u : ι → Rat X) (reg : ∀ i z, Reg z (u i / F z))
    (gen : ∀ z, ∃ i, UnitAt z (u i / F z)) : Generated a := by
  choose t ht using reg
  let s (i : ι) : Values X := fun z => t i z * (a.frame z z).val
  refine ⟨ι,inferInstance,s,fun i x => ?_,fun z => ?_⟩
  · refine germAt_of_constant _ x (a.chart x) (a.mem x) (u i / F x).val ?_
    intro z hz
    change atGeneric z (t i z * (a.frame z z).val * ((a.frame x z)⁻¹).val) = _
    rw [mul_assoc, map_mul,ht]
    change (u i / F z).val * (atGenericUnit z (a.frame z z / a.frame x z)).val = _
    rw [h x z hz,← Units.val_mul,div_mul_div_cancel]
  · obtain ⟨i,hi⟩ := gen z
    exact ⟨i,(unit_of_reg (ht i z) hi).mul (Units.isUnit _)⟩

end H4.LM.Bertini
end
