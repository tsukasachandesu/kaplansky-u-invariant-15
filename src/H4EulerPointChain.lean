import H4EulerPointMotion
import H4EulerLocalIndependent

/-! # 線形条件と六つの平方の切断列 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open IsLocalRing LocalCut

theorem Slot.order : Slot.all.Pairwise fun a b => a ∈ Slot.linear ∨ b ∉ Slot.linear := by
  obtain ⟨a,b,d⟩ := List.nodup_append.mp Slot.nodup
  apply List.pairwise_append.mpr
  refine ⟨List.Pairwise.imp_of_mem (fun h _ _ => Or.inl h) a,
    List.Pairwise.imp_of_mem (fun _ h _ => Or.inr fun e => d _ e _ h rfl) b,?_⟩
  exact fun _ h _ _ => Or.inl h

variable {F : Type} [Field F] {T : Scheme.{0}} {z : T} (u : Col → Column (LocalRing z))

def entry (a : Slot) : LocalRing z := a.param (u a.col)

/-- 一つの変位が、未処理のパラメータを検出し、先に切ったものを零にする。 -/
abbrev Separates (F : Type) [Field F] := IndependentAt (entry u) Slot.all F

theorem chain (s : Slot → Values T) (eq : ∀ a, s a z = a.eqn (u a.col))
    {d : Fin 3 → LocalRing z} (hd : IsUnit (d 0))
    (q : ∀ i, Column.quad d (u i) = 0) (hu : ∀ i, IsUnit ((u i).x i))
    (test : ∀ a ∈ Slot.all, Separates u F ⊥ a) :
    Along s z (entry u) Slot.weight ⊥ Slot.all := by
  apply independent_chain _ _ _ _ Slot.linear (fun _ h => List.mem_append_left _ h)
    Slot.nodup Slot.order _ _ test
  · intro a ha
    rw [eq,entry,a.eqn_linear ha,a.weight_linear ha,pow_one]
  intro a mem ha I past
  have ha' : a ∈ Slot.squares := (List.mem_append.mp mem).resolve_left ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha'
  rw [eq,entry]
  exact square_mod hd u q hu I past i

#print axioms chain

end H4.Stacks433.Two.Ground.PointCut
end
