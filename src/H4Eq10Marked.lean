import H4Eq10Matrix
import H4Eq10Fiber
import H4BertiniSections

/-! # 指定点を一つの軸にした切断列 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}

structure Grid (p : X ⟶ Spec (.of k)) (L : Line X) (d : Fin 8 → k) (a : Axis → Values X) :
    Prop where
  regular : ∀ j, L.IsSection (a j)
  spans : ∀ z, ∃ j, IsUnit (a j z)
  relation : ∀ z, quad (κ p z ∘ d) (fun j => a j z) = 0

def Marked (a : Axis → Values X) (i : Y ⟶ X) : Prop :=
  ∀ ⦃T : Scheme.{0}⦄ (r : T ⟶ X), (∃ h : T ⟶ Y, h ≫ₘ i = r) ↔
    ∀ (t : T) (j : Axis), j ≠ ay 0 → (r.stalkMap t).hom (a j (r t)) = 0

variable [Infinite k] (A : (Fin 16 → k) ≃ₗ[k] (Axis → k))

theorem pole_test {R : Type} [CommRing R] [Nontrivial R] (f : k →+* R) (x : Fin 16 → R)
    (v : Fin 16 → k) (e : A v = pole k) (gen : ∃ j, IsUnit (change f A x j)) :
    (∃ u : Rˣ, ∀ j, x j = u.val * f (v j)) ↔
      ∀ j, j ≠ ay 0 → change f A x j = 0 := by
  constructor
  · rintro ⟨u,hu⟩ j hj
    rw [funext hu,change_mul,show (fun i => f (v i)) = f ∘ v from rfl,change_base,e]
    simp [pole,Pi.single_eq_of_ne hj]
  intro h
  obtain ⟨l,hl⟩ := gen
  have el : l = ay 0 := by_contra fun hn => hl.ne_zero (h _ hn)
  subst l
  let u := hl.unit
  refine ⟨u,?_⟩
  have eq : change f A x = fun j => u.val * f (pole k j) := by
    funext j
    by_cases hj : j = ay 0
    · subst j
      simp [pole,u]
    rw [h _ hj]
    simp [pole,Pi.single_eq_of_ne hj]
  intro j
  calc
    _ = change f A.symm (change f A x) j := congrFun (undo f A x).symm j
    _ = _ := by
      rw [eq,change_mul,show (fun i => f (pole k i)) = f ∘ pole k from rfl,change_base,← e,
        A.symm_apply_apply]
      rfl

open Kap15

theorem marked (s : Fin 16 → k) (q : ∀ x, quad d (A x) = Diag s x)
    (v : Fin 16 → k) (e : A v = pole k) (c : Family X 15)
    (hc : ∀ j, L.IsSection (c j)) (sp : Spans c) (onq : On p s c) (h : PointFiber p c v i) :
    ∃ a, Grid p L d a ∧ Marked a i := by
  let b (j : Axis) : Values X := fun z => change (κ p z) A (fun l => c l z) j
  have gen (z : X) : ∃ j, IsUnit (b j z) := by
    obtain ⟨l,hl⟩ := sp z
    let t := fun l => c l z
    change IsUnit (t l) at hl
    have unit : IsUnit (change (κ p z) A.symm (change (κ p z) A t) l) := by rw [undo]; exact hl
    obtain ⟨j,_,hj⟩ := exists_of_isUnit_sum unit
    exact ⟨j,isUnit_of_mul_isUnit_right hj⟩
  refine ⟨b,⟨?_,gen,fun z => (change_quad _ _ _ _ q _).trans (onq z)⟩,?_⟩
  · intro j
    have eq : b j = Bertini.combine p c (fun t => A (Pi.single t 1) j) := by
      funext z
      have ev : κ p z = (X.presheaf.germ ⊤ z trivial).hom.comp (scalars p ⊤) := by
        simp [κ,scalars]
      simp only [b,change,Bertini.combine,ev,RingHom.comp_apply]
    rw [eq]
    exact combine_section p hc sp _
  intro T r
  rw [h r]
  have eq (t : T) (j : Axis) :
      (r.stalkMap t).hom (b j (r t)) = change (κ (r ≫ₘ p) t) A
        (fun l => Homogeneous.read r c l t) j := by
    simp only [b,change,map_sum,map_mul,κ_read,Homogeneous.read]
  simp only [eq,Homogeneous.Same,constant]
  apply forall_congr'
  intro t
  apply pole_test A _ _ _ e
  obtain ⟨j,hj⟩ := gen (r t)
  exact ⟨j,(eq t j) ▸ hj.map (r.stalkMap t).hom⟩

#print axioms marked
end H4.Stacks433.Eq10
end
