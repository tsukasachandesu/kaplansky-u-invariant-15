import H4Eq10Open

/-! # 有限個の開と複数の切断系で同じ体の係数を選ぶ -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing H4.LM H4.LM.Bertini
open H4.Generic.Cycles H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.LocalCut
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000
variable {μ σ ι k : Type} [Field k] {X : Scheme.{0}} {L : Line X} {s : μ → Values X}
open MvPolynomial TopologicalSpace

def General (C : (σ → k) → Prop) : Prop :=
  ∃ P : PA σ k, P ≠ 0 ∧ ∀ b : σ → k, eval b P ≠ 0 → C b

theorem General.all {δ : Type} [Fintype δ] (C : δ → (σ → k) → Prop)
    (h : ∀ j, General (C j)) : General (fun b => ∀ j, C j b) := by
  choose P hn hp using h
  refine ⟨∏ j, P j,Finset.prod_ne_zero_iff.mpr (fun j _ => hn j),?_⟩
  intro b hb j
  rw [map_prod,Finset.prod_ne_zero_iff] at hb
  exact hp j b (hb j (Finset.mem_univ _))

theorem General.choose_pair [Infinite k] {C D : (σ → k) → Prop}
    (h : General C) (e : General D) : ∃ b, C b ∧ D b := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,e⟩ := e
  obtain ⟨b,hb⟩ : ∃ b, eval b (P*Q) ≠ 0 := by
    by_contra! none
    exact (mul_ne_zero hP hQ) (MvPolynomial.funext fun b => by rw [none,map_zero])
  rw [map_mul,mul_ne_zero_iff] at hb
  exact ⟨b,h b hb.1,e b hb.2⟩

namespace LinearRows
variable (D : LinearRows k μ σ ι) (p : X ⟶ Spec (.of k))

def transverse (s : μ → Values X) (j : μ) (b : σ → k) : Prop :=
  ∀ z, IsUnit (s j z) → (∀ l, ¬ IsUnit (D.sections p s b l z)) →
    Free (fun l => D.sections p s b l z)

theorem general [Fintype μ] [Fintype ι] [NoetherianSpace X] [Smooth p] [CharZero k]
    (hs : ∀ i, L.IsSection (s i)) {j : μ} (h : D.full j) :
    General (D.transverse p s j) := by
  classical
  let V : Set X := {z | IsUnit (s j z)}
  choose U hx f hf e using fun x : V => normalized hs j x.val x.property
  choose P hn hp using fun x : V => D.at_chart p h (U x) (f x) (hf x) (e x)
  obtain ⟨F,hF⟩ := (NoetherianSpace.isCompact V).elim_finite_subcover
    (fun x : V => ((U x).1 : Set X)) (fun x => (U x).1.isOpen)
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  refine ⟨∏ x ∈ F, P x,Finset.prod_ne_zero_iff.mpr (fun x _ => hn x),?_⟩
  intro b hb z hz
  obtain ⟨x,hm,hz'⟩ := Set.mem_iUnion₂.mp (hF hz)
  rw [map_prod,Finset.prod_ne_zero_iff] at hb
  exact hp x b (hb x hm) z hz'

#print axioms general
end LinearRows
end H4.Stacks433.Eq10.Transverse
end
