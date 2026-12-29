import H4TowerLeading

/-! # 一次数分の基底を下の次数と独立に持ち上げる -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}

variable (h : Ready w N)


variable {U : Submodule K (level w N n)} [Fintype J]

def atoms (b : Basis J K U) (j : J) : I → R q := atOne q I (rep (b j).val)

theorem basis_zero {V : Type} [AddCommGroup V] [Module K V]
    (b : Basis J K V) (c : J → K) (hc : ∑ j, c j • b j = 0) : ∀ j, c j = 0 :=
  Fintype.linearIndependent_iff.mp b.linearIndependent c hc

theorem pair_coeff {V : Type} [AddCommGroup V] [Module K V]
    {W : Submodule K V} (b : Basis J K W) (p : End K V)
    (hp : ∀ a d : W, a.val + p d.val = 0 → a = 0 ∧ d = 0)
    (c d : J → K) (e : (∑ j, c j • b j : W).val + p (∑ j, d j • b j : W).val = 0) :
    ∀ j, c j = 0 ∧ d j = 0 := by
  obtain ⟨x,y⟩ := hp _ _ e
  exact fun j => ⟨basis_zero b c x j,basis_zero b d y j⟩

theorem eval_vanish [Infinite K] (a : J → R q)
    (hv : ∀ t : Fin 4 → K, ∀ j, eval t (a j).re = 0 ∧ eval t (a j).im = 0) :
    ∀ j, a j = 0 := by
  intro j
  apply QuadraticAlgebra.ext
  · apply MvPolynomial.funext
    intro t
    change eval t (a j).re = eval t 0
    rw [map_zero]
    exact (hv t j).1
  · apply MvPolynomial.funext
    intro t
    change eval t (a j).im = eval t 0
    rw [map_zero]
    exact (hv t j).2

include h

theorem Ready.pencil_independent
    (st : ∀ i : Fin 4, ∀ v ∈ U, h.action n i.succ v ∈ U)
    (ind : IndependentPair (h.action n 0) U)
    (t : Fin 4 → K) (a b : U) (e : a.val + h.pencil n t b.val = 0) :
    a = 0 ∧ b = 0 := by
  have hm : h.variablePart n t b.val ∈ U := by
    rw [variablePart,LinearMap.sum_apply]
    exact U.sum_mem (fun i _ => U.smul_mem _ (st i _ b.property))
  rw [pencil,LinearMap.add_apply,add_comm (h.action n 0 b.val),←add_assoc] at e
  obtain ⟨ha,hb⟩ := ind _ (U.add_mem a.property hm) _ b.property e
  rw [hb,map_zero,add_zero] at ha
  exact ⟨Subtype.ext ha,Subtype.ext hb⟩

theorem Ready.top_sum (b : Basis J K U) (a : J → R q) (t : Fin 4 → K) :
    topIm q w n t (∑ j, a j • atoms b j) =
      ((∑ j, eval t (a j).re • b j : U).val +
        h.pencil n t (∑ j, eval t (a j).im • b j : U).val).val := by
  rw [map_sum]
  simp only [atoms,h.top_atom,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    map_sum,map_smul,Finset.sum_add_distrib]

theorem Ready.block_independent [Infinite K]
    (st : ∀ i : Fin 4, ∀ v ∈ U, h.action n i.succ v ∈ U)
    (ind : IndependentPair (h.action n 0) U)
    (b : Basis J K U) (a : J → R q)
    (e : ∀ t, topIm q w n t (∑ j, a j • atoms b j) = 0) :
    ∀ j, a j = 0 := by
  apply eval_vanish
  intro t
  have eq := e t
  rw [h.top_sum] at eq
  exact pair_coeff b (h.pencil n t) (h.pencil_independent st ind t)
    (fun j => eval t (a j).re) (fun j => eval t (a j).im) (Subtype.ext eq)

theorem Ready.extend_independent [Infinite K]
    (st : ∀ i : Fin 4, ∀ v ∈ U, h.action n i.succ v ∈ U)
    (ind : IndependentPair (h.action n 0) U)
    (b : Basis J K U) {L : Type} [Fintype L] {g : L → I → R q}
    (li : LinearIndependent (R q) g)
    (low : ∀ l j, n = (w j:ℤ)+1 → g l j = 0) :
    LinearIndependent (R q) (Sum.elim g (atoms b)) := by
  rw [Fintype.linearIndependent_iff]
  intro c e
  rw [Fintype.sum_sum_type] at e
  simp only [Sum.elim_inl,Sum.elim_inr] at e
  have zero : ∀ j, c (.inr j) = 0 := by
    apply h.block_independent st ind b (fun j => c (.inr j))
    intro t
    rw [eq_neg_of_add_eq_zero_right e,map_neg,map_sum]
    suffices hh : ∀ l, topIm q w n t (c (.inl l) • g l) = 0 by simp [hh]
    intro l
    ext j
    change (if n = (w j:ℤ)+1 then eval t (c (.inl l) * g l j).im else 0) = 0
    split
    · rename_i he
      simp [low _ _ he]
    · rfl
  simp only [zero,zero_smul,Finset.sum_const_zero,add_zero] at e
  rintro (l|j)
  · exact Fintype.linearIndependent_iff.mp li (fun l => c (.inl l)) e l
  · exact zero j

#print axioms Ready.block_independent
#print axioms Ready.extend_independent
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
