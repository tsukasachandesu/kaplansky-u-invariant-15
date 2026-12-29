import H4TowerFree

/-! # 有限自由分解の構成

五段進むと得られる自由基底で分解を止める。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}


inductive Resolved {S : Type} [CommRing S] : {L : Type} → Submodule S (L → S) → Prop
  | zero {L : Type} : Resolved (⊥ : Submodule S (L → S))
  | step {L J : Type} [Fintype J] {M : Submodule S (L → S)}
      (d : (J → S) →ₗ[S] (L → S)) (eq : d.range = M) (tail : Resolved d.ker) : Resolved M

theorem resolve_free {S : Type} [CommRing S] {L : Type} [Fintype J] {g : J → L → S}
    {M : Submodule S (L → S)} (li : LinearIndependent S g)
    (gen : Submodule.span S (Set.range g) = M) : Resolved M := by
  refine Resolved.step (Fintype.linearCombination S g)
    ((Fintype.range_linearCombination S g).trans gen) ?_
  have hk : LinearMap.ker (Fintype.linearCombination S g) = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [LinearMap.mem_ker,Fintype.linearCombination_apply] at hv
    exact funext (Fintype.linearIndependent_iff.mp li v hv)
  rw [hk]
  exact Resolved.zero

theorem resolve_steps [Fintype I] [Infinite K] (split : Splits q) (hq : Pure 2 q)
    (gr : Graded w N) (mk : MinimalKernel N)
    (d k : ℕ) (hdk : d+k = 5) (sep : Separated k N) :
    Resolved (N.map (atOne q I)) := by
  induction d generalizing k I with
  | zero =>
    have h : Ready w N := ⟨hq,gr,mk,by rwa [show (5:ℕ) = k by omega]⟩
    obtain ⟨J,inst,g,li,gen⟩ := h.free_image split
    exact resolve_free li gen
  | succ d ih =>
    obtain ⟨J,inst,u,g,_,e,ggr,gmk⟩ := presentation hq gr
    have eq : (matrix g).range = N := e
    refine Resolved.step (affineMatrix g) (by rw [←eq,image_matrix]) ?_
    rw [←kernel_matrix gr hq eq]
    exact ih ggr gmk (k+1) (by omega) (sep.ker eq)

theorem resolve_graded [Fintype I] [Infinite K] (split : Splits q) (hq : Pure 2 q)
    (gr : Graded w N) : Resolved (N.map (atOne q I)) := by
  obtain ⟨J,inst,u,g,_,e,ggr,gmk⟩ := presentation hq gr
  have eq : (matrix g).range = N := e
  refine Resolved.step (affineMatrix g) (by rw [←eq,image_matrix]) ?_
  rw [←kernel_matrix gr hq eq]
  exact resolve_steps split hq ggr gmk 4 1 rfl ((separated_zero _).ker eq)

#print axioms resolve_graded
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
