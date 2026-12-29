import H4Eq10Eliminate
import H4Eq10Surjective

/-! # 滑らかなアフィン開上で有限個の多項式を同時に横断的に切る -/
noncomputable section
open TrivSqZeroExt MvPolynomial H4.LM.Bertini
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k K R σ ι : Type} [Field k] [Field K] [CommRing R]
variable [Fintype ι] [Algebra k R] (F : ι → PA σ R)

def Independent (s : ι → R) : Prop :=
  ∀ {J : Type} [Field J] (u : R →+* J), (∀ l, u (s l) = 0) → ∀ c : ι → J,
    ∃ q : R →+* Dual J, (∀ x, (q x).fst = u x) ∧ ∀ l, (q (s l)).snd = c l

theorem affine [CharZero k] [Algebra.Smooth k R] (h : Moving F) :
    ∃ P : PA σ k, P ≠ 0 ∧ ∀ b : σ → k, eval b P ≠ 0 →
      Independent (fun l => eval (algebraMap k R ∘ b) (F l)) := by
  classical
  choose P ne mem using avoid_row (k:=k) F h
  refine ⟨∏ r, P r,Finset.prod_ne_zero_iff.mpr (fun r _ => ne r),?_⟩
  intro b hb J _ u hz c
  apply onto (k:=k) u _ _ c
  intro w r hr hw
  let φ := u.comp (eval (algebraMap k R ∘ b))
  let v := eval₂Hom φ w
  have le : bad F k r ≤ RingHom.ker v := by
    rw [bad_iff]
    refine ⟨by rw [show v (X r) = _ from eval₂Hom_X' ..,hr],
      fun l => by rw [show v (C (F l)) = _ from eval₂Hom_C ..]; exact hz l,?_⟩
    intro d
    simpa only [v,eval₂Hom_X',eval₂Hom_C,φ,RingHom.comp_apply,specialize] using hw d
  have z : v (C (MvPolynomial.map (algebraMap k R) (P r))) = 0 := le (mem r)
  rw [show v (C _) = _ from eval₂Hom_C ..,show φ = u.comp _ from rfl,RingHom.comp_apply,
    eval_map,← eval₂_comp] at z
  have nz := (Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at hb :
    ∏ j, eval b (P j) ≠ 0)) r (Finset.mem_univ _)
  exact (map_ne_zero_iff (u.comp (algebraMap k R)) (RingHom.injective _)).mpr nz z

#print axioms affine
end H4.Stacks433.Eq10.Transverse
end
