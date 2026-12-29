import H4Eq10Lift
import H4Eq10Vertical

/-! # パラメータ微分の全射性から代数的独立な係数で左核が消える -/
noncomputable section
open TrivSqZeroExt MvPolynomial H4.LM.Bertini
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k K R σ ι : Type} [Field k] [Field K] [CommRing R]
variable [Fintype ι] (F : ι → PA σ R)

/-- 全てのパラメータ方向を消す行は零。共通零点だけで調べる。 -/
def Moving : Prop :=
  ∀ {J : Type} [Field J] (u : R →+* J) (b : σ → J),
    (∀ l, eval₂Hom u b (F l) = 0) → ∀ w : ι → J,
      (∀ x : σ → Dual J, (∀ p, (x p).fst = b p) → ∑ l, w l * (vary u x (F l)).snd = 0) →
      ∀ l, w l = 0

variable [Algebra k R] [Algebra.Smooth k R] [CharZero k]

theorem generic (h : Moving F) (u : R →+* K) (b : σ → K)
    (inj : Function.Injective (eval₂Hom (u.comp (algebraMap k R)) b))
    (z : ∀ l, eval₂Hom u b (F l) = 0)
    (w : ι → K) (vanish : ∀ d : Derivation k R R,
      ∑ l, w l * eval₂Hom u b (vertical d (F l)) = 0) : ∀ l, w l = 0 := by
  apply h u b z w
  intro x hx
  obtain ⟨i,hi,hk,ex⟩ := direction _ _ inj x hx
  obtain ⟨n,d,c,hd⟩ := expand (k:=k) u i hi hk
  have step (l : ι) : (vary u x (F l)).snd +
      ∑ t, eval₂Hom u b (vertical (d t) (F l)) * c t = 0 := by
    rw [← split u i hi b x ex d c hd,z,map_zero,snd_zero]
  have zero : ∑ l, w l * ((vary u x (F l)).snd +
      ∑ t, eval₂Hom u b (vertical (d t) (F l)) * c t) = 0 := by simp only [step,mul_zero,Finset.sum_const_zero]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,← mul_assoc] at zero
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)] at zero
  simpa only [← Finset.sum_mul,vanish,zero_mul,Finset.sum_const_zero,add_zero] using zero

#print axioms generic
end H4.Stacks433.Eq10.Transverse
end
