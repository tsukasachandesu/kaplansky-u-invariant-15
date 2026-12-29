import H4Eq10Generic

/-! # 環準同型に関して自然な一次式の族を普遍多項式として評価する -/
noncomputable section
open TrivSqZeroExt MvPolynomial H4.LM.Bertini
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k K R σ ι : Type} [Field k] [Field K] [CommRing R]
variable {μ : Type}

structure LinearRows (k μ σ ι : Type) [Field k] where
  run : ∀ {A : Type} [CommRing A], (k →+* A) → (μ → A) → (σ → A) → ι → A
  map : ∀ {A B : Type} [CommRing A] [CommRing B] (u : A →+* B) (f : k →+* A) a b l,
    u (run f a b l) = run (u.comp f) (u ∘ a) (u ∘ b) l
  scale : ∀ {A : Type} [CommRing A] (f : k →+* A) a b (t : A) l,
    run f (fun j => a j * t) b l = run f a b l * t

namespace LinearRows
variable (D : LinearRows k μ σ ι)

def full (j : μ) : Prop :=
  ∀ {J : Type} [Field J] (f : k →+* J) (a : μ → J), a j = 1 →
    ∀ b : σ → J, (∀ l, D.run f a b l = 0) → ∀ c : ι → J,
      ∃ x : σ → Dual J, (∀ p, (x p).fst = b p) ∧ ∀ l,
        (D.run ((inlHom J J).comp f) ((inlHom J J) ∘ a) x l).snd = c l

variable [Algebra k R]

def polynomials (a : μ → R) : ι → PA σ R :=
  D.run (C.comp (algebraMap k R)) (C ∘ a) X

theorem eval_polynomials {A : Type} [CommRing A] (u : R →+* A) (a : μ → R) (x : σ → A) (l : ι) :
    eval₂Hom u x (D.polynomials a l) = D.run (u.comp (algebraMap k R)) (u ∘ a) x l := by
  rw [polynomials,D.map,← RingHom.comp_assoc,eval₂Hom_comp_C]
  simp only [Function.comp_def,eval₂Hom_C,eval₂Hom_X']

theorem moving [Fintype ι] {j : μ} (h : D.full j) (a : μ → R) (ha : a j = 1) :
    Moving (D.polynomials a) := by
  classical
  intro J _ u b z w vanish l
  have hz : ∀ l, D.run (u.comp (algebraMap k R)) (u ∘ a) b l = 0 := by
    intro i; rw [← eval_polynomials]; exact z i
  obtain ⟨x,hx,eq⟩ := h _ _ (by simp [ha]) b hz (Pi.single l 1)
  have e (i : ι) : (vary u x (D.polynomials a i)).snd = (Pi.single l 1 : ι → J) i := by
    rw [vary,eval_polynomials]; exact eq i
  simpa [e,Pi.single_apply] using vanish x hx

theorem eval_ground (a : μ → R) (b : σ → k) (l : ι) :
    eval (algebraMap k R ∘ b) (D.polynomials a l) =
      D.run (algebraMap k R) a (algebraMap k R ∘ b) l := by
  exact D.eval_polynomials (RingHom.id R) a _ l

#print axioms moving
end LinearRows
end H4.Stacks433.Eq10.Transverse
end
