import Mathlib

/-! Detecting algebraic independence by a single specialization.
The fraction induction extends Subform.frac_transfer (ProjectiveLift)
to two different target fields. -/

namespace Kap15.Place
open MvPolynomial
variable {F E σ : Type} [Field F] [Field E] [Algebra F E]

private theorem frac_pair {A : Type} [CommRing A] {L T : Type} [Field L] [Field T]
    (i : A →+* L) (g : A →+* T) (f : MvPolynomial σ F →+* L) (e : MvPolynomial σ F →+* T)
    (hc : ∀ c : F, ∃ t : A, f (C c) = i t ∧ e (C c) = g t)
    (hx : ∀ l, ∃ a b, i b ≠ 0 ∧ g b ≠ 0 ∧
      f (X l) = i a / i b ∧ e (X l) = g a / g b) (z : MvPolynomial σ F) :
    ∃ a b, i b ≠ 0 ∧ g b ≠ 0 ∧ f z = i a / i b ∧ e z = g a / g b := by
  induction z using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨t,h,h'⟩ := hc c
    exact ⟨t,1,by simp,by simp,by simpa using h,by simpa using h'⟩
  | add v w hv hw =>
    obtain ⟨a,b,hb,hb',h,h'⟩ := hv
    obtain ⟨c,d,hd,hd',k,k'⟩ := hw
    refine ⟨a*d+b*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
      by rw [map_mul]; exact mul_ne_zero hb' hd',?_,?_⟩
    · simp only [map_add,map_mul,h,k]
      rw [div_add_div _ _ hb hd]
    · simp only [map_add,map_mul,h',k']
      rw [div_add_div _ _ hb' hd']
  | mul_X v l hv =>
    obtain ⟨a,b,hb,hb',h,h'⟩ := hv
    obtain ⟨c,d,hd,hd',k,k'⟩ := hx l
    refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
      by rw [map_mul]; exact mul_ne_zero hb' hd',?_,?_⟩
    · simp only [map_mul,h,k,div_mul_div_comm]
    · simp only [map_mul,h',k',div_mul_div_comm]

theorem fraction_independent {A L T : Type} [CommRing A] [Field L] [Field T]
    [Algebra F L] [Algebra F T] (i : A →+* L) (hi : Function.Injective i)
    (g : A →+* T) (hc : ∀ c : F, ∃ a : A, algebraMap F L c = i a ∧ algebraMap F T c = g a)
    (a : σ → A) {b : A} (hb : g b ≠ 0) {z : σ → T}
    (hz : Function.Injective (aeval (R := F) z)) (ha : ∀ j, g (a j) = g b * z j) :
    Function.Injective (aeval (R := F) (fun j => i (a j) / i b)) := by
  have hn : i b ≠ 0 := fun h => hb ((map_eq_zero_iff _ hi).mp h ▸ map_zero g)
  let f := aeval (R := F) (fun j => i (a j) / i b)
  let e := aeval (R := F) z
  have h₁ (c : F) : ∃ u, f (C c) = i u ∧ e (C c) = g u := by
    simpa only [f,e,aeval_C] using hc c
  have h₂ (j : σ) : ∃ u v, i v ≠ 0 ∧ g v ≠ 0 ∧
      f (X j) = i u / i v ∧ e (X j) = g u / g v := by
    refine ⟨a j,b,hn,hb,aeval_X _ _,?_⟩
    rw [show e (X j) = z j from aeval_X _ _,ha,mul_div_cancel_left₀ _ hb]
  apply (injective_iff_map_eq_zero f).mpr
  intro P hp
  obtain ⟨u,v,hv,hv',he,he'⟩ := frac_pair i g f.toRingHom e.toRingHom h₁ h₂ P
  change f P = i u / i v at he
  have hu : u = 0 := (map_eq_zero_iff _ hi).mp ((div_eq_zero_iff.mp
    (he.symm.trans hp)).resolve_right hv)
  apply hz
  change e P = e 0
  rw [map_zero, show e P = g u / g v from he',hu,map_zero,zero_div]

end Kap15.Place
