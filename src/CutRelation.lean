import CurveSections
import Dilation
import PowerGrowth
import LineOpen

/-!
# A homogeneous relation in four directions

Third differences eventually vanish. Thus the cubic array of products
has a nontrivial relation when the side is sufficiently large. The same
array is linearly independent as a family of functions of four scalars.
-/

namespace Kap15.Hilbert.Cut
open Module Submodule Filter Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {V : Submodule F L} {k : ℕ}

abbrev Box (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1)
abbrev order (k : ℕ) := k+(k+k)

def part {S : Type} [CommRing S] (a b : S) (i : Fin (k+1)) :=
  b ^ i.val * a ^ (k - i.val)

def term {S : Type} [CommRing S] (u : Fin 4 → S) (i : Box k) :=
  part (u 0) (u 1) i.1 * (part (u 0) (u 2) i.2.1 * part (u 0) (u 3) i.2.2)

theorem small (hg : TailDeg 3 (growth V)) :
    ∃ k : ℕ, finrank F (V^(order k) : Submodule F L) < (k+1)*((k+1)*(k+1)) := by
  let f : Seq := fun i => growth V (3*i)
  have h : Lead 3 f 0 := by
    simpa only [mul_zero] using! (tail_iff.mp hg).stride (show 0 < 3 by decide)
  let p : Seq := fun i => ((i:ℤ)+1)^3
  have hp : ∀ᶠ i in atTop, 0 < diff (diff (diff (p-f))) i := by
    filter_upwards [h] with i hi
    change diff (diff (diff f)) i = 0 at hi
    rw [map_sub,map_sub,map_sub,Pi.sub_apply,hi,sub_zero]
    simp only [p,diff_apply,Nat.cast_add,Nat.cast_one]
    nlinarith
  obtain ⟨k,hk⟩ := (diff_pos (diff_pos (diff_pos hp))).exists
  refine ⟨k,?_⟩
  change 0 < ((k:ℤ)+1)^3 - growth V (3*k) at hk
  have he := sub_pos.mp hk
  rw [show 3*k = order k by unfold order;omega] at he
  unfold growth dim at he
  rw [←mul_assoc,←pow_two,←pow_succ]
  exact_mod_cast he

theorem part_mem {a b : L} (ha : a ∈ V) (hb : b ∈ V) (i : Fin (k+1)) :
    part a b i ∈ V^k := by
  have h := Curve.pow_product (V.pow_mem_pow hb i.val) (V.pow_mem_pow ha (k-i.val))
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
  exact h

theorem term_mem {u : Fin 4 → L} (hu : ∀ i, u i ∈ V) (i : Box k) :
    term u i ∈ V^(order k) :=
  Curve.pow_product (part_mem (hu 0) (hu 1) i.1)
    (Curve.pow_product (part_mem (hu 0) (hu 2) i.2.1) (part_mem (hu 0) (hu 3) i.2.2))

theorem relation (hv : V.FG) (hg : TailDeg 3 (growth V)) {u : Fin 4 → L}
    (hu : ∀ i, u i ∈ V) :
    ∃ (k : ℕ) (p : Box k → F), (∑ i, p i • term u i) = 0 ∧ ¬∀ i, p i = 0 := by
  obtain ⟨k,hk⟩ := small hg
  let w : Box k → (V^(order k) : Submodule F L) := fun i => ⟨term u i,term_mem hu i⟩
  have : FiniteDimensional F (V^(order k) : Submodule F L) := Module.Finite.of_fg (hv.pow _)
  have hn : ¬LinearIndependent F w := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Box,Fintype.card_prod,Fintype.card_fin] at hh
    exact (not_le_of_gt hk) hh
  rw [Fintype.linearIndependent_iff] at hn
  obtain ⟨p,hp⟩ := not_forall.mp hn
  obtain ⟨he,h₀⟩ := _root_.not_imp.mp hp
  refine ⟨k,p,?_,h₀⟩
  simpa only [map_sum,map_smul,map_zero] using! congrArg (V^order k : Submodule F L).subtype he

theorem nonzero [Infinite F] {p : Box k → F} (hp : ¬∀ i, p i = 0) :
    ∃ u : Fin 4 → F, (∑ i, p i * term u i) ≠ 0 := by
  by_contra! h
  apply hp
  have he (a b c : F) :
      ∑ i : Box k, p i * (a ^ i.1.val * (b ^ i.2.1.val * c ^ i.2.2.val)) = 0 := by
    simpa [term,part] using h ![1,a,b,c]
  have hh (b c : F) (i : Fin (k+1)) :
      ∑ j : Fin (k+1) × Fin (k+1), p (i,j) * (b ^ j.1.val * c ^ j.2.val) = 0 := by
    refine Curve.coeff_unique (fun l => ∑ j : Fin (k+1) × Fin (k+1),
      p (l,j) * (b ^ j.1.val * c ^ j.2.val)) ?_ i
    intro a
    rw [← he a b c,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rintro ⟨i,j⟩
  exact Curve.two_coeff_unique (fun l => p (i,l)) (fun b c => hh b c i) j

variable {R : Type} [AddCommGroup R] [Module F R]

theorem generic [Infinite F] (f : R →ₗ[F] (Fin 4 → F)) (hf : Function.Surjective f)
    {p : Box k → F} (hp : ¬∀ i, p i = 0) :
    ∀ᶠ v in general F R, (∑ i, p i * term (f v) i) ≠ 0 := by
  apply general_event
  · obtain ⟨u,hu⟩ := nonzero hp
    obtain ⟨v,rfl⟩ := hf u
    exact ⟨v,hu⟩
  intro x hx y
  let w := fun i => Polynomial.C (f x i) + Polynomial.X * Polynomial.C (f y i)
  let q := ∑ i, Polynomial.C (p i) * term w i
  have he (t : F) : q.eval t = ∑ i, p i * term (f (x + t • y)) i := by
    simp only [q,term,part,w,Polynomial.eval_finsetSum,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,map_add,map_smul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
  have h₀ : q.eval 0 ≠ 0 := by simpa only [he,zero_smul,add_zero] using hx
  filter_upwards [avoid_zero h₀] with t ht
  rw [he] at ht
  exact ht

end Kap15.Hilbert.Cut
