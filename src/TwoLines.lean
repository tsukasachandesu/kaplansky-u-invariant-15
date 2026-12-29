import WeightedCut
import DoubleColumns
import MirrorColumns
import PairBasic

/-!
# Splitting the restricted columns over two conjugate lines
-/

noncomputable section
namespace Kap15.Line
open Section Hilbert Hilbert.Graded Polynomial Submodule
open scoped Pointwise

variable {E ι κ : Type} [Field E]

def both (ι : Type) (l : E[X]) :
    (ι ⊕ ι → E[X]) →ₗ[E] ((ι → E[X]) × (ι → E[X])) :=
  (combine ι (AlgHom.id E E[X]) l).prod (combine ι (AlgHom.id E E[X]) (-l))

theorem both_smul (ι : Type) (l p : E[X]) (v : ι ⊕ ι → E[X]) :
    both ι l (p • v) = (AlgHom.id E E[X]) p • both ι l v := by
  apply Prod.ext
  · exact combine_mul _ _ _ _
  · exact combine_mul _ _ _ _

theorem both_inj [NeZero (2 : E)] (ι : Type) {l : E[X]} (hl : l ≠ 0) :
    Function.Injective (both ι l) := by
  intro u v he
  have h (i : ι) : u (.inl i) = v (.inl i) ∧ u (.inr i) = v (.inr i) := by
    have h1 : u (.inl i) + l * u (.inr i) = v (.inl i) + l * v (.inr i) :=
      congrFun (congrArg Prod.fst he) i
    have h2 : u (.inl i) + -l * u (.inr i) = v (.inl i) + -l * v (.inr i) :=
      congrFun (congrArg Prod.snd he) i
    have hr : u (.inr i) = v (.inr i) := by
      have htwo : (2 : E[X]) ≠ 0 := by
        have h' := (map_ne_zero (C : E →+* E[X])).mpr (NeZero.ne (2 : E))
        rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two] at h'
        exact h'
      apply mul_left_cancel₀ (mul_ne_zero htwo hl)
      linear_combination h1 - h2
    exact ⟨add_right_cancel (by rw [hr] at h1;exact h1),hr⟩
  funext i
  cases i with
  | inl i => exact (h i).1
  | inr i => exact (h i).2

variable [Fintype κ]

theorem both_map {l p : E[X]} (h : l^2 = -p) (u v : κ → ι → E[X]) (n : ℕ) :
    (band (Single.coord E) (offsets κ) (doubled p u v) Finset.univ n).map (both ι l) =
      together (side l u v) (side (-l) u v) l n := by
  let f := AlgHom.id E E[X]
  let a := side l u v
  let b := side (-l) u v
  have he (j) : both ι l (doubled p u v (.inl j)) = (a j,b j) := rfl
  have he' (j) : both ι l (doubled p u v (.inr j)) = (l • a j,(-l) • b j) :=
    Prod.ext (combine_second f (p := p) h u v j)
      (combine_second f (p := p) (z := -l) (by rw [neg_sq];exact h) u v j)
  have hm := split_map f (both ι l) (both_smul ι l) (Single.coord E) _ he he' n
  have hi : (Single.coord E).map f.toLinearMap = Single.coord E :=
    Submodule.map_id _
  rw [hi] at hm
  exact hm

theorem both_size [NeZero (2 : E)] {l p : E[X]} (hl : l ≠ 0) (h : l^2 = -p)
    (u v : κ → ι → E[X]) (n : ℕ) :
    countCols (Single.coord E) (offsets κ) (doubled p u v) Finset.univ n =
      dim (together (side l u v) (side (-l) u v) l n) := by
  rw [←both_map h]
  exact (dim_map _ (both_inj ι hl)).symm

end Kap15.Line
#print axioms Kap15.Line.both_size
