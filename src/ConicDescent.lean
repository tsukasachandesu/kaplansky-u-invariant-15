import CutDegree
import LineCompare
import WeakAlgebra

/-! Descent with a one-dimensional loss. The only geometric input to this
lemma is equality of the two Hilbert polynomials in the first variable. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F K T E R : Type} [Field F] [CharZero F] [Field K] [Field T] [Field E] [CommRing R]
    [Algebra F K] [Algebra F T] [Algebra K T] [IsScalarTower F K T]
    [Algebra E R]
    {X : Submodule F K} {V U : Submodule F T} {D B : Submodule E R}
    {k d l n : ℕ} {a : Fin n → F} {b : Fin l → E} {x : Fin n → T} {z : Fin l → R}

set_option maxHeartbeats 1200000 in
theorem conic_descent
    (h : GrowthParity (k+1) a) (h' : WeakParity (k+1) b)
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead (d+1) (growth X) 2)
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V)
    (hw1 : 1 ≤ space F x) (hu : U.FG)
    (ha : (∑ i, algebraMap F T (a i) * x i ^ 2) = 0)
    (hb : (∑ i, algebraMap E R (b i) * z i ^ 2) = 0)
    (hD : D.FG) (hB : B.FG)
    (he : ∀ j, ∀ᶠ i in atTop, cutSeq V (space F x) U d i j =
      2 * dim (D^(i+d) * ((span E (Set.range z))^j * B)) -
        sectionDim (extend K (space F x)) (extend K U) j)
    (hd : TailDeg (k+1) (sectionDim (extend K (space F x)) (extend K U))) :
    EvenSection k (sectionDim (extend K (space F x)) (extend K U)) := by
  by_cases h₀ : extend K U = ⊥
  · apply EvenSection.zero_tail
    rw [h₀]
    apply Eventually.of_forall
    intro n
    unfold sectionDim dim
    rw [Submodule.mul_bot,finrank_bot]
    rfl
  have hv : V.FG := hV ▸ hX.map _
  have hw := space_fg (F := F) x
  obtain ⟨_,hp⟩ := uniform_algebra hv hw hu
  obtain ⟨_,hq⟩ := uniform_algebra hD (fg_span (Set.finite_range z)) hB
  have hh := hp.line_compare (f := sectionDim (extend K (space F x)) (extend K U)) hq d he
  obtain ⟨i,hi,hc,heq⟩ := ((cut_degree hX h1 hg hx hV hw hw1 hu h₀ hd).and
    ((Grid.parity_cuts h hv hu ha d).and hh)).exists
  let f := sectionDim (extend K (space F x)) (extend K U)
  let g := cutSeq V (space F x) U d i
  let A := D^(i+d) * B
  let r := fun j : ℕ => dim ((span E (Set.range z))^j * A)
  have he' : ∀ᶠ j in atTop, g j = 2 * r j - f j := by
    filter_upwards [heq] with j hj
    unfold r A
    rw [mul_left_comm]
    exact hj
  have hlow := degree_line hi (hd.mono (by omega)) he'
  have hr : WeakSection (k+1) r := h'.algebra R z hb A ((hD.pow _).mul hB) hlow
  exact (cancel_line (hc hi) hr he').lower hd (by omega)

#print axioms conic_descent
end Kap15.Hilbert
end
