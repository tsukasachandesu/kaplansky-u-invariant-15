import MotionBefore

/-! A moving chart can come after any earlier motions with polynomial coefficients. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial
variable {F P A σ τ ι κ : Type} [CommRing F] [CommRing P] [CommRing A]
    [Algebra F P] [Algebra F A] [Algebra P A] [IsScalarTower F P A]
    [Fintype σ] [DecidableEq σ] (a : σ → F) (u e : τ → σ → F)
    (t : τ → σ → P) (l : List τ) (k : τ)

theorem tower_vec (F P A : Type) [CommRing F] [CommRing P] [CommRing A]
    [Algebra F P] [Algebra F A] [Algebra P A] [IsScalarTower F P A] (v : σ → F) :
    algebraMap P A ∘ (algebraMap F P ∘ v) = algebraMap F A ∘ v :=
  funext fun i => (IsScalarTower.algebraMap_apply F P A (v i)).symm

theorem tower_diag (P A : Type) [CommRing P] [CommRing A]
    [Algebra F P] [Algebra F A] [Algebra P A] [IsScalarTower F P A] :
    diagonal (algebraMap F P ∘ a) A = diagonal a A := by
  unfold diagonal
  simp only [Function.comp_apply,← IsScalarTower.algebraMap_apply F P A]

theorem tower_move (P : Type) [CommRing P] [Algebra F P] [Algebra P A] [IsScalarTower F P A]
    (x : σ → A) :
    moved (algebraMap F P ∘ a) (algebraMap F P ∘ u k) (algebraMap F P ∘ e k) x =
      moved a (u k) (e k) x := by
  unfold moved
  rw [tower_diag a P,tower_vec,tower_vec]

def afterChart (x : σ → A) : σ → MvPolynomial σ A :=
  turn a u e (fun j => C ∘ (algebraMap P A ∘ t j)) l (moved a (u k) (e k) x)

theorem after_entry (x : σ → A) (p : MvPolynomial σ F) :
    aeval (moved a (u k) (e k) x) (before a u e t l p) =
      aeval (afterChart a u e t l k x) p := by
  rw [before_aeval]
  rfl

variable [Fintype ι] [Fintype κ]

theorem after_clear {x : σ → A} (hx : diagonal a A x = 0)
    {h : A} (hh : SplitMul P h) {d : κ → ℕ}
    (g : κ → ι → MvPolynomial σ F) (hg : ∀ j i, (g j i).IsHomogeneous (d j))
    (b : ι → MvPolynomial σ A) (v : κ → MvPolynomial σ A)
    (he : ∀ i, C h * b i = ∑ j, aeval (afterChart a u e t l k x) (g j i) * v j) :
    ∃ (N : ℕ) (s : κ → MvPolynomial σ A), ∀ i, C (coord a (u k) x) ^ N * b i =
      ∑ j, aeval (afterChart a u e t l k x) (g j i) * s j := by
  let p := algebraMap F P
  have hq : diagonal (p ∘ a) A x = 0 := by rw [tower_diag a P,hx]
  have hc : coord (p ∘ a) (p ∘ u k) x = coord a (u k) x := by
    unfold coord
    rw [tower_diag a P,tower_vec]
  have hm : moved (p ∘ a) (p ∘ u k) (p ∘ e k) x = moved a (u k) (e k) x := tower_move a u e k P x
  have hcut := clear_chart (p ∘ a) (p ∘ u k) (p ∘ e k) hq hh
    (fun j i => before a u e t l (g j i))
    (d := d) (fun j i => before_hom a u e t l (hg j i)) b v
  simp only [hc,hm,after_entry] at hcut
  exact hcut he

#print axioms after_clear
end Kap15.Moving
end

