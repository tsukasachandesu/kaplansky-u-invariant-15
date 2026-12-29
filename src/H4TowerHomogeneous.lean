import H4TowerResolution

/-! # アフィン座標環上の任意の部分加群を斉次化して分解する -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}


theorem form_raise (hq : Pure 2 q) (fx : Form w n x) (d : ℕ) :
    Form w (d+n) (xi q 0 ^ d • x) := by
  induction d with
  | zero => simpa using fx
  | succ d ih =>
    have h₀ : Hom 1 (xi q 0) := hom_of_poly (pure_nat (isHomogeneous_X K 0))
    rw [pow_succ',mul_smul,show ((d+1:ℕ):ℤ) + n = 1+(d+n) by omega]
    exact ih.smul h₀ hq

theorem homogeneous_lift [Fintype I] (hq : Pure 2 q)
    (w : I → ℕ) (v : I → R q) :
    ∃ (d : ℕ) (y : I → A q), Form w d y ∧ atOne q I y = v := by
  obtain ⟨x,rfl⟩ := atOne_surj q I v
  obtain ⟨d,e⟩ := cut_sum w x
  refine ⟨d,∑ i ∈ Finset.range (d+1), xi q 0 ^ (d-i) • cut w i x,?_,?_⟩
  · apply form_iff.mpr
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := form_raise hq (form_cut w i x) (d-i)
    rw [Finset.mem_range] at hi
    rw [show ((d-i:ℕ):ℤ)+i = d by omega] at h
    exact form_iff.mp h
  · simp only [map_sum,map_smulₛₗ,map_pow,specialize_xi_zero,one_pow,one_smul]
    rw [←map_sum,e]

theorem lift_module [Fintype I] (hq : Pure 2 q) (w : I → ℕ)
    (M : Submodule (R q) (I → R q)) :
    ∃ N : Submodule (A q) (I → A q), Graded w N ∧ N.map (atOne q I) = M := by
  have : IsNoetherianRing (A q) := IsNoetherianRing.of_finite (P K) _
  let s := {x : I → A q | atOne q I x ∈ M ∧ ∃ d : ℕ, Form w d x}
  obtain ⟨J,inst,g,mem,r,_⟩ := minimal_family (R:=A q) s
  choose u hg using fun j => (mem j).2
  refine ⟨Submodule.span (A q) s,?_,?_⟩
  · rw [← r]
    rintro k _ ⟨x,rfl⟩
    exact ⟨_,(cut_map hq hg x k).symm⟩
  · rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.1
    · intro v hv
      obtain ⟨d,y,hy,rfl⟩ := homogeneous_lift hq w v
      exact Submodule.subset_span ⟨y,⟨hv,d,hy⟩,rfl⟩

theorem resolve [Fintype I] [Infinite K] (split : Splits q) (hq : Pure 2 q)
    (M : Submodule (R q) (I → R q)) : Resolved M := by
  obtain ⟨N,gr,rfl⟩ := lift_module hq 0 M
  exact resolve_graded split hq gr

theorem resolve_diagonal {F : Type} [Field F] [CharZero F] {r : ℕ} (hr : 5 ≤ r)
    {z : F} (hz : z ≠ 0) {t : Fin r → F} (ht : ∀ i, t i ≠ 0)
    {s : F} (hs : s ≠ 0) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    [Fintype I] :
    let L := Rational F r
    let p := diag (Fin.cons (α:=fun _ => L)
      (algebraMap F L s * diagonalValue z t) (algebraMap F L ∘ b))
    ∀ M : Submodule (R p) (I → R p), Resolved M :=
  fun M => resolve (splits_diagonal hr hz ht hs hb) (diag_pure _) M

#print axioms homogeneous_lift
#print axioms resolve_diagonal
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
