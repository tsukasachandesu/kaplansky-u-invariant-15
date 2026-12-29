import BlockBound
import WeakStep

/-!
# Two auxiliary towers for the nine against ten case

Index bounds 4 and 2 are attained exactly in the sense that doubling the
respective lower bound is impossible.
-/

namespace Kap15.Nine
open scoped TensorProduct
open CliffordAlgebra PfTenKNEvenCliffordBaseChange Index

variable {K E : Type} [Field K] [Field E]

noncomputable def extendComponent [NeZero (2 : K)] {m n : ℕ}
    {b : Fin m → K} {a : Fin n → K} (f : even (Diag b) →ₐ[K] even (Diag a))
    (p : K →+* E) : even (Diag (fun i => p (b i))) →ₐ[E] even (Diag (fun i => p (a i))) := by
  letI : Algebra K E := p.toAlgebra
  let f' : E ⊗[K] even (Diag b) →ₐ[E] E ⊗[K] even (Diag a) :=
    Algebra.TensorProduct.map (AlgHom.id E E) f
  exact (cliffordEvenBaseChange (E := E) a).symm.toAlgHom.comp
    (f'.comp (cliffordEvenBaseChange (E := E) b).toAlgHom)

def SplitsTwo {m : ℕ} (a : Fin (m+5) → K) (c : Fin (m+1) → K) : Prop :=
  Nonempty ((Diag a).IsometryEquiv (addPlane (addPlane (Diag c))))

theorem two_steps [NeZero (2 : K)] {m : ℕ} (b : Fin (m+5) → K) (hb : ∀ i, b i ≠ 0) :
    ∃ (F : Type) (_ : Field F) (p : K →+* F) (d : Fin (m+1) → F),
      ChartPath K F p [m+5,m+3] ∧ (∀ i, d i ≠ 0) ∧
      SplitsTwo (m := m) (fun i => p (b i)) d := by
  obtain ⟨E₁, _, p, c, hp, hc, ep⟩ := chart_exists (m := m+2) b hb
  have := hp.neTwo
  obtain ⟨E₂, i₂, r, d, hr, hd, er⟩ := chart_exists (m := m) c hc
  obtain ⟨e⟩ := ep.map r
  obtain ⟨f⟩ := er
  exact ⟨E₂, i₂, r.comp p, d, hp.trans hr, hd,
    ⟨e.trans (f.prod (QuadraticMap.IsometryEquiv.refl _))⟩⟩

def ExactExponent (h : ℕ) (a : Fin 9 → K) : Prop :=
  IndexBound K h (NineAlg a) ∧ ¬ IndexBound K (h+1) (NineAlg a)

theorem index_four [NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (NineAlg a)) {b : Fin 10 → K} (hst : TenData a b)
    {p : K →+* E} (path : ChartPath K E p [10,8])
    {d : Fin 6 → E} (hdn : ∀ i, d i ≠ 0)
    (he : SplitsTwo (m := 5) (fun i => p (b i)) d) :
    ExactExponent 2 (fun i => p (a i)) := by
  have := path.neTwo
  letI : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨hf, hr, _⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  have : Nontrivial (NineAlg a) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; decide)
  refine ⟨path.bound (n := 4) a ha (.division (le_refl 4) hr), ?_⟩
  intro hbad
  have hrE := (cliffordEven_finrank_and_center (n := 4) (fun i => p (a i))
    (fun i => (map_ne_zero p).mpr (ha i))).2.1
  have : Nontrivial (NineAlg (fun i => p (a i))) :=
    Module.nontrivial_of_finrank_pos (R := E) (by rw [hrE]; decide)
  obtain ⟨_, _, _, f, _⟩ := hst
  obtain ⟨e⟩ := he
  let g := (evenEquivOfIsometry e).trans (diagonalTwoPlanes (m := 5) d (hdn 0))
  exact hbad.at_most_two hrE ((extendComponent f p).comp g.symm.toAlgHom)

theorem index_two [NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hi : IndexBound K 2 (NineAlg a)) {p : K →+* E} (path : ChartPath K E p [9,7,5])
    {c : Fin 3 → E} (hc : ∀ i, c i ≠ 0)
    (he : SplitsThree (m := 2) (fun i => p (a i)) c) :
    ExactExponent 1 (fun i => p (a i)) := by
  have := path.neTwo
  letI : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  refine ⟨path.bound (n := 4) a ha hi, ?_⟩
  intro hbad
  have hrE := (cliffordEven_finrank_and_center (n := 4) (fun i => p (a i))
    (fun i => (map_ne_zero p).mpr (ha i))).2.1
  have : Nontrivial (NineAlg (fun i => p (a i))) :=
    Module.nontrivial_of_finrank_pos (R := E) (by rw [hrE]; decide)
  obtain ⟨e⟩ := he
  let g := (evenEquivOfIsometry e).trans (diagonalThreePlanes (m := 2) c (hc 0))
  exact hbad.at_most_one hrE g.symm.toAlgHom

theorem TenData.towers [NeZero (2 : K)] {a : Fin 9 → K} {b : Fin 10 → K}
    (ht : TenData a b) (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (NineAlg a)) :
    ∃ (E M : Type) (_ : Field E) (_ : Field M) (p : K →+* E) (r : E →+* M)
      (d : Fin 6 → E) (c : Fin 3 → M), ChartPath K E p [10,8] ∧
        ChartPath E M r [9,7,5] ∧ (∀ i, d i ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
        SplitsTwo (m := 5) (fun i => p (b i)) d ∧
        SplitsThree (m := 2) (fun i => r (p (a i))) c ∧
        ExactExponent 2 (fun i => p (a i)) ∧ ExactExponent 1 (fun i => r (p (a i))) := by
  obtain ⟨E, ie, p, d, hp, hd', he⟩ :=
    two_steps (m := 5) b (anisotropic_coeff_ne_zero b ht.1)
  have h4 := index_four ha hd ht hp hd' he
  have := hp.neTwo
  have ha' : ∀ i, p (a i) ≠ 0 := fun i => (map_ne_zero p).mpr (ha i)
  obtain ⟨M, im, r, c, hr, hc, hs⟩ := three_steps (m := 2) (fun i => p (a i)) ha'
  exact ⟨E, M, ie, im, p, r, d, c, hp, hr, hd', hc, he, hs, h4,
    index_two ha' h4.1 hr hc hs⟩

end Kap15.Nine
