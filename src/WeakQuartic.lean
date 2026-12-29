import WeakAlbert

/-!
# The exact residual dimensions in §8

A fourth split hyperbolic plane would give sixteen diagonal matrix units,
which is incompatible with the rank lower bound on the auxiliary field.
-/

namespace Kap15
open Index CliffordAlgebra PfTenKNEvenCliffordBaseChange

variable {K A B : Type} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

theorem IndexBound.not_four_blocks [Nontrivial B] (hb : IndexBound K 1 B)
    (hd : Module.finrank K B = 256) (f : TwoMat (TwoMat (TwoMat (TwoMat A))) →ₐ[K] B) :
    False := by
  let e := ((Matrix.compAlgEquiv (Fin 2) (Fin 2) (TwoMat (TwoMat A)) K).trans
    (Matrix.compAlgEquiv (Fin 2 × Fin 2) (Fin 2) (TwoMat A) K)).trans
      (Matrix.compAlgEquiv ((Fin 2 × Fin 2) × Fin 2) (Fin 2) A K)
  have hu := hb.block_size (r := 4) hd (f.comp e.symm.toAlgHom)
  norm_num at hu

namespace Nine

theorem no_four [NeZero (2 : K)] [Invertible (2 : K)]
    {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0) (hl : ExactExponent 1 a)
    {m : ℕ} {d : Fin (m+3) → K} (hd : ∀ i, d i ≠ 0)
    (f : TwoMat (TwoMat (TwoMat (even (Diag d)))) →ₐ[K] NineAlg a) :
    Aniso d := by
  by_contra hk
  unfold Aniso at hk
  push Not at hk
  obtain ⟨x, hx, hx0⟩ := hk
  obtain ⟨c, hc, ⟨e⟩⟩ := split_diagonal hd ⟨x, hx0, hx⟩
  let u := (evenEquivOfIsometry e).trans (diagonalPlane c (hc 0))
  let g : TwoMat (TwoMat (TwoMat (TwoMat (even (Diag c))))) →ₐ[K] NineAlg a :=
    f.comp u.symm.toAlgHom.mapMatrix.mapMatrix.mapMatrix
  have hr := (cliffordEven_finrank_and_center (n := 4) a ha).2.1
  have : Nontrivial (NineAlg a) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; decide)
  exact hl.1.not_four_blocks hr g

theorem three_anisotropic [NeZero (2 : K)] {a : Fin 9 → K}
    (ha : ∀ i, a i ≠ 0) (hl : ExactExponent 1 a)
    {c : Fin 3 → K} (hc : ∀ i, c i ≠ 0) (he : SplitsThree (m := 2) a c) :
    Aniso c := by
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := he
  let g := (evenEquivOfIsometry e).trans (diagonalThreePlanes (m := 2) c (hc 0))
  exact no_four (m := 0) ha hl hc g.symm.toAlgHom

variable {E : Type} [Field E]

theorem TenData.quartic [NeZero (2 : K)] {a : Fin 9 → K} {b : Fin 10 → K}
    (ht : TenData a b) (ha : ∀ i, a i ≠ 0) {p : K →+* E}
    (hl : ExactExponent 1 (fun i => p (a i))) {d : Fin 6 → E} (hd : ∀ i, d i ≠ 0)
    (he : SplitsTwo (m := 5) (fun i => p (b i)) d) :
    ∃ t : Fin 4 → E, Aniso t ∧ SplitsOne (n := 3) d t ∧
      SplitsThree (m := 3) (fun i => p (b i)) t := by
  haveI : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) p.injective
  letI : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  have hi := ht.six_isotropic ha hl hd he
  unfold Aniso at hi
  push Not at hi
  obtain ⟨x, hx, hx0⟩ := hi
  obtain ⟨t, ht', ⟨e⟩⟩ := split_diagonal (m := 3) hd ⟨x, hx0, hx⟩
  obtain ⟨e'⟩ := he
  let idH := QuadraticMap.IsometryEquiv.refl (PfTenKNWittSplitting.hyperbolicPlane E)
  let u := e'.trans ((e.prod idH).prod idH)
  refine ⟨t, ?_, ⟨e⟩, ⟨u⟩⟩
  obtain ⟨_, _, _, f, _⟩ := ht
  let g := (evenEquivOfIsometry u).trans (diagonalThreePlanes (m := 3) t (ht' 0))
  exact no_four (m := 1) (fun i => (map_ne_zero p).mpr (ha i)) hl ht'
    ((extendComponent f p).comp g.symm.toAlgHom)

structure Auxiliary {K : Type} [Field K] (a : Fin 9 → K) (b : Fin 10 → K) where
  E : Type
  M : Type
  [fieldE : Field E]
  [fieldM : Field M]
  p : K →+* E
  r : E →+* M
  d : Fin 6 → E
  c : Fin 3 → M
  t : Fin 4 → M
  first : ChartPath K E p [10,8]
  second : ChartPath E M r [9,7,5]
  d_ne : ∀ i, d i ≠ 0
  c_aniso : Aniso c
  t_aniso : Aniso t
  six : SplitsTwo (m := 5) (fun i => p (b i)) d
  three : SplitsThree (m := 2) (fun i => r (p (a i))) c
  four : SplitsThree (m := 3) (fun i => r (p (b i))) t
  six_to_four : SplitsOne (n := 3) (fun i => r (d i)) t
  four_index : ExactExponent 2 (fun i => p (a i))
  two_index : ExactExponent 1 (fun i => r (p (a i)))

theorem TenData.auxiliary [NeZero (2 : K)] {a : Fin 9 → K} {b : Fin 10 → K}
    (ht : TenData a b) (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (NineAlg a)) :
    Nonempty (Auxiliary a b) := by
  obtain ⟨E, M, ie, im, p, r, d, c, hp, hr, hd', hc, he, hs, h4, h2⟩ := ht.towers ha hd
  have := hp.neTwo
  have := hr.neTwo
  have h3 := three_anisotropic (fun i => (map_ne_zero (r.comp p)).mpr (ha i)) h2 hc hs
  obtain ⟨t, htan, hst, he'⟩ := ht.quartic ha (p := r.comp p) h2
    (fun i => (map_ne_zero r).mpr (hd' i)) (he.map r)
  exact ⟨{ E := E, M := M, p := p, r := r, d := d, c := c, t := t,
           first := hp, second := hr, d_ne := hd', c_aniso := h3, t_aniso := htan,
           six := he, three := hs, four := he', six_to_four := hst, four_index := h4,
           two_index := h2 }⟩

end Nine
end Kap15
