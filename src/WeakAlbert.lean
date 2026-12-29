import AlbertSix

/-!
# The six-dimensional residual form is isotropic over the second auxiliary field
-/

namespace Kap15
open CliffordAlgebra Index PfTenKNWittBaseChange PfTenKNEvenCliffordBaseChange
open scoped TensorProduct

variable {K E : Type} [Field K] [Field E]

theorem Nine.SplitsTwo.map [NeZero (2 : K)] {n : ℕ} {a : Fin (n+5) → K} {c : Fin (n+1) → K}
    (h : Nine.SplitsTwo a c) (p : K →+* E) :
    Nine.SplitsTwo (m := n) (fun i => p (a i)) (fun i => p (c i)) := by
  letI : Algebra K E := p.toAlgebra
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := h
  exact ⟨(baseChangeDiagonal (E := E) a).symm.trans
    ((baseChangeIsometry (E := E) e).trans
      (planeBase (planeBase (baseChangeDiagonal (E := E) c))))⟩

theorem four_block_bound {B D : Type} [Ring B] [Ring D] [Algebra K B] [Algebra K D]
    [Nontrivial D] [NoZeroDivisors D] [Module.Finite K B]
    (hrD : Module.finrank K D = 16) (hrB : Module.finrank K B = 256)
    (f : TwoMat (TwoMat D) →ₐ[K] B) : IndexBound K 2 B := by
  have : Module.Finite K D := Module.finite_of_finrank_pos (by rw [hrD]; decide)
  have : Nontrivial B := Module.nontrivial_of_finrank_pos (R := K) (by rw [hrB]; decide)
  letI : IsDomain D := NoZeroDivisors.to_isDomain _
  letI : DivisionRing D := divisionRingOfFiniteDimensional K D
  have hin : Function.Injective f := f.toRingHom.injective
  have he : Module.finrank K (TwoMat (TwoMat D)) = Module.finrank K B := by
    rw [Module.finrank_matrix, Module.finrank_matrix, Fintype.card_fin, hrD, hrB]
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) he).mp hin
  exact .equiv (AlgEquiv.ofBijective f ⟨hin, hsurj⟩).symm
    (.matrix (.matrix (.division (le_refl 2) hrD)))

namespace Nine

theorem six_bound [NeZero (2 : K)] [Invertible (2 : K)] {a : Fin 9 → K}
    {b : Fin 10 → K} {d : Fin 6 → K} (ha : ∀ i, a i ≠ 0)
    (hd : ∀ i, d i ≠ 0) (hs : IsSquare (-(∏ i, b i)))
    (he : SplitsTwo (m := 5) b d) (f : even (Diag b) →ₐ[K] NineAlg a)
    (han : Aniso d) : IndexBound K 2 (NineAlg a) := by
  have H := Six.division_six hd (signed_residual he hs) han
  have hrD : Module.finrank K (Six.Bi d) = 16 := Kaplansky.biquaternion_finrank K _ _ _ _
  have : Nontrivial (Six.Bi d) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hrD]; decide)
  obtain ⟨e⟩ := he
  let g := (evenEquivOfIsometry e).trans (diagonalTwoPlanes (m := 5) d (hd 0))
  let h : TwoMat (TwoMat (Six.Bi d)) →ₐ[K] TwoMat (TwoMat (even (Diag d))) :=
    (Six.biEven hd).mapMatrix.mapMatrix
  obtain ⟨hf, hr, _⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  exact four_block_bound hrD hr (f.comp (g.symm.toAlgHom.comp h))

theorem TenData.six_isotropic [NeZero (2 : K)] {a : Fin 9 → K} {b : Fin 10 → K}
    (ht : TenData a b) (ha : ∀ i, a i ≠ 0) {p : K →+* E}
    (hl : ExactExponent 1 (fun i => p (a i))) {d : Fin 6 → E} (hd : ∀ i, d i ≠ 0)
    (he : SplitsTwo (m := 5) (fun i => p (b i)) d) : ¬ Aniso d := by
  haveI : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) p.injective
  letI : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨_, hs, _, f, _⟩ := ht
  have hs' : IsSquare (-(∏ i, p (b i))) := by
    obtain ⟨x, hx⟩ := hs
    refine ⟨p x, ?_⟩
    simpa only [map_neg, map_prod, map_mul] using congrArg p hx
  intro han
  exact hl.2 (six_bound (fun i => (map_ne_zero p).mpr (ha i)) hd hs' he
    (extendComponent f p) han)

end Nine
end Kap15
