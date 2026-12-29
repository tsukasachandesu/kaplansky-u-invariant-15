import ChartBase
import RightIdeal
import NoPlane

/-!
# Splitting an old square class throughout a later tower

At a division stage, adjoining one square root leaves the index at
least 64. Any later tower whose dimensions preserve this bound can
be formed over that quadratic extension before taking the new charts.
-/

namespace Kap15
open Module Index
open scoped TensorProduct

variable {F L : Type} [Field F] [Field L] [NeZero (2 : F)]
    {a : Fin 15 → F} {p : F →+* L} {ds : List ℕ}

theorem no_plane_index (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a)) :
    NoPlane a := by
  intro x y li hx hy hxy
  obtain ⟨W,hW,hs⟩ := ResidueIndex.quarter_ideal ha li hx hy hxy
  have : Module.Finite F W := Module.finite_of_finrank_pos (by rw [hW];decide)
  let ρ := ActionRank.restrict (Algebra.lmul F (EvenAlg a)) W (fun c z hz => hs c z hz)
  have hr : finrank F (EvenAlg a) = 16384 :=
    (cliffordEven_finrank_and_center (n := 7) a ha).2.1
  have := Hilbert.index_six_rank hi hr ρ
  omega

set_option maxHeartbeats 850000 in
theorem root_at_division (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a)) (d : F) :
    ∃ (E : Type) (_ : Field E) (j : F →+* E) (t : E),
      t^2 = j d ∧ IndexBound E 6 (EvenAlg (fun i => j (a i))) := by
  by_cases hs : ∀ r : F, r^2 ≠ d + 0*r
  · have : Fact (∀ r : F, r^2 ≠ d + 0*r) := ⟨hs⟩
    let E := QuadraticAlgebra F d 0
    let D := EvenAlg a
    obtain ⟨fin,hr,hc⟩ := cliffordEven_finrank_and_center (n := 7) a ha
    let : Module.Finite F D := fin
    have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := F) (by rw [hr];decide)
    refine ⟨E,inferInstance,algebraMap F E,QuadraticAlgebra.omega,?_,?_⟩
    · simpa [pow_two] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap
        (a := d) (b := (0 : F)))
    apply IndexBound.equiv (cliffordEvenBaseChange a)
    rcases quad_tensor_div_or_m2 (B := D) (n := 7) (by decide) hr hc d hs with
      h | ⟨B,_,_,_,_,_,hrB,⟨e⟩⟩
    · have h₁ : finrank E (E ⊗[F] D) = 4^7 := by rw [finrank_baseChange,hr]
      have : Nontrivial (E ⊗[F] D) := Module.nontrivial_of_finrank_pos (R := E)
        (by rw [h₁];decide)
      exact .division (by decide : 6 ≤ 7) h₁
    · exact .equiv e (.matrix (.division (by decide : 6 ≤ 7-1) hrB))
  · push Not at hs
    obtain ⟨r,hr⟩ := hs
    exact ⟨F,inferInstance,RingHom.id F,r,by simpa using hr,
      (show LargeIndex a from Or.inl hd).bound ha⟩

theorem ChartPath.former_root (path : ChartPath F L p ds)
    (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (hlen : ds.foldl nextExponent 6 = 6) (d : F) :
    ∃ (T : Type) (_ : Field T) (j : L →+* T) (t : T), t^2 = j (p d) ∧
      NoPlane (fun i => j (p (a i))) := by
  obtain ⟨E,_,f,u,hu,hi⟩ := root_at_division ha hd d
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  obtain ⟨T,_,j,g,hs,hc⟩ := path.base_change f
  have : NeZero (2 : T) := NeZero.nat_of_injective (n := 2) g.injective
  refine ⟨T,inferInstance,j,g u,by rw [← map_pow,hu,hc],?_⟩
  simp only [hc]
  have h₁ i := (map_ne_zero f).mpr (ha i)
  have h₂ := hs.bound (n := 7) (fun i => f (a i)) h₁ hi
  rw [hlen] at h₂
  exact no_plane_index (fun i => (map_ne_zero g).mpr (h₁ i)) h₂

end Kap15
