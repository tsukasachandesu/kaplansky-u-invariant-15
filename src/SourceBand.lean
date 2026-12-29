import IntegralColumns
import DoubleColumns
import WeightedCut

/-!
# Decomposing a filtration on the quadratic chart into polynomial columns
-/

noncomputable section
namespace Kap15.Line
open Section Hilbert Hilbert.Graded Submodule
open scoped Pointwise
variable {F K ι κ : Type} [Field F] [Field K] [Algebra F K]
    {b : Fin 16 → F}

variable [Finite ι]

theorem span_action (F : Type) [Field F] [Algebra F K] (a : κ → ι → K) (z : K) :
    (F ∙ z) • span F (Set.range a) = span F (Set.range (fun j => z • a j)) := by
  rw [Graded.single_action,Submodule.map_span,←Set.range_comp]
  rfl

theorem quadratic_action (V : Submodule F K) (a : κ → ι → K) {z : K}
    (hz : z^2 ∈ V^2) (n : ℕ) :
    ((F ∙ z) ⊔ V)^(n+1) • span F (Set.range a) =
      V^(n+1) • span F (Set.range a) ⊔ V^n • span F (Set.range (fun j => z • a j)) := by
  rw [two_terms hz,Submodule.sup_smul,mul_comm (F ∙ z),mul_action,span_action]

omit [Finite ι] in
theorem combine_injective (b : Fin 16 → F) (ι : Type) :
    Function.Injective (combine ι (inc b) QuadraticAlgebra.omega) := by
  intro x y h
  have hi (i) : x (.inl i) = y (.inl i) ∧ x (.inr i) = y (.inr i) :=
    pair_unique b (congrFun h i)
  funext i
  cases i with
  | inl i => exact (hi i).1
  | inr i => exact (hi i).2

variable [Fintype κ]

def actSize (V : Submodule F K) (A : Submodule F (ι → K)) (n : ℕ) : ℤ :=
  dim (V^n • A)

theorem source_generic {R : Type} [CommRing R] [Algebra F R] (V : Submodule F R)
    (f : R →ₐ[F] K) (z : K) {p : R}
    (hz : z^2 ∈ (V.map f.toLinearMap)^2) (hp : z^2 = -f p)
    (hi : Function.Injective (combine ι f z)) (u v : κ → ι → R) (n : ℕ) :
    actSize ((F ∙ z) ⊔ V.map f.toLinearMap)
      (span F (Set.range (fun j i => f (u j i) + z * f (v j i)))) (n+1) =
    countCols V (offsets κ) (doubled p u v) Finset.univ n := by
  let a := fun j i => f (u j i) + z * f (v j i)
  have h1 (j) : combine ι f z (doubled p u v (.inl j)) = a j := rfl
  have h2 (j) : combine ι f z (doubled p u v (.inr j)) = z • a j :=
    combine_second f hp u v j
  have hm := split_map f (combine ι f z) (combine_mul f z) V _ h1 h2 n
  unfold a at hm
  rw [actSize,quadratic_action _ _ hz,←hm]
  exact dim_map _ hi

abbrev sourceSpace (b : Fin 16 → F) [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)] :
    Submodule F (Quad b) := space (L := Quad b) F (standard (m := 13) b)

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1400000 in
theorem source_band [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]
    (hb : Aniso b)
    (u v : κ → ι → Poly14 F) (n : ℕ) :
    actSize (sourceSpace b) (span F (Set.range (quadCols b u v))) (n+1) =
    countCols (pieces F Finset.univ) (offsets κ) (doubled (chartRatio b) u v) Finset.univ n := by
  have : Fact (∀ r : ChartFrac F 13, r^2 ≠ radicand (m:=13) b + 0*r) :=
    inferInstanceAs (Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r))
  let z : Quad b := QuadraticAlgebra.omega
  let V := pieces F (Finset.univ : Finset (Fin 14))
  let f := inc b
  let W := V.map f.toLinearMap
  have he : sourceSpace b = (F ∙ z) ⊔ W := by
    change space F (standard (m := 13) b) = (F ∙ (QuadraticAlgebra.omega : Chart (m:=13) b)) ⊔ ((pieces F (Finset.univ : Finset (Fin 14))).map (Hilbert.inclusion (m:=13) b).toLinearMap)
    rw [space_split (standard_last _),standard_base,rootCoord,standard_root]
    try rfl
  have hz : z^2 ∈ W^2 := by
    have h := root_square (m := 13) (anisotropic_coeff_ne_zero b hb)
      (standard_last (m := 13) b) (standard_quad (m := 13) (anisotropic_coeff_ne_zero b hb))
    rw [standard_base,rootCoord,standard_root] at h
    exact h
  rw [he]
  exact source_generic V f z hz (omega_sq b) (combine_injective b ι) u v n

end Kap15.Line
#print axioms Kap15.Line.source_band
