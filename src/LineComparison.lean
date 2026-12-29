import TargetBand
import ExtendBands
import Uniform

/-!
# Difference of order thirteen on a quadric, computed on one line

We take the two conjugate lines together to reduce from the quadratic
field to polynomial columns.  The single common fibre accounts for
the rank correction.
-/

namespace Kap15.Line
open Submodule Section Hilbert Hilbert.Graded Polynomial Filter
open scoped Pointwise

variable {F E ι κ : Type} [Field F] [Field E] [Algebra F E] [CharZero F] [CharZero E]
    {b : Fin 16 → F} [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)]
    {x y : Fin 15 → E} {σ : E →ₐ[F] E} {φ : Quad b →ₐ[F] RatFunc E}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {u v : κ → ι → Poly14 F} {τ : ι → κ} {D : Poly14 F}

set_option maxHeartbeats 1200000 in
theorem normalized_comparison (hb : Aniso b) (hxy : OnLine b x y)
    (hx : Mirrors σ.toRingHom x) (hy : Mirrors σ.toRingHom y)
    (hφ : Tracks x y φ) (hD : ¬chartRatio b ∣ D)
    (hu : ∀ i, u (τ i) = Pi.single i D) (hv : ∀ i, v (τ i) = 0) :
    ∀ᶠ m in atTop, delta 13 (actSize (sourceSpace b) (span F (Set.range (quadCols b u v)))) m =
      2 * actSize (span E {1,(RatFunc.X : RatFunc E)})
        (span E (Set.range (fun j i => φ (quadCols b u v j i)))) (m+13) - Fintype.card ι := by
  classical
  have hn := doubled_full (chartRatio b)
    (show D ≠ 0 from fun e => hD (by rw [e]; exact dvd_zero _)) hu hv
  have hw := weighted_cut hb hxy hn (offsets κ)
  have ht := target_band hb hxy hx hy hφ hD hu hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.and (shift_event ht 13))
  have he : (fun k => actSize (sourceSpace b) (span F (Set.range (quadCols b u v))) (1+k)) =
      countCols (pieces F Finset.univ) (offsets κ) (doubled (chartRatio b) u v) Finset.univ := by
    funext k
    rw [Nat.add_comm]
    exact source_band hb u v k
  refine eventually_atTop.mpr ⟨N+1,?_⟩
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  obtain ⟨hw',ht'⟩ := hN n (by omega)
  rw [←delta_shift,he,hw',ht',show 1+n+13 = 13+n+1 by omega]

set_option maxHeartbeats 1500000 in
theorem comparison (hb : Aniso b) (hxy : OnLine b x y)
    (hx : Mirrors σ.toRingHom x) (hy : Mirrors σ.toRingHom y)
    (hφ : Tracks x y φ) {r : ℕ} {A : Submodule F (Fin r → Quad b)}
    (ha : A.FG) (hs : span (Quad b) (A : Set (Fin r → Quad b)) = ⊤) :
    ∀ᶠ m in atTop, delta 13 (actSize (sourceSpace b) A) m =
      2 * actSize (span E {1,(RatFunc.X : RatFunc E)})
        (span E ((fun v : Fin r → Quad b => fun i => φ (v i)) '' (A : Set (Fin r → Quad b))))
        (m+13) - (r:ℤ) := by
  classical
  obtain ⟨s,rfl⟩ := ha
  let a : ↥s → Fin r → Quad b := Subtype.val
  have he : Set.range a = (s : Set (Fin r → Quad b)) := Subtype.range_coe
  rw [←he] at hs ⊢
  obtain ⟨τ,D,u,v,hD,hu,hv,hrel⟩ := integral_columns hb (full_cols (F := F) a hs)
  rw [extend_cols_over (E := E) φ a,hrel.act_eq (sourceSpace b)]
  have hrel' := (hrel.map φ.toRingHom).act_eq (span E {1,(RatFunc.X : RatFunc E)})
  change actSize _ (span E (Set.range (fun j i => φ (a j i)))) =
    actSize _ (span E (Set.range (fun j i => φ (quadCols b u v j i)))) at hrel'
  rw [hrel']
  simpa only [Fintype.card_fin] using normalized_comparison hb hxy hx hy hφ hD hu hv

end Kap15.Line
#print axioms Kap15.Line.comparison
