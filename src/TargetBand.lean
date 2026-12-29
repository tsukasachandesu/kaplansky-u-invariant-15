import PairDim
import RatSide
import TwoLines
import NodePoint

/-!
# Constant correction after restricting the doubled list to the line
-/

namespace Kap15.Line
open Submodule Section Hilbert Hilbert.Graded Polynomial Filter
open scoped Pointwise

variable {F E ι κ : Type} [Field F] [Field E] [Algebra F E] [CharZero F] [CharZero E]
    {b : Fin 16 → F} [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)]
    {x y : Fin 15 → E} {σ : E →ₐ[F] E} {φ : Quad b →ₐ[F] RatFunc E}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {u v : κ → ι → Poly14 F} {τ : ι → κ} {D : Poly14 F}

set_option maxHeartbeats 1600000 in
theorem target_band (hb : Aniso b) (hxy : OnLine b x y)
    (hx : Mirrors σ.toRingHom x) (hy : Mirrors σ.toRingHom y)
    (hφ : Tracks x y φ) (hD : ¬chartRatio b ∣ D)
    (hu : ∀ i, u (τ i) = Pi.single i D) (hv : ∀ i, v (τ i) = 0) :
    ∀ᶠ n in atTop, countCols (Single.coord E) (offsets κ)
      (mapped (restrict F (Line.front x) (Line.front y)) (doubled (chartRatio b) u v))
        Finset.univ n =
      2 * actSize (span E {1,(RatFunc.X : RatFunc E)})
      (span E (Set.range (fun j i => φ (quadCols b u v j i)))) (n+1) - Fintype.card ι := by
  let r := restrict F (Line.front x) (Line.front y)
  let l := slope x y
  let U := fun j i => r (u j i)
  let V := fun j i => r (v j i)
  let a := side l U V
  let c := side (-l) U V
  have hl : l ≠ 0 := lin_ne (last_ne hxy hb) _
  have hl1 : l.natDegree = 1 := Polynomial.natDegree_linear (last_ne hxy hb)
  have hl2 : l^2 = -r (chartRatio b) := square_restrict hxy
  obtain ⟨t,ht,hd,hDt⟩ := meeting hb hxy hD
  have ha : ∀ i, a (τ i) = Pi.single i (r D) := by
    intro i
    funext k
    by_cases h : k = i <;> simp [a,side,U,V,hu,hv,Pi.single_apply,h]
  have he : ∀ j i, (a j i).eval t = (c j i).eval t := by
    intro j i
    have ht' : l.eval t = 0 := ht
    simp [a,c,side,ht']
  have hp : ∀ᶠ n in atTop, dim (together a c l n) =
      dim (lineSpace E a (n+1)) + dim (lineSpace E c (n+1)) - Fintype.card ι :=
    pair_size hl1 ht hd hDt ha he
  have hm : mapped r (doubled (chartRatio b) u v) = doubled (r (chartRatio b)) U V :=
    map_doubled r (chartRatio b) u v
  filter_upwards [hp] with n hn
  have href : dim (lineSpace E a (n+1)) = dim (lineSpace E c (n+1)) := reflected hx hy u v _
  have hcol : dim (lineSpace E a (n+1)) = actSize (span E {1,(RatFunc.X : RatFunc E)})
      (span E (Set.range (fun j i => φ (quadCols b u v j i)))) (n+1) := hφ.columns u v _
  change countCols _ _ (mapped r (doubled (chartRatio b) u v)) _ _ = _
  rw [hm,both_size hl hl2,hn,←href,hcol,two_mul]

end Kap15.Line
#print axioms Kap15.Line.target_band
