import FlagLine
import LineSpace

/-!
# The two reflected column spaces have the same dimension

Only an embedding of coefficient fields is used. Each spanning family
maps to the other, so applying the dimension inequality twice suffices.
-/

noncomputable section
namespace Kap15.Section
open Hilbert Hilbert.Graded Polynomial Submodule
variable {E ι κ : Type} [Field E] [Fintype κ]

def twist (ι : Type) (σ : E →+* E) : (ι → E[X]) →+ (ι → E[X]) where
  toFun x := fun i => (x i).map σ
  map_zero' := funext fun _ => Polynomial.map_zero _
  map_add' _ _ := funext fun _ => Polynomial.map_add _

theorem twisted_bound {a b : κ → ι → E[X]} (σ : E →+* E)
    (h : ∀ j i, (a j i).map σ = b j i) (n : ℕ) :
    dim (lineSpace E b n) ≤ dim (lineSpace E a n) := by
  have hs (c : E) (x : ι → E[X]) : twist ι σ (c • x) = σ c • twist ι σ x := by
    funext i
    change (c • x i).map σ = σ c • (x i).map σ
    rw [Polynomial.map_smul]
  have he : twist ι σ ∘ copies E a n = copies E b n := by
    funext u i
    change (X^(u.2:ℕ) * a u.1 i).map σ = X^(u.2:ℕ) * b u.1 i
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,h]
  have hi := generated_bound hs (copies E a n)
  rw [he] at hi
  rw [lineSpace_eq,lineSpace_eq,dim,dim]
  exact Int.ofNat_le.mpr hi

end Kap15.Section

namespace Kap15.Line
open Section Hilbert.Graded Polynomial
variable {F E ι κ : Type} [Field F] [Field E] [Algebra F E]
    {x y : Fin 15 → E} {σ : E →ₐ[F] E}

def slope (x y : Fin 15 → E) := lin (x (Fin.last 14)) (y (Fin.last 14))

theorem slope_flip (hx : Mirrors σ.toRingHom x) (hy : Mirrors σ.toRingHom y) :
    (slope x y).map σ.toRingHom = -slope x y := by
  simp only [slope,lin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,hx (Fin.last 14),hy (Fin.last 14),sign,ite_true,neg_one_mul,map_neg]
  ring

theorem fixed_front (hx : Mirrors σ.toRingHom x) (hy : Mirrors σ.toRingHom y)
    (p : Poly14 F) :
    (restrict F (front x) (front y) p).map σ.toRingHom = restrict F (front x) (front y) p := by
  let j := restrict F (front x) (front y)
  have he : (Polynomial.mapRingHom σ.toRingHom).comp j = j := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (j (MvPolynomial.C c)).map σ.toRingHom = _
      rw [show j (MvPolynomial.C c) = _ from restrict_C _ _ c,Polynomial.map_C]
      exact congrArg C (σ.commutes c)
    · intro i
      change (j (MvPolynomial.X i)).map σ.toRingHom = _
      unfold j
      rw [restrict_X]
      change (lin (x i.castSucc) (y i.castSucc)).map σ.toRingHom =
        lin (x i.castSucc) (y i.castSucc)
      simp only [lin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_X,hx i.castSucc,hy i.castSucc,sign,if_neg (Fin.castSucc_ne_last i),one_mul]
  exact DFunLike.congr_fun he p

def side (l : E[X]) (u v : κ → ι → E[X]) : κ → ι → E[X] :=
  fun j i => u j i + l * v j i

theorem reflected [Fintype κ] (hx : Mirrors σ.toRingHom x) (hy : Mirrors σ.toRingHom y)
    (u v : κ → ι → Poly14 F) (n : ℕ) :
    let r := restrict F (front x) (front y)
    let U := fun j i => r (u j i)
    let V := fun j i => r (v j i)
    dim (lineSpace E (side (slope x y) U V) n) =
      dim (lineSpace E (side (-slope x y) U V) n) := by
  intro r U V
  apply le_antisymm
  · apply twisted_bound σ.toRingHom
    intro j i
    unfold side U V r
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_neg,slope_flip hx hy,neg_neg,
      fixed_front hx hy,fixed_front hx hy]
  · apply twisted_bound σ.toRingHom
    intro j i
    unfold side U V r
    rw [Polynomial.map_add,Polynomial.map_mul,slope_flip hx hy,fixed_front hx hy,fixed_front hx hy]

end Kap15.Line
#print axioms Kap15.Line.reflected
