import MirrorColumns
import SourceBand

/-!
# Identifying the polynomial columns on one branch with the field embedding
-/

noncomputable section
namespace Kap15.Line
open Submodule Section Hilbert Hilbert.Graded Polynomial
open scoped Pointwise

variable {E F ι κ : Type} [Field E] [Field F] [Algebra F E]
    {b : Fin 16 → F} {x y : Fin 15 → E}

theorem rat_space [Fintype κ] (a : κ → ι → E[X]) (n : ℕ) :
    dim (lineSpace E a n) =
    actSize (span E {1,(RatFunc.X : RatFunc E)})
      (span E (Set.range fun j i => algebraMap E[X] (RatFunc E) (a j i))) n := by
  let f := IsScalarTower.toAlgHom E E[X] (RatFunc E)
  let g := coordMap ι f
  have hi : Function.Injective g := fun x y h =>
    funext fun i => IsFractionRing.injective E[X] (RatFunc E) (congrFun h i)
  have hs : (Single.coord E).map f.toLinearMap = span E {1,(RatFunc.X : RatFunc E)} := by
    rw [Single.coord,Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
    change span E {algebraMap E[X] _ 1,algebraMap E[X] _ X} = _
    rw [map_one,RatFunc.algebraMap_X]
  have he := map_band (V := Single.coord E) (w := fun _ => 0) (s := Finset.univ)
    (n := n) f a
  rw [hs] at he
  simp only [band,Finset.mem_univ,iSup_pos,Nat.add_zero] at he
  rw [←dim_map g hi,lineSpace,span_range_eq_iSup,Submodule.smul_iSup,actSize,
    span_range_eq_iSup,Submodule.smul_iSup]
  exact congrArg dim he

variable [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)] {φ : Quad b →ₐ[F] RatFunc E}

theorem Tracks.poly (h : Tracks x y φ) (p : Poly14 F) :
    φ (inc b p) = algebraMap E[X] (RatFunc E) (restrict F (Line.front x) (Line.front y) p) := by
  have he : φ.comp (inc b) = MvPolynomial.aeval (Line.front (along x y)) := by
    ext i : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    have h1 := h i.castSucc
    rw [standard_front] at h1
    exact h1
  rw [←along_eval,←he]
  rfl

theorem Tracks.at_root (h : Tracks x y φ) (a c : Poly14 F) :
    φ (atRoot b a c) =
    algebraMap E[X] (RatFunc E) (restrict F (Line.front x) (Line.front y) a +
      slope x y * restrict F (Line.front x) (Line.front y) c) := by
  have hw : φ QuadraticAlgebra.omega = algebraMap E[X] (RatFunc E) (slope x y) := by
    have hw := h (Fin.last 14)
    rw [standard_root] at hw
    exact hw
  rw [atRoot,map_add,map_mul,h.poly,h.poly,hw,map_add,map_mul]

theorem Tracks.columns [Fintype κ] (h : Tracks x y φ)
    (u v : κ → ι → Poly14 F) (n : ℕ) :
    let r := restrict F (Line.front x) (Line.front y)
    let U := fun j i => r (u j i)
    let V := fun j i => r (v j i)
    dim (lineSpace E (side (slope x y) U V) n) =
    actSize (span E {1,(RatFunc.X : RatFunc E)})
      (span E (Set.range (fun j i => φ (quadCols b u v j i)))) n := by
  intro r U V
  rw [rat_space]
  simp only [quadCols,h.at_root]
  rfl

end Kap15.Line
#print axioms Kap15.Line.Tracks.columns
