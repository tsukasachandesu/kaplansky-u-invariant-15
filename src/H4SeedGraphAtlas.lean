import H4SeedGluing
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Grassmann 多様体の標準座標から入射多様体の Atlas を作る

可逆な 6 行を先頭に移す順列を開集合ごとに指定する。重なりで必要な
入力は 6 列の基底変換だけで、商の基底変換や分裂の一致を仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.BirchSwinnertonDyer.Matrix
namespace H4.Generic.IncidenceChart
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R]

def graphSplitting (x : Matrix W U R) : Splitting (graph x) (quotient x) where
  r := fromCols 1 0
  s := fromRows 0 1
  zero := by simp [quotient,graph,fromCols_mul_fromRows]
  ri := by simp [graph,fromCols_mul_fromRows]
  ps := by simp [quotient,fromCols_mul_fromRows]
  id := by
    rw [graph,quotient,fromRows_mul_fromCols,fromRows_mul_fromCols,fromBlocks_add]
    simp [fromBlocks_one]

def permute (e : E ≃ V) {i : Matrix E U R} {p : Matrix W E R} (a : Splitting i p) :
    Splitting (reindexLinearEquiv R R e (Equiv.refl U) i)
      (reindexLinearEquiv R R (Equiv.refl W) e p) where
  r := reindexLinearEquiv R R (Equiv.refl U) e a.r
  s := reindexLinearEquiv R R e (Equiv.refl W) a.s
  zero := by rw [reindexLinearEquiv_mul,a.zero,map_zero]
  ri := by rw [reindexLinearEquiv_mul,a.ri,reindexLinearEquiv_one]
  ps := by rw [reindexLinearEquiv_mul,a.ps,reindexLinearEquiv_one]
  id := by
    rw [reindexLinearEquiv_mul,reindexLinearEquiv_mul,← map_add,a.id,reindexLinearEquiv_one]

def LocalPlane.ofGraph {X : Scheme.{0}} (e : E ≃ V) (x : Matrix W U Γ(X, ⊤)) :
    LocalPlane X := ⟨_,_,permute e (graphSplitting x)⟩

theorem LocalPlane.same_of_basis {X Y : Scheme.{0}} {a : LocalPlane X} {b : LocalPlane Y}
    (v : X ⟶ Y) {r : Matrix U U Γ(X, ⊤)} (hr : IsUnit r.det)
    (eq : b.i.map v.appTop.hom = a.i * r) : a.SamePlane b v := by
  constructor
  · rw [eq,← Matrix.mul_assoc,a.split.zero,Matrix.zero_mul]
  · rw [← Matrix.mul_one a.i, ← Matrix.mul_nonsing_inv r hr, ← Matrix.mul_assoc a.i,
      ← eq, ← Matrix.mul_assoc, (b.split.map v.appTop.hom).zero, Matrix.zero_mul]

def Atlas.ofGraphs {G : Scheme.{0}} {𝒰 : G.OpenCover.{0}}
    [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected]
    (e : 𝒰.I₀ → E ≃ V) (x : ∀ i, Matrix W U Γ(𝒰.X i, ⊤))
    (basis : ∀ {i j} (v : i ⟶ j), ∃ r : Matrix U U Γ(𝒰.X i, ⊤), IsUnit r.det ∧
      (LocalPlane.ofGraph (e j) (x j)).i.map (𝒰.trans v).appTop.hom =
        (LocalPlane.ofGraph (e i) (x i)).i * r) : Atlas 𝒰 where
  plane i := LocalPlane.ofGraph (e i) (x i)
  agree v := by
    obtain ⟨r,hr,h⟩ := basis v
    exact LocalPlane.same_of_basis _ hr h

#print axioms Atlas.ofGraphs
end H4.Generic.IncidenceChart
end
