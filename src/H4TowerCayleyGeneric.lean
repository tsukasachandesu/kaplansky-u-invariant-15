import H4TowerCayleyMove
import WeakStep

/-! # 一般直交変換を有理関数体に取り、全ての拡大体で同じ式を使う
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open MvPolynomial Kap15 Kap15.Nine
open scoped TensorProduct

abbrev Coeff (F : Type) [Field F] (n : ℕ) := MvPolynomial (Fin (n*n)) F
abbrev FieldOf (F : Type) [Field F] (n : ℕ) := FractionRing (Coeff F n)

def parameter (F : Type) [Field F] (n : ℕ) : Vars n → FieldOf F n :=
  fun ij => algebraMap (Coeff F n) _ (X (finProdFinEquiv ij))

theorem independent (F : Type) [Field F] (n : ℕ) :
    AlgebraicIndependent F (parameter F n) :=
  ((algebraicIndependent_X (Fin (n*n)) F).map'
    (f := IsScalarTower.toAlgHom F (Coeff F n) (FieldOf F n))
    (IsFractionRing.injective _ _)).comp finProdFinEquiv finProdFinEquiv.injective

theorem keep (n : ℕ) [NeZero (2 : F)] {a : Fin 9 → F} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (NineAlg a)) : KeepsDivision a (algebraMap F (FieldOf F n)) := by
  obtain ⟨hf,hr,_⟩ := Index.cliffordEven_finrank_and_center (n := 4) a ha
  have : Nontrivial (NineAlg a) := Module.nontrivial_of_finrank_pos (R := F) (by rw [hr]; decide)
  have : NoZeroDivisors (FieldOf F n ⊗[F] NineAlg a) :=
    Index.mvPoly_noZeroDivisors (n*n) F (NineAlg a)
  let u := Index.cliffordEvenBaseChange (E := FieldOf F n) a
  exact Function.Injective.noZeroDivisors u u.injective (map_zero _) (map_mul _)

abbrev generic (a : Fin n → F) :=
  move ((algebraMap F (FieldOf F n)) ∘ a) (parameter F n)

theorem generic_eq {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (x : Fin n → FieldOf F n) :
    Equation (algebraMap F _ ∘ a) (parameter F n) x (generic a x) :=
  equation (shifted_unit ha (independent F n)) x

theorem Equation.map {a x y : Fin n → E} {t : Vars n → E}
    (h : Equation a t x y) (g : E →+* L) :
    Equation (g ∘ a) (g ∘ t) (g ∘ x) (g ∘ y) := by
  intro i
  simpa only [Function.comp_apply,map_sum,map_mul,map_add,map_sub] using congrArg g (h i)

theorem equation_map {a : Fin n → F} (ha : ∀ i, a i ≠ 0)
    [Algebra F L] (g : FieldOf F n →ₐ[F] L) (x : Fin n → L) :
    Equation (algebraMap F L ∘ a) (g ∘ parameter F n) x
      (move (algebraMap F L ∘ a) (g ∘ parameter F n) x) :=
  equation (shifted_unit ha ((independent F n).map' g.injective)) x

theorem not_span [Algebra F E] [Algebra F L] [NeZero (2 : L)]
    {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (g : FieldOf F n →ₐ[F] L)
    (j : E →ₐ[F] L) (hd : Algebra.trdeg F E ≤ ↑d) (hsize : d+r+1 < n)
    {x : Fin n → E} (hx : x ≠ 0) (u : Fin r → Fin n → E) :
    move (algebraMap F L ∘ a) (g ∘ parameter F n) (j ∘ x) ∉
      Submodule.span L (Set.range fun i => j ∘ u i) := by
  have xn : j ∘ x ≠ 0 := by
    intro h
    exact hx (funext fun i => j.injective ((congrFun h i).trans (map_zero j).symm))
  exact (equation_map ha g _).not_span ((independent F n).map' g.injective)
    (fun i => (map_ne_zero _).mpr (ha i)) xn ((rank_range j).trans hd) hsize
    (fun i => pool_const F _ (a i))
    (fun i => in_pool F _ ⟨x i,rfl⟩)
    (fun i k => in_pool F _ ⟨u i k,rfl⟩)

#print axioms independent
#print axioms keep
#print axioms not_span
end H4.Tower.Cayley
end
