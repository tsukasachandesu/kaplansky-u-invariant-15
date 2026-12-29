import H4TowerFunctional

/-! # 自由加群の一座標を外す

有理数の係数で選んだ非零ベクトルには単元となる座標がある。
座標の取り分けには mathlib の optionSubtypeNe と piOptionEquivProd を使う。
OpenAI の splitIndex と同じ座標分解を線形同型に移し、単一の座標を先に置く。
Apache-2.0, OpenAI, openai/math
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/DukePrimeDegree/Geometry/IndexedLinearShear.lean
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Type}

def coordinateSplit [DecidableEq I] (i : I) :
    (I → R) ≃ₗ[R] R × ({j // j ≠ i} → R) :=
  (LinearEquiv.piCongrLeft R (fun _ : I => R) (Equiv.optionSubtypeNe i)).symm.trans
    (LinearEquiv.piOptionEquivProd R (M:=fun _ => R))

theorem coordinateSplit_fst [DecidableEq I] (i : I) (x : I → R) :
    (coordinateSplit i x).1 = x i := rfl

variable {G : Type} [AddCommGroup G] [Module R G]

theorem free_project [Free R G] [Module.Finite R G] [Nontrivial G] :
    ∃ r : G →ₗ[R] R, r.range = ⊤ ∧ Free R r.ker := by
  have pos := finrank_pos (R:=R) (M:=G)
  let i : Fin (finrank R G) := ⟨0,pos⟩
  let e := (finBasis R G).equivFun.trans (coordinateSplit i)
  refine ⟨(LinearMap.fst R _ _).comp e.toLinearMap,LinearMap.range_eq_top.mpr ?_,
    free_kernel_retract e⟩
  intro a
  exact ⟨e.symm (a,0),by simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
    e.apply_symm_apply,LinearMap.fst_apply]⟩

variable [Algebra ℚ R]

def constantTuple (I : Type) : (I → ℚ) →ₛₗ[algebraMap ℚ R] (I → R) where
  toFun x := fun i => algebraMap ℚ R (x i)
  map_add' x y := funext fun i => map_add _ _ _
  map_smul' a x := funext fun i => map_mul _ _ _

theorem constantTuple_span (I : Type) [Fintype I] :
    Submodule.span R (Set.range (constantTuple (R:=R) I)) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun R I).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i 1,?_⟩
  rw [Pi.basisFun_apply]
  ext j
  change algebraMap ℚ R ((Pi.single i 1 : I → ℚ) j) = _
  by_cases h : i = j
  · subst j
    simp
  · simp [Pi.single_apply,Ne.symm h]

theorem free_directions [Fintype I] [UniqueFactorizationMonoid R]
    {p : (I → R) →ₗ[R] R} (hp : Primitive p.range)
    (r : p.ker →ₗ[R] R) (hr : r.range ≠ ⊥) :
    ∃ (v w : I → R) (i : I), IsUnit (v i) ∧ p v ≠ 0 ∧ mixed p r v w ≠ 0 ∧
      IsRelPrime (p v) (mixed p r v w) ∧ IsRelPrime (p v) (p w) := by
  obtain ⟨v,w,hv,nb,hb,hc⟩ := directions _ (constantTuple_span I) hp r hr
  have nv : v ≠ 0 := fun h => hv (by rw [h,map_zero,map_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  exact ⟨_,_,i,(isUnit_iff_ne_zero.mpr hi).map (algebraMap ℚ R),hv,nb,hb,hc⟩

#print axioms free_project
#print axioms free_directions
end H4.Tower
end
