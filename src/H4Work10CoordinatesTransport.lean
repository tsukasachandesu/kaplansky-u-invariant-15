import H4Work10CoordinatesFG

/-! # 整数 Chow 制限の合成、同型と一般点への制限

旗の一段で用いる Low.changeBase は積への平坦引き戻し、因子の交換、
一般点への制限の合成である。この三つを一つの pullCycle と同定する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.BaseChange
namespace H4.Work.T10
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X Y W S : Scheme.{0}}

theorem onChow_comp [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsNoetherian Y]
    (p : W ⟶ Y) (q : Y ⟶ X) [Flat p] [Flat q] (m : ℤ)
    (a : OnPrincipal p m) (b : OnPrincipal q m) (c : OnPrincipal (p ≫ₛ q) m)
    (z : CH X m) :
    onChow p m a (onChow q m b z) = onChow (p ≫ₛ q) m c z := by
  obtain ⟨w,rfl⟩ := cl_surj m z
  exact congrArg (cl m) (pull_comp p q w)

theorem onChow_mod8 [AlgebraicGeometry.IsNoetherian Y] (p : Y ⟶ X)
    (a : OnPrincipal p 8) (b : OnPrincipal p 0) :
    onChow p 8 a = mod8 (onChow p 0 b) := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 8 z
  rw [mod8_reduce]
  obtain ⟨w,rfl⟩ := cl_surj 0 x
  rfl

/-- 同型の向きに順像で運ぶ。逆同型による引き戻しとも一致する。 -/
def chowIso (e : X ≅ Y) (m : ℤ) : CH X m ≃+ CH Y m where
  toFun := closedPush e.hom m
  invFun := closedPush e.inv m
  map_add' := map_add _
  left_inv x := by rw [← closedPush_comp]; simp
  right_inv x := by rw [← closedPush_comp]; simp

theorem pull_pre [AlgebraicGeometry.IsNoetherian Y] (p : Y ⟶ X)
    [Flat p] [IsPreimmersion p] (z : Z X) (t : Y) :
    pullCycle p z t = z (p t) := by
  rw [pull_value,if_pos (show fiberGeneric p t from
    fun _ _ h => p.isEmbedding.injective h)]

theorem chowIso_cl [AlgebraicGeometry.IsNoetherian Y] (e : X ≅ Y) (m : ℤ) (z : Z X) :
    chowIso e m (cl m z) = cl m (pullCycle e.inv z) := by
  change cl m (closedCycle e.hom z) = _
  apply congrArg (cl m)
  ext t
  rw [pull_pre]
  have h := closedCycle_apply e.hom z (e.inv t)
  rw [← Scheme.Hom.comp_apply,e.inv_hom_id] at h
  exact h

section
variable [IsIntegral Y] (s : Y ⟶ S) (v : X ⟶ S)
    [AlgebraicGeometry.IsNoetherian (fiber s v)]

omit [AlgebraicGeometry.IsNoetherian (fiber s v)] in
private theorem flat_generic : Flat (incl s v) := by
  have : Flat (eta Y) := flatStalk Y _
  rw [Cycles.factorization]
  infer_instance

theorem resCH_cl (m : ℤ) (z : Z (total s v)) :
    resCH s v m (cl m z) = cl m (pullCycle (incl s v) z) := by
  have := flat_generic s v
  change cl m (restrict s v z) = _
  exact congrArg (cl m) (Finsupp.ext fun t => (pull_pre (incl s v) z t).symm)

theorem changeBase_cl [IsIntegral X] [AlgebraicGeometry.IsNoetherian (total v s)]
    [∀ x, IrreducibleSpace ((pullback.fst v s).fiber x)]
    [Flat (pullback.fst v s)] [LocallyOfFinitePresentation (pullback.fst v s)]
    (a : Flag.FiberConditions (pullback.fst v s))
    (m : ℤ) (z : Z X) :
    Low.changeBase v s a m (cl m z) =
      cl m (pullCycle (pullback.snd (eta Y ≫ₛ s) v) z) := by
  let e := pullbackSymmetry v s
  let j := incl s v ≫ₛ e.inv
  have := flat_generic s v
  have : Flat j := by unfold j; infer_instance
  have : IsPreimmersion j := by unfold j; infer_instance
  have hj : j ≫ₛ pullback.fst v s = pullback.snd (eta Y ≫ₛ s) v := by
    simp [j,e,incl,slice,pullback.map]
  change cl m (restrict s v (closedCycle e.hom (pullCycle (pullback.fst v s) z))) = _
  apply congrArg (cl m)
  rw [← hj,← pull_comp]
  ext t
  rw [restrict_apply,pull_pre]
  have h := closedCycle_apply e.hom (pullCycle (pullback.fst v s) z) (e.inv (incl s v t))
  rw [← Scheme.Hom.comp_apply,e.inv_hom_id] at h
  exact h

end
#print axioms onChow_comp
#print axioms chowIso_cl
#print axioms resCH_cl
#print axioms changeBase_cl
end H4.Work.T10
end
