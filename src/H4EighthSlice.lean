import H4CommonIncidence
import H4FlagMomentSplit

/-! # 第 8 列を測る P⁷ 上の P⁶ 束
一つの有理ファイバー内の超平面の余次元と、ξ による五回の切断を計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM (projectiveSpace projectiveMap)
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
open H4.Work.T09.Direct H4.Work.T10
namespace H4.CommonField.Eighth
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable (k : Type) [Field k]

theorem projective_height (n : ℕ) : Order.height (eta k n) = n := by
  induction n with
  | zero =>
    obtain ⟨j,_,e⟩ := zero_iso k
    have inj := Function.LeftInverse.injective
      (show Function.LeftInverse j (projectiveMap k 0) from fun x => by
        rw [← Scheme.Hom.comp_apply,e]; rfl)
    exact Order.height_eq_zero.mpr fun x _ => le_of_eq (inj (Subsingleton.elim _ _))
  | succ n ih =>
    obtain ⟨s,hs⟩ := tautological k (n+1) (Fin.last (n+1))
    have lt : edge k n < eta k (n+1) := by
      refine ⟨genericPoint_specializes _,fun h => ?_⟩
      exact avoid_last k n (eta k n) (h.mem_open (lastOpen k n).isOpen (meets k n))
    have adj : edge k n ⋖ eta k (n+1) := by
      apply cover_of_colength lt (a:=s.eqn (edge k n))
      · rw [← maximal k s hs]
        exact Ideal.subset_span (Set.mem_singleton _)
      · rw [multiplicity k s hs]; decide
    rw [← height_adjacent (projectiveMap k (n+1)) adj,edge,closed_height,ih,Nat.cast_succ]

variable {k} {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IsIntegral X]
  {π : X ⟶ prod k 7 0} [Flat π] [LocallyOfFiniteType π]
  {s : Spec (.of k) ⟶ prod k 7 0} (hs : s ≫ₘ baseP k 7 0 = 𝟙 _)
  {j : projectiveSpace k 6 ⟶ X} (sq : IsPullback j (projectiveMap k 6) π s)

include hs sq in
theorem edge_codim : Order.coheight (j (edge k 5)) = 8 := by
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ₘ baseP k 7 0) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp _ (baseP k 7 0)
  have : IsClosedImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨i,hi,ei⟩ := zero_iso k
  have : IsIso (projectiveMap k 0) := ⟨i,ei,hi⟩
  have : IsIso (leftP k 7 0) := by unfold leftP; infer_instance
  let p := π ≫ₘ leftP k 7 0
  have fg : fiberGeneric p (j (eta k 6)) := by
    intro y hy he
    have hπ : π y = π (j (eta k 6)) := (leftP k 7 0).isEmbedding.injective he
    have mem : y ∈ Set.range (pullback.fst π s) := by
      rw [Scheme.Pullback.range_fst,Set.mem_preimage,hπ,← Scheme.Hom.comp_apply,sq.w]
      exact ⟨_,rfl⟩
    obtain ⟨w,rfl⟩ := mem
    have eq : j (sq.isoPullback.inv w) = pullback.fst π s w := by
      rw [← Scheme.Hom.comp_apply,sq.isoPullback_inv_fst]
    exact (Specializes.antisymm hy (eq ▸ (genericPoint_specializes (sq.isoPullback.inv w)).map
      j.continuous)).eq
  have : IsClosedImmersion (s ≫ₘ leftP k 7 0) := inferInstance
  have dim : Order.height (p (j (eta k 6))) = 0 := by
    rw [← Scheme.Hom.comp_apply,show j ≫ₘ p = projectiveMap k 6 ≫ₘ s ≫ₘ leftP k 7 0 by
      rw [← Category.assoc,sq.w,Category.assoc],Scheme.Hom.comp_apply,closed_height]
    exact Order.height_eq_zero.mpr fun _ _ => le_of_eq (Subsingleton.elim _ _)
  have d := Low.height_add (projectiveMap k 7) (p (j (eta k 6)))
  rw [dim,zero_add,projective_height] at d
  have a := Low.height_add (π ≫ₘ baseP k 7 0) (j (eta k 6))
  have b := Low.height_add (π ≫ₘ baseP k 7 0) (j (edge k 5))
  rw [closed_height,projective_height,coheight_generic p _ fg,d] at a
  rw [closed_height,edge,closed_height,projective_height,← a] at b
  exact ENat.add_right_injective_of_ne_top (n:=5) (by decide)
    (show 5 + Order.coheight (j (edge k 5)) = 5 + 8 from b)

#print axioms projective_height
#print axioms edge_codim
end H4.CommonField.Eighth
end
