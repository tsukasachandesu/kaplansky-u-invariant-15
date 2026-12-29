import H4Work04ChernFrames
import H4SurfaceGlobal
import H4LowDimension

/-!
# 準射影スキームの第一 Chern 作用

無限体上で主因子をその整な被約閉包に移し、二つの大域切断に
整数係数の交叉交換を適用する。係数 m = 0 は整数、m = 8 は法 8。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM.LogModel
namespace H4.Work.T04
open Moving Surface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
  {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (qp : H4.LM.QuasiProjective p)
  (L : Frames X) (m : ℤ)

include qp in
theorem cap_generic [IsIntegral X] {g : (LocalRing (genericPoint X))ˣ}
    {z : H4.Generic.Cycles.Cycle X} (hz : DivOf (genericPoint X) g z) :
    L.capCycle m z = 0 := by
  obtain ⟨A,s,t,hs,ht,good⟩ := pair_for_exchange p qp (line L) g
  have us : IsUnit (s (genericPoint X) : X.functionField) :=
    isUnit_iff_ne_zero.mpr (good _).1
  have ut : IsUnit (t (genericPoint X) : X.functionField) :=
    isUnit_iff_ne_zero.mpr (good _).2.1
  have as' : ∀ y, Avoids g (s y) := fun y => (good y).2.2.1
  have at' : ∀ y, Avoids g (t y) := fun y => (good y).2.2.2
  have gr := Low.graded_of_finiteType p
  have eq : z = ∑ x ∈ z.support, Finsupp.single x (z x) := (Finsupp.sum_single z).symm
  calc
    L.capCycle m z = ∑ x ∈ z.support, z x • L.firstPrime m x := by
      conv => lhs; rw [eq,map_sum]
      simp only [Frames.capCycle_single]
    _ = ∑ x ∈ z.support, (z x • cl m (slice hs x) - z x • cl m (slice ht x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have sx := away_support hz as' x (Finsupp.mem_support_iff.mp hx)
      have tx := away_support hz at' x (Finsupp.mem_support_iff.mp hx)
      rw [slice,dif_pos sx,slice,dif_pos tx,← difference L hs ht sx tx m]
      simp only [sub_eq_add_neg,zsmul_add,zsmul_neg]
    _ = 0 := by
      rw [Finset.sum_sub_distrib,cut_principal gr hz hs us (fun y => (good y).1) as' m,
        cut_principal gr hz ht ut (fun y => (good y).2.1) at' m,sub_zero]

include qp in
theorem cap_principal {z : H4.Generic.Cycles.Cycle X} (hz : Principal z) :
    L.capCycle m z = 0 := by
  obtain ⟨x,u,hu,hs,he⟩ := hz
  obtain ⟨T,i,hT,hi,rfl⟩ := H4.LM.existsIntegralClosure x
  have := Hironaka.isNoetherian_of_locallyOfFiniteType i
  have q : H4.LM.QuasiProjective (i ≫ p) := by
    obtain ⟨n,j,hj,e⟩ := qp
    exact ⟨n,i ≫ j,inferInstance,by rw [Category.assoc,e]⟩
  let w := Finsupp.comapDomain.addMonoidHom i.isEmbedding.injective z
  let g := (hu.map (closedStalk i (genericPoint T))).unit
  have hw : DivOf (genericPoint T) g w :=
    ⟨fun y hy => (closed_covBy_iff i).mp (hs (i y) hy),
      fun y h => closed_order_restrict i h.1.le u _ (he (i y) ((closed_covBy_iff i).mpr h))⟩
  have eq : closedCycle i w = z := by
    ext y
    by_cases hy : y ∈ Set.range i
    · obtain ⟨y,rfl⟩ := hy
      exact closedCycle_apply i w y
    · rw [closedCycle_outside i _ _ hy]
      exact (not_ne_iff.mp (fun hn => hy (closed_specializations i (hs y hn).1.le))).symm
  rw [← eq,← L.closedPush_capCycle i,cap_generic q (L.pull i) m hw,map_zero]

include qp in
theorem kills : Kills (L.firstPrime m) := by
  have eq : linear (L.firstPrime m) = L.capCycle m := by
    apply Finsupp.addHom_ext
    intro x n
    rw [linear_single,Frames.capCycle_single]
  intro z hz
  rw [eq,cap_principal qp L m hz]

/-- 一般の主因子による関係を保つ第一 Chern 作用。 -/
def first (h : H4.LM.QuasiProjective p) : AddMonoid.End (CH X m) :=
  descend (L.firstPrime m) (kills h L m) (multiple_zero m)

theorem first_prime (x : X) : first L m qp (prime m x) = L.firstPrime m x :=
  descend_prime _ _ _ _

theorem first_cl (z : H4.Generic.Cycles.Cycle X) :
    first L m qp (cl m z) = L.capCycle m z := by
  have eq : (first L m qp).comp (cl m) = L.capCycle m := by
    apply Finsupp.addHom_ext
    intro x n
    rw [AddMonoidHom.comp_apply,cl_single,map_zsmul,first_prime,Frames.capCycle_single]
  exact DFunLike.congr_fun eq z

theorem first_reduce (c : CH X 0) :
    reduce m (first L 0 qp c) = first L m qp (reduce m c) := by
  have e : (reduce m).comp (first L 0 qp) = (first L m qp).comp (reduce m) := by
    apply ext_prime
    intro x
    have r : reduce m (prime 0 x) = prime m x := rfl
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,r,first_prime,first_prime]
    rfl
  exact DFunLike.congr_fun e c

theorem first_tensor (M : Frames X) :
    first (L.tensor M) m qp = first L m qp + first M m qp := by
  apply ext_prime
  intro x
  rw [AddMonoidHom.add_apply,first_prime,first_prime,first_prime,Frames.firstPrime_tensor]

theorem first_closedPush {T : Scheme.{0}} [AlgebraicGeometry.IsNoetherian T]
    (i : T ⟶ X) [IsClosedImmersion i] (q : H4.LM.QuasiProjective (i ≫ p)) (c : CH T m) :
    closedPush i m (first (L.pull i) m q c) = first L m qp (closedPush i m c) := by
  obtain ⟨z,rfl⟩ := cl_surj m c
  have e : closedPush i m (cl m z) = cl m (closedCycle i z) := closedPush_mk i m z
  rw [first_cl,e,first_cl,Frames.closedPush_capCycle]

#print axioms first_closedPush
#print axioms first_reduce
#print axioms cap_generic
#print axioms cap_principal
#print axioms first
end H4.Work.T04
end
