import H4CyclePull
import H4Schubert
import Mathlib.AlgebraicGeometry.Fiber

/-! 入射対応を実際のサイクルに作用させる。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.LM.BaseChange
namespace H4.Generic.Cycles.Flag
open Product
variable {Q F V : Scheme.{0}} [AlgebraicGeometry.IsNoetherian F]
set_option maxHeartbeats 900000

theorem components_of_generic {Z : Set F} {x : F} (h : IsGenericPoint x Z) :
    components Z = Finsupp.single x 1 := by
  classical
  let t : Z := ⟨x,h.mem⟩
  have hi : IrreducibleSpace Z := isIrreducible_iff_irreducibleSpace.mp h.isIrreducible
  have e : genericPoints Z = {t} := by
    ext y
    change closure {y} ∈ irreducibleComponents Z ↔ y = t
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
    have ht : IsGenericPoint t Set.univ := by
      apply isGenericPoint_iff_specializes.mpr
      intro z
      exact iff_of_true (IsInducing.subtypeVal.specializes_iff.mp (h.specializes z.property))
        (Set.mem_univ _)
    exact ⟨fun hy => IsGenericPoint.eq hy ht,fun hy => hy.symm ▸ ht.def⟩
  have he (g : (genericPoints Z).Finite) : g.toFinset = {t} := by
    ext y; rw [Set.Finite.mem_toFinset,e,Set.mem_singleton_iff,Finset.mem_singleton]
  unfold components
  simp only [he,Finset.sum_singleton]
  rfl

/-- p* は既約ファイバーの一般点に重複度 1 を付ける。 -/
theorem pull_point (p : F ⟶ Q) (x : Q) (hx : IsClosed ({x} : Set Q))
    [IrreducibleSpace (p.fiber x)] :
    pullCycle p (Finsupp.single x 1) =
      Finsupp.single (p.fiberι x (genericPoint (p.fiber x))) 1 := by
  rw [pull_single,one_smul,hx.closure_eq]
  apply components_of_generic
  have h := (genericPoint_spec (p.fiber x)).image (p.fiberι x).continuous
  rwa [Set.image_univ,p.range_fiberι,(hx.preimage p.continuous).closure_eq] at h

/-- サイクル上の r_* p^*。 -/
def corr (p : F ⟶ Q) (r : F ⟶ V) : Cycle Q →+ Cycle V := (pushCycle r).comp (pullCycle p)

/-- 点の入射ファイバーが V に閉埋め込みなら、その像の係数は 1。
全ての主因子についての固有押し出し公式は不要。 -/
theorem point_cycle (p : F ⟶ Q) (r : F ⟶ V) (x : Q) (hx : IsClosed ({x} : Set Q))
    [IrreducibleSpace (p.fiber x)] [IsClosedImmersion (p.fiberι x ≫ r)] :
    corr p r (Finsupp.single x 1) =
      Finsupp.single ((p.fiberι x ≫ r) (genericPoint (p.fiber x))) 1 := by
  let t := genericPoint (p.fiber x)
  have he : residueDegree r (p.fiberι x t) = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact ⟨residueDegree (p.fiberι x) t, by rw [← residueDegree_comp,residueDegree_one]⟩
  rw [corr,AddMonoidHom.comp_apply,pull_point p x hx,pushCycle_single,he,Nat.cast_one,one_mul]
  rfl

/-- 任意係数の Chow 群での点の像。 -/
theorem point_class (p : F ⟶ Q) (r : F ⟶ V) (x : Q) (hx : IsClosed ({x} : Set Q))
    [IrreducibleSpace (p.fiber x)] [IsClosedImmersion (p.fiberι x ≫ r)] (c : ℤ) :
    cl c (corr p r (Finsupp.single x 1)) =
      closedPush (p.fiberι x ≫ r) c (prime c (genericPoint (p.fiber x))) := by
  rw [point_cycle p r x hx]
  exact (closedPush_single _ _ _ _).symm

/-- Chow 群上への降下。必要な検査は合成に対する主因子だけで足りる。 -/
def onChow (p : F ⟶ Q) (r : F ⟶ V) (c : ℤ)
    (h : ∀ z : Cycle Q, Principal z → cl c (corr p r z) = 0) : CH Q c →+ CH V c :=
  QuotientAddGroup.lift _ ((cl c).comp (corr p r)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change cl c (corr p r z) = 0
    rcases hz with hp|⟨w,rfl⟩
    · exact h _ hp
    · rw [map_zsmul,map_zsmul,multiple_zero])

theorem onChow_point (p : F ⟶ Q) (r : F ⟶ V) (c : ℤ)
    (h : ∀ z : Cycle Q, Principal z → cl c (corr p r z) = 0)
    (x : Q) (hx : IsClosed ({x} : Set Q))
    [IrreducibleSpace (p.fiber x)] [IsClosedImmersion (p.fiberι x ≫ r)] :
    onChow p r c h (prime c x) = prime c ((p.fiberι x ≫ r) (genericPoint (p.fiber x))) := by
  change cl c (corr p r (Finsupp.single x 1)) = _
  rw [point_cycle p r x hx]
  rfl

theorem onChow_degree (p : F ⟶ Q) (r : F ⟶ V) (c : ℤ)
    (h : ∀ z : Cycle Q, Principal z → cl c (corr p r z) = 0)
    {d i : ℕ} (hr : PushDimension r d)
    (hp : ∀ z : Cycle Q, Homogeneous (i+d) z → Homogeneous (i+d) (pullCycle p z))
    {a : CH Q c} (ha : a ∈ degree Q c (i+d)) :
    onChow p r c h a ∈ degree V c i := by
  obtain ⟨z,hz,rfl⟩ := ha
  exact ⟨corr p r z,pushCycle_degree hr (hp z hz),rfl⟩

end H4.Generic.Cycles.Flag
#print axioms H4.Generic.Cycles.Flag.point_class
#print axioms H4.Generic.Cycles.Flag.onChow_point
#print axioms H4.Generic.Cycles.Flag.onChow_degree
end
