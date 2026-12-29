import H4FirstLossSchubert
import H4Work10CoordinatesOrdinary

/-!
# 保存と同じ通常 Chow 基底で初めての等方点を読む

有限分裂体上の素サイクルへの制限は実際の pullCycle から降ろす。
補正項の値に関係なく v² を掛けると定数項だけが残る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.BaseChange
open H4.LM.Corrected H4.LM.Truncated H4.Initial
open H4.Orthogonal H4.Orthogonal.BigCell H4.Orthogonal.BigCell.Schubert
open Kap15.LowFlag Kap15.LowFlag.Reduction
namespace H4.Work.T17
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {Y W : Scheme.{0}} {q : Y ⟶ Spec (.of F)} {s : W ⟶ Y} {π : W ⟶ Spec (.of K)}
  (pb : IsPullback s π q (Spec.map (CommRingCat.ofHom (algebraMap F K))))
  [CharZero F] [FiniteDimensional F K] [GeometricallyIntegral q] [LocallyOfFiniteType q]
  [QuasiCompact q]

omit [CharZero F] [FiniteDimensional F K] [GeometricallyIntegral q] in
include pb in
theorem noeth : AlgebraicGeometry.IsNoetherian W := by
  have : LocallyOfFiniteType π := MorphismProperty.of_isPullback pb inferInstance
  have : QuasiCompact π := MorphismProperty.of_isPullback pb inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  exact ⟨⟩

/-- 同じ写像を三つの成分すべてに適用する。 -/
def extend (m : ℤ) : CH Y m →+ CH W m := by
  have flat := (finite_cover pb).1
  have fin := (finite_cover pb).2.1
  have : GeometricallyIntegral π := MorphismProperty.of_isPullback pb inferInstance
  have : LocallyOfFiniteType π := MorphismProperty.of_isPullback pb inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := noeth pb
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : GeometricallyReduced s := MorphismProperty.of_isPullback pb.flip (H4.Etale.reduced F K)
  refine QuotientAddGroup.map _ _ (pullCycle s) ?_
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change pullCycle s z ∈ relations W m
  rcases hz with h | ⟨v,rfl⟩
  · exact H4.Etale.pull_principal s π m z h
  · exact AddSubgroup.subset_closure (Or.inr ⟨pullCycle s v,map_zsmul _ _ _⟩)

variable (d : T09.Ordinary W) (t : Terms q)

theorem ordinary_top [AlgebraicGeometry.IsNoetherian W] (a : Source q) (ha : a.degree = 1) :
    T09.after d (extend pb 8) ((corrected t).v ((corrected t).v ((corrected t).gen a))) =
      (0,0,4 * T09.coeff d (factor 0) (cl 8 (pullCycle s (Finsupp.single a.image 1)))) := by
  change T09.after d (extend pb 8) (timesV Y (timesV Y ((corrected t).gen a))) = _
  rw [T09.after_v,T10.restrict_v,T09.probe_square]
  change (0,0,4 * T09.coeff d (factor 0) (extend pb 8 (a.degree • prime 8 a.image))) = _
  rw [ha,one_smul]; rfl

variable {pb} {a z : Fin 15 → F} {P : ∀ y : Y, QuotientAt q 5 15 y}
  {iso : ∀ y, inCoordinates (atResidue q y) a (P y)}
  {e : Frame (Kap15.Diag (algebraMap F K ∘ a)) 5}
  (c : ChartData pb P iso e) (axis : direction e = algebraMap F K ∘ z)
  (row8 : d (factor 0) = prime 8 (c.j (incidencePt 5 K)))

include axis row8 in
theorem loss_value [IsIntegral Y] (R : Resolution q) :
    ∃ x : (corrected t).M 2,
      T09.after d (extend pb 8) x.val = (0,0,4) ∧
      same (T10.coord t (T09.after d (extend pb 8)) x) ⟨0,0,1⟩ := by
  have := noeth pb
  obtain ⟨ht,hp,_⟩ := c.incidence_cycle axis
  let y := s (c.j (incidencePt 5 K))
  have hd : codim (R.model y) = 8 :=
    (codim_model R y).trans ((Low.codim_iff q y 8).mpr ht)
  have hm : (corrected t).gen (R.model y) ∈ (corrected t).M 8 :=
    Submodule.subset_span ⟨R.model y,0,by decide,by simp [hd],by simp⟩
  let x : (corrected t).M 2 := ⟨_,(corrected t).v_mem 2 ((corrected t).v_mem 5 hm)⟩
  have hb := (R.model y).degree_eq_of_birational (R.dim y) (R.birational y)
  have val : T09.after d (extend pb 8) x.val = (0,0,4) := by
    refine (ordinary_top pb d t _ hb).trans ?_
    rw [R.image,show y = s (c.j (incidencePt 5 K)) from rfl,hp]
    change (0,0,4 * T09.coeff d (factor 0) (prime 8 (c.j (incidencePt 5 K)))) = _
    rw [← row8,T09.coeff_basis,if_pos rfl,mul_one]
  refine ⟨x,val,?_⟩
  rw [T10.coord,val]
  apply encode_eq.mp
  decide

/-- 保存の読み取りと同じ基底の e₈ 成分で終端の対を作る。 -/
def endpoint [IsIntegral Y] {V : Scheme.{0}} {E L : Type} {base : E → Coeff}
    {red₀ : E → Two V} {coord : L → Coeff} {r : Two V →+ Two Y}
    (D : Kap15.LowFlag.Reduction (corrected t) base red₀ coord r)
    (hr : D.read = T09.after d (extend pb 8))
    (c : ChartData pb P iso e) (axis : direction e = algebraMap F K ∘ z)
    (row8 : d (factor 0) = prime 8 (c.j (incidencePt 5 K))) : D.Endpoint := by
  have := noeth pb
  have flat := (finite_cover pb).1
  have fin := (finite_cover pb).2.1
  refine {
    K := K
    W := W
    j := c.j
    geometry := c.realization
    π := π
    baseChart := c.baseChart
    s := s
    flags := (c.rational axis).flags
    pair := T09.coeff d (factor 0)
    intersect := ?_
    top := ?_ }
  · have he := c.realization.global_cycle 0
    rw [(intersection 5 K).2.2 0,one_smul] at he
    rw [← row8,T09.coeff_basis,if_pos rfl,he,pushCycle_single,origin_degree π c.baseChart,
      Finsupp.single_eq_same,Nat.cast_one,one_mul,Int.cast_one]
  · intro a _ hd
    rw [hr]
    exact ordinary_top pb d t a hd

#print axioms endpoint

#print axioms ordinary_top
#print axioms loss_value
end H4.Work.T17
end
