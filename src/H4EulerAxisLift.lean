import H4EulerAxisMotion

/-! # 各入射点から双対数環への持ち上げ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Homogeneous
open PointCut H4.Stacks433.EulerGeometry.LocalCut
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable (e : Adapted f)
open H4.LM.BaseChange
variable {K : Type} [Field K]

theorem infinitesimal {b : F →+* K} {t : Spec (.of K) ⟶ (bundle f).Y}
    (h : t ≫ₘ Split.scalar f = spec b) (ht : t (ptOf _) ∈ zeroSet e) (i : V) :
    ∃ u : Spec (.of (DualNumber K)) ⟶ (bundle f).Y, u ≫ₘ Split.scalar f = spec (intoDual b) ∧
      Represents u (gamma _ ∘ shift e b i (b ∘ direction e)) ∧
      Spec.map (CommRingCat.ofHom (Motion.reduce K)) ≫ₘ u = t := by
  obtain ⟨j,A,flag,hj,q,⟨w,hw⟩,l,hl⟩ := flag_of_field e h ht
  have unit : IsUnit (shift e b i (b ∘ direction e) (j (.inl l))) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit ((Motion.reduce K ∘ shift e b i (b ∘ direction e)) (j (.inl l)))
    rw [fixed]
    exact isUnit_iff_ne_zero.mpr hl
  obtain ⟨u,hu⟩ := make (intoDual b) (moved_rank e b i hj) (moved_orthogonal e b i A q)
    (v:=shift e b i (b ∘ direction e))
    ⟨Motion.base K ∘ w,(moved_mul e b i A w).trans (congrArg (shift e b i) hw)⟩ ⟨l,unit⟩
  refine ⟨u,hu.fld,hu.axis,?_⟩
  have r := hu.pull (Motion.reduce K)
  rw [moved_fixed,fixed,intoDual,← RingHom.comp_assoc,Motion.base_reduce,RingHom.id_comp] at r
  exact r.unique flag

theorem separate_at {b : F →+* K} {i : V} (hi : i ∈ cuts)
    {u : Spec (.of (DualNumber K)) ⟶ (bundle f).Y}
    (h : u ≫ₘ Split.scalar f = spec (intoDual b))
    (r : Represents u (gamma _ ∘ shift e b i (b ∘ direction e))) :
    ∃ g : LocalRing (u (ptOf _)) →+* DualNumber K, IsLocalHom g ∧
      g (coord e (u (ptOf _)) i) ≠ 0 ∧ g (coord e (u (ptOf _)) i) ∈ IsLocalRing.maximalIdeal _ ∧
      ∀ j ∈ cuts, i ≠ j → g (coord e (u (ptOf _)) j) = 0 := by
  obtain ⟨w,hw⟩ := eval_coord e h r
  rw [shift_axis _ _ hi] at hw
  have ne := ((mem_cuts i).mp hi).1
  have a : atClosed u (coord e (u (ptOf _)) i) = w.val * DualNumber.eps := by
    simpa only [Function.comp_apply,Pi.smul_apply,Pi.add_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne ne,zero_add,smul_eq_mul,mul_one] using congrFun hw i
  refine ⟨atClosed u,inferInstance,?_,?_,?_⟩
  · rw [a]
    intro z
    have e₀ : (DualNumber.eps : DualNumber K) = 0 := w.isUnit.mul_right_inj.mp (by rw [z,mul_zero])
    exact one_ne_zero (α:=K) (congrArg TrivSqZeroExt.snd e₀)
  · rw [a]
    exact Ideal.mul_mem_left _ _ (dual_zero.mpr rfl)
  intro j hj n
  have nj := ((mem_cuts j).mp hj).1
  simpa only [Function.comp_apply,Pi.smul_apply,Pi.add_apply,Pi.single_eq_of_ne nj,
    Pi.single_eq_of_ne n.symm,smul_zero,add_zero] using congrFun hw j

theorem separation {x : (bundle f).Y} (hx : x ∈ zeroSet e) (i : V) (hi : i ∈ cuts) :
    ∃ g : LocalRing x →+* DualNumber ((bundle f).Y.residueField x), IsLocalHom g ∧
      g (coord e x i) ≠ 0 ∧ g (coord e x i) ∈ IsLocalRing.maximalIdeal _ ∧
      ∀ j ∈ cuts, i ≠ j → g (coord e x j) = 0 := by
  let K := (bundle f).Y.residueField x
  let t := (bundle f).Y.fromSpecResidueField x
  have h : t ≫ₘ Split.scalar f = spec (atResidue (Split.scalar f) x) := (Spec.map_preimage _).symm
  have ht : t (ptOf K) ∈ zeroSet e := by unfold t; rw [Scheme.fromSpecResidueField_apply]; exact hx
  obtain ⟨u,hu,r,w⟩ := infinitesimal e h ht i
  have eq : u (ptOf (DualNumber K)) = x := by
    rw [← PointCut.reduce_point]
    refine (congrArg (fun a : Spec (.of K) ⟶ (bundle f).Y => a (ptOf K)) w).trans ?_
    exact Scheme.fromSpecResidueField_apply ..
  let P (y : (bundle f).Y) := ∃ g : LocalRing y →+* DualNumber K, IsLocalHom g ∧
      g (coord e y i) ≠ 0 ∧ g (coord e y i) ∈ IsLocalRing.maximalIdeal _ ∧
      ∀ j ∈ cuts, i ≠ j → g (coord e y j) = 0
  suffices P x from this
  rw [← eq]
  exact separate_at e hi hu r

#print axioms infinitesimal
#print axioms separation

end H4.Stacks433.Two.Ground.AxisCut
end
