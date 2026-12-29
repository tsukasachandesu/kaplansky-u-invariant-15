import H4Work10CoordinatesPull
import H4Work10CoordinatesSplit
import H4ResidueHeight

/-! # 分裂体への制限に模型全体の整性を使わない

整射は点の閉包の次元を保つ。余次元 1 の特殊化は上の点の
被約閉包だけで計算し、幾何的に被約な枝の長さの公式に渡す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.BaseChange H4.LM.Truncated
namespace H4.Work.T10
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {X W : Scheme.{0}} {K : Type} [Field K]

theorem height_adjacent (π : W ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    {t s : W} (h : t ⋖ s) : Order.height t + 1 = Order.height s := by
  obtain ⟨D,i,hD,hi,rfl⟩ := existsIntegralClosure s
  obtain ⟨y,rfl⟩ := closed_specializations i h.1.le
  have cov := (H4.Generic.Cycles.closed_covBy_iff i).mp h
  rw [closed_height,closed_height]
  have e := Low.height_add (i ≫ₛ π) y
  rw [Low.graded_of_finiteType (i ≫ₛ π) _ _ cov,Curve.generic_height,zero_add] at e
  exact e

-- H4PrincipalDrop.image_height_le の特殊化の鎖を有限射で持ち上げる。
private theorem closed_height_le (p : W ⟶ X) [UniversallyClosed p] (x : W) :
    Order.height (p x) ≤ Order.height x := by
  refine Order.height_le_iff'.mpr fun q hq => ?_
  induction q using RelSeries.inductionOn' generalizing x with
  | singleton y => simp
  | snoc q z hz ih =>
    rw [RelSeries.last_snoc] at hq
    subst z
    have h : q.last < p x := hz
    obtain ⟨w,hw,he⟩ := p.isClosedMap.specializingMap h.le
    have hwx : w < x := ⟨hw,fun hx => h.not_ge (by
      rw [← he]; exact Specializes.map hx p.continuous)⟩
    rw [RelSeries.snoc_length,Nat.cast_add,Nat.cast_one]
    exact (add_le_add (ih w he.symm) le_rfl).trans (Order.height_add_one_le hwx)

/-- 整射のファイバー上では全ての素イデアルが極大になる。 -/
theorem integral_fiber (p : W ⟶ X) [IsIntegralHom p] (x : X) :
    T1Space (p.fiber x) := by
  let e := (p.fiber x).isoSpec
  have : IsIntegralHom (p.fiberToSpecResidueField x) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have hi : IsIntegralHom (e.inv ≫ₛ p.fiberToSpecResidueField x) := inferInstance
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (e.inv ≫ₛ p.fiberToSpecResidueField x)
  rw [← hφ, IsIntegralHom.SpecMap_iff] at hi
  let := φ.hom.toAlgebra
  have : Algebra.IsIntegral (X.residueField x) Γ(p.fiber x, ⊤) := ⟨hi⟩
  have : T1Space (Spec Γ(p.fiber x, ⊤)) := by
    constructor
    intro y
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := X.residueField x) _
      (Ideal.isMaximal_of_isPrime _)
  exact t1Space_iff_specializes_imp_eq.mpr fun _ _ h =>
    e.hom.isEmbedding.injective (h.map e.hom.continuous).eq

theorem finite_cover_step (p : W ⟶ X) [IsIntegralHom p] (π : W ⟶ Spec (.of K))
    [LocallyOfFiniteType π] {t s : W} (h : t ⋖ s) : p t ⋖ p s := by
  have := integral_fiber p
  have mono : StrictMono p := by
    intro a b ab
    exact ⟨ab.le.map p.continuous,fun e => ab.ne
      (H4.Etale.single_specialization p ab.le (Specializes.antisymm
        (ab.le.map p.continuous) e).eq).symm⟩
  have ht (x : W) : Order.height (p x) = Order.height x :=
    le_antisymm (closed_height_le p x) (Order.height_le_height_apply_of_strictMono _ mono x)
  refine ⟨mono h.1,?_⟩
  intro y a b
  have bad := (add_le_add_left (Order.height_add_one_le a) 1).trans (Order.height_add_one_le b)
  rw [ht,ht,height_adjacent π h] at bad
  have fin : Order.height s < ⊤ := by rw [ResidueHeight.tr_point π]; simp
  exact (not_lt_of_ge bad) ((ENat.lt_add_one_iff fin.ne).mpr le_rfl)

section
variable [AlgebraicGeometry.IsNoetherian W]

def OnPrincipal (p : W ⟶ X) (m : ℤ) : Prop :=
  ∀ z, Principal z → pullCycle p z ∈ relations W m

def onChow (p : W ⟶ X) (m : ℤ) (pr : OnPrincipal p m) : CH X m →+ CH W m := by
  refine QuotientAddGroup.map _ _ (pullCycle p) ?_
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change pullCycle p z ∈ relations W m
  rcases hz with h | ⟨v,rfl⟩
  · exact pr z h
  · exact AddSubgroup.subset_closure (Or.inr ⟨pullCycle p v,map_zsmul _ _ _⟩)

theorem finitePrincipal (p : W ⟶ X) [Flat p] [IsIntegralHom p] [GeometricallyReduced p]
    [IsLocallyNoetherian X] (π : W ⟶ Spec (.of K)) [LocallyOfFiniteType π] (m : ℤ) :
    OnPrincipal p m := by
  intro z h
  have := integral_fiber p
  obtain ⟨A,d,hd,e⟩ := H4.Etale.pull_sum_of_cover p
    (fun _ _ => finite_cover_step p π) z h
  rw [e]
  exact AddSubgroup.sum_mem _ (fun a ha => AddSubgroup.subset_closure (Or.inl (hd a ha)))

end

namespace Family
open Kap15.LowFlag.Reduction
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F)

/-- 基底変換で非連結になっても、整数係数のまま降ろせる。 -/
def finiteRestriction (m : ℤ) : CH (model f) m →+ CH (splitModel f) m := by
  have := charZero_stage f
  have := (finite_cover (split_square f)).1
  have := (finite_cover (split_square f)).2.1
  have := T17.noeth (split_square f)
  have := LocallyOfFiniteType.isLocallyNoetherian (proj f)
  have : GeometricallyReduced (splitMap f) :=
    MorphismProperty.of_isPullback (split_square f).flip (H4.Etale.reduced F (fieldOfRoots f))
  exact onChow _ m (finitePrincipal (splitMap f) (proj ((inclusion f).comp f)) m)

theorem restriction_eq (m : ℤ) :
    restriction f m = finiteRestriction f m := rfl

theorem finiteRestriction8 :
    finiteRestriction f 8 = mod8 (finiteRestriction f 0) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  rw [mod8_reduce]
  obtain ⟨w,rfl⟩ := cl_surj 0 z
  rfl

#print axioms finite_cover_step
#print axioms finiteRestriction
#print axioms restriction_eq
end Family
end H4.Work.T10
end
