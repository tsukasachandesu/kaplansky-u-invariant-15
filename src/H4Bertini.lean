import H4BertiniCut
import H4BertiniForms
import H4BertiniTwist

/-!
# 準射影的な滑らかな生成元に対する Bertini

OpenAI の BSD 387 の Plate/Resolve/Generation と Plate/Bertini に対応する
生成と一般係数の議論を H4 の茎による Line と Cut に対して実行する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace H4.Generic.Cycles
namespace H4.LM
open LogModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Bertini.Forms

variable {R σ : Type} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (A : ℕ → σ) [GradedRing A] {d : ℕ} {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ Proj A)

private def pull (a b : A d) (z : X) (h : i z ∈ Proj.basicOpen A b.val) : LocalRing z :=
  i.stalkMap z (value A a b (i z) h)

private theorem pull_generic (a b : A d) (z : X) (h : i z ∈ Proj.basicOpen A b.val)
    (hη : i (genericPoint X) ∈ Proj.basicOpen A b.val) :
    atGeneric z (pull A i a b z h) = pull A i a b (genericPoint X) hη := by
  unfold pull value
  rw [i.germ_stalkMap_apply,i.germ_stalkMap_apply]
  exact germ_of_section (genericPoint_specializes z) h _

omit [IsIntegral X] in
private theorem pull_unit (a b : A d) (z : X) (h : i z ∈ Proj.basicOpen A b.val) :
    IsUnit (pull A i a b z h) ↔ i z ∈ Proj.basicOpen A a.val := by
  exact (isUnit_map_iff (i.stalkMap z).hom _).trans (value_unit A a b (i z) h)

theorem generated_pair [CompactSpace X] [IsImmersion i] (l : Line X) :
    ∃ B : Line X, Generated (l.tensor B) ∧ Generated B := by
  classical
  obtain ⟨F,D,f,le,mem,cov⟩ := cover A i l.chart l.mem
  let V (j : F) := i ⁻¹ᵁ Proj.basicOpen A (f j).val
  let η := genericPoint X
  have hη (j : F) : i η ∈ Proj.basicOpen A (f j).val :=
    (genericPoint_specializes j.val).mem_open (V j).isOpen (mem j)
  obtain ⟨t,ht⟩ := cov η
  let H (j : F) : Rat X := ((pull_unit A i (f j) (f t) η ht).mpr (hη j)).unit
  apply twist l V (fun j => j.val) H le cov
  intro a b z hz
  refine ⟨pull A i (f a) (f b) z hz,?_,pull_unit A i _ _ z hz⟩
  rw [pull_generic A i _ _ z hz (hη b)]
  have e : pull A i (f a) (f b) η (hη b) * (H b).val = (H a).val := by
    change (i.stalkMap η).hom (value A (f a) (f b) _ _) *
      (i.stalkMap η).hom (value A (f b) (f t) _ _) =
      (i.stalkMap η).hom (value A (f a) (f t) _ _)
    rw [← map_mul,cocycle]
  apply (H b).isUnit.mul_left_inj.mp
  rw [e,← Units.val_mul,div_mul_cancel]

end Bertini.Forms

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {P : Scheme.{0}} (p : P ⟶ Spec (.of k))

/-- H4 に使う Bertini。準射影性、滑らかさ、準コンパクト性は Source に含まれる。 -/
theorem bertini [CharZero k] : (system p).Bertini := by
  intro W L
  change Source p at W
  change Line W.Y at L
  have : CompactSpace W.Y := QuasiCompact.compactSpace_of_compactSpace (W.f ≫ p)
  obtain ⟨m,i,hi,_⟩ := W.qp
  obtain ⟨A,hLA,hA⟩ := Bertini.Forms.generated_pair
    (MvPolynomial.homogeneousSubmodule (Fin (m+1)) k) i L
  obtain ⟨ds,hds⟩ := Bertini.cut (W:=W) hLA
  obtain ⟨es,hes⟩ := Bertini.cut (W:=W) hA
  exact ⟨A,ds,es,hds,hes⟩

#check @bertini
#print axioms bertini
end H4.LM
end
