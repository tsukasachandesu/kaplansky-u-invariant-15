import H4DeformTuple

/-! # The base ideal of a prescribed field-valued projective point -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open Segre ProjectiveIdeal ProjectiveBaseChange HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {m n : ℕ} {X Y : Scheme.{0}}

variable {K : Type} [Field K]

theorem point_chart (f : Spec (.of K) ⟶ projectiveSpace k m) :
    ∃ (i : Fin (m+1)) (a : Spec (.of K) ⟶ Spec (.of (RingAt k i))), f = a ≫ₘ chart k i := by
  let x := genericPoint (Spec (.of K))
  obtain ⟨i,z,hz⟩ := (chartOpenCover k m).exists_eq (f x)
  have h : Set.range f ⊆ Set.range (chart k i) := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y x]
    exact ⟨z,hz⟩
  exact ⟨i,_,(IsOpenImmersion.lift_fac _ _ h).symm⟩

theorem avoid {J : X.IdealSheafData} (z : Spec (.of K) ⟶ X) (x : Spec (.of K))
    (c : Γ(Spec (.of K),⊤)) (hc : c ≠ 0) (h : c ∈ globalIdeal (J.comap z)) : z x ∉ J.support := by
  intro hx
  have he := ((J.comap z).mem_support_iff_ideal_le_primeIdealOf
    (isAffineOpen_top _) (show x ∈ (⊤ : (Spec (.of K)).Opens) from trivial)).mp
    (Scheme.IdealSheafData.mem_support_comap.mpr hx) h
  let e := Scheme.ΓSpecIso (.of K)
  have hu : IsUnit (e.hom.hom c) := isUnit_iff_ne_zero.mpr (by
    intro hz
    apply hc
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    exact hz.trans (map_zero e.hom.hom).symm)
  have hv := hu.map e.inv.hom
  change IsUnit ((e.hom ≫ₘ e.inv).hom c) at hv
  rw [Iso.hom_inv_id] at hv
  exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ he hv)

theorem projective_center (q : X ⟶ Spec (.of k)) (hq : QuasiProjective q)
    (x : Spec (.of K) ⟶ X) [SurjectiveOnStalks x]
    (v : Spec (.of K) ⟶ projectiveSpace k n) (hv : v ≫ₘ projectiveMap k n = x ≫ₘ q) :
    ∃ I : X.IdealSheafData, (∀ t, x t ∉ I.support) ∧
      ∀ {Y : Scheme.{0}} (g : Y ⟶ X), IsLocallyGeneratedByNonZeroDivisor (I.comap g) →
      ∃ u : Y ⟶ projectiveSpace k n, u ≫ₘ projectiveMap k n = g ≫ₘ q ∧
        (∀ z : Spec (.of K) ⟶ Y, z ≫ₘ g = x → z ≫ₘ u = v) ∧
        ∀ [NoetherianSpace Y] (_ : IsBlowupAlongIdealSheaf g I)
          (w : g ≫ₘ q = u ≫ₘ projectiveMap k n), IsImmersion (pullback.lift g u w) := by
  obtain ⟨m,j,hj,w⟩ := hq
  obtain ⟨i,a,ha⟩ := point_chart (x ≫ₘ j)
  obtain ⟨l,b,hb⟩ := point_chart v
  have : SurjectiveOnStalks (a ≫ₘ chart k i) := by rw [← ha]; infer_instance
  have : SurjectiveOnStalks a := SurjectiveOnStalks.of_comp a (chart k i)
  obtain ⟨c,t,ht,e⟩ := common_denominator a (coord b)
  obtain ⟨d,F,hF,eF⟩ := equal_degree c
  obtain ⟨J,hJ⟩ := tuple_center F hF
  let I := J.comap j
  let E : Equations q I := ⟨m,n,d,j,w,F,hF,by
    intro T _ f i' a' ha'
    unfold I
    rw [← Scheme.IdealSheafData.comap_comp,ha',hJ]⟩
  refine ⟨I,fun y => avoid x y t ht ?_,?_⟩
  · unfold I
    rw [← Scheme.IdealSheafData.comap_comp,ha,hJ]
    exact Ideal.subset_span ⟨l,by dsimp only; rw [eF,e,coord_self,mul_one]⟩
  intro Y g hg
  obtain ⟨u,hu,prop⟩ := E.toProjective g hg
  refine ⟨u,hu,?_,fun {_} hb _ => prop.graph_immersion hb hu⟩
  intro z hz
  obtain ⟨r,b',hr⟩ := point_chart (z ≫ₘ u)
  rw [hr,hb]
  symm
  apply chart_eq
  · rw [← Category.assoc,← hb,hv,← Category.assoc,← hr,Category.assoc,hu,← Category.assoc,hz]
  intro s
  have hh := prop z a (by rw [← Category.assoc,hz]; exact ha) b' hr s
  change Segre.read a (dehom k i (F s)) = Segre.read a (dehom k i (F r)) * coord b' s at hh
  rw [eF,eF,e,e,mul_assoc] at hh
  exact mul_left_cancel₀ ht hh

#print axioms point_chart
#print axioms projective_center
end H4.LM.Corrected.Pencil.Deformation
end
