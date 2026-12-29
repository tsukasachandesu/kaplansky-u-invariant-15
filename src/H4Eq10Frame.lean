import H4Eq10Rows
import H4BertiniSections

/-! # 有限列をアフィン開の一つの枠で読み、指定した切断で正規化する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing H4.LM H4.LM.Bertini
open H4.Generic.Cycles
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000
variable {μ σ ι k : Type} [Field k] {X : Scheme.{0}} {L : Line X} {s : μ → Values X}
open TopologicalSpace

theorem germ_scalars (p : X ⟶ Spec (.of k)) (U : X.Opens) (z : X) (hz : z ∈ U) :
    (X.presheaf.germ U z hz).hom.comp (scalars p U) = κ p z := by
  ext r
  let t := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) r
  exact X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) z hz t

variable [Fintype μ]

theorem frame (hs : ∀ j, L.IsSection (s j)) (x : X) (D : X.Opens) (hd : x ∈ D) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ U.1 ≤ D ∧ ∃ f : μ → Γ(X,U.1),
      ∀ (z : X) (hz : z ∈ U.1) (i : μ),
        X.presheaf.germ U.1 z hz (f i) = s i z * ((L.frame x z)⁻¹).val := by
  choose V hv t ht using fun i => hs i x
  have h : x ∈ (⨅ i, V i) ⊓ D := by
    refine ⟨?_,hd⟩
    change x ∈ ((⨅ i, V i : X.Opens) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hv
  obtain ⟨U,ha,hx,hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens h
  have le (i : μ) : U ≤ V i := hle.trans (inf_le_left.trans (iInf_le _ i))
  refine ⟨⟨U,ha⟩,hx,hle.trans inf_le_right,fun i => X.presheaf.map (homOfLE (le i)).op (t i),?_⟩
  intro z hz i
  exact (X.presheaf.germ_res_apply (homOfLE (le i)) z hz _).trans (ht i z _)

omit [Fintype μ] in
theorem affine_unit (U : X.affineOpens) (f : Γ(X,U.1))
    (h : ∀ z (hz : z ∈ U.1), IsUnit (X.presheaf.germ U.1 z hz f)) : IsUnit f := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra ne
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ ne
  let y : PrimeSpectrum Γ(X,U.1) := ⟨m,hm.isPrime⟩
  have hy : U.2.fromSpec y ∈ U.1 := by
    change y ∈ U.2.fromSpec ⁻¹ᵁ U.1
    rw [U.2.fromSpec_preimage_self]; trivial
  have hmem : y ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen f := (X.mem_basicOpen _ _ hy).mpr (h _ hy)
  rw [U.2.fromSpec_preimage_basicOpen,PrimeSpectrum.mem_basicOpen] at hmem
  exact hmem (le (Ideal.subset_span (Set.mem_singleton _)))

theorem normalized (hs : ∀ j, L.IsSection (s j)) (j : μ) (x : X) (hj : IsUnit (s j x)) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ f : μ → Γ(X,U.1), f j = 1 ∧
      ∀ (z : X) (hz : z ∈ U.1), ∃ u : (LocalRing z)ˣ, ∀ i,
        X.presheaf.germ U.1 z hz (f i) = s i z * u.val := by
  obtain ⟨V,hv,t,ht⟩ := hs j x
  have h : x ∈ X.basicOpen t := (X.mem_basicOpen _ _ hv).mpr (by rw [ht]; exact hj.mul (Units.isUnit _))
  obtain ⟨U,hx,le,f,hf⟩ := frame hs x _ h
  have un : IsUnit (f j) := affine_unit U _ (by
    intro z hz
    have hz' := X.basicOpen_le t (le hz)
    rw [hf]
    have m := (X.mem_basicOpen _ _ hz').mp (le hz)
    rw [ht] at m
    exact m)
  refine ⟨U,hx,fun i => f i * (un.unit⁻¹).val,Units.mul_inv un.unit,fun z hz =>
    ⟨(L.frame x z)⁻¹ * Units.map (X.presheaf.germ U.1 z hz).hom un.unit⁻¹,fun i => ?_⟩⟩
  rw [map_mul,hf,mul_assoc]
  rfl

#print axioms normalized
end H4.Stacks433.Eq10.Transverse
end
