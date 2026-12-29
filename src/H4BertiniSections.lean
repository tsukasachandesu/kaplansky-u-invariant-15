import H4BertiniDivisor

/-!
# 有限生成する切断から滑らかな切断を選ぶ

各点で有限個の切断に同じアフィン開を選び、基点のない方程式系にする。
有限部分被覆の係数多項式の積を避けることで、同じ係数が全ての開で使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace H4.LM.Bertini
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {X : Scheme.{0}} {k ι : Type} [Field k] (p : X ⟶ Spec (.of k))

abbrev Values (X : Scheme.{0}) := ∀ z : X, X.presheaf.stalk z

def Generated (l : Line X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → Values X),
    (∀ j, l.IsSection (s j)) ∧ ∀ x, ∃ j, IsUnit (s j x)

variable [Fintype ι] {l : Line X} {s : ι → Values X}

private theorem local_family (hs : ∀ j, l.IsSection (s j)) (gen : ∀ x, ∃ j, IsUnit (s j x))
    (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ f : ι → Γ(X,U.1),
      Ideal.span (Set.range f) = ⊤ ∧ ∀ (i : ι) (z : X) (hz : z ∈ U.1),
        X.presheaf.germ U.1 z hz (f i) = s i z * ((l.frame x z)⁻¹).val := by
  choose V hv t ht using fun i => hs i x
  obtain ⟨j,hj⟩ := gen x
  have h : x ∈ (⨅ i, V i) ⊓ X.basicOpen (t j) := by
    refine ⟨?_,(X.mem_basicOpen _ _ (hv j)).mpr ?_⟩
    · change x ∈ ((⨅ i, V i : X.Opens) : Set X)
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.mpr hv
    · rw [ht]
      exact hj.mul (Units.isUnit _)
  obtain ⟨U,ha,hx,hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens h
  have le (i : ι) : U ≤ V i := hle.trans (inf_le_left.trans (iInf_le _ i))
  let f (i : ι) := X.presheaf.map (homOfLE (le i)).op (t i)
  have e (i : ι) (z : X) (hz : z ∈ U) :
      X.presheaf.germ U z hz (f i) = X.presheaf.germ (V i) z (le i hz) (t i) :=
    X.presheaf.germ_res_apply (homOfLE (le i)) z hz _
  have aU : IsAffineOpen U := ha
  refine ⟨⟨U,aU⟩,hx,f,?_,fun i z hz => (e i z hz).trans (ht i z _)⟩
  by_contra hne
  obtain ⟨m,hm,hm'⟩ := Ideal.exists_le_maximal _ hne
  let y : PrimeSpectrum Γ(X,U) := ⟨m,hm.isPrime⟩
  have hy : aU.fromSpec y ∈ U := by
    change y ∈ aU.fromSpec ⁻¹ᵁ U
    rw [aU.fromSpec_preimage_self]; trivial
  have hmem : y ∈ aU.fromSpec ⁻¹ᵁ X.basicOpen (f j) := by
    rw [show y ∈ aU.fromSpec ⁻¹ᵁ X.basicOpen (f j) ↔ aU.fromSpec y ∈ X.basicOpen (f j)
      from Iff.rfl,X.mem_basicOpen _ _ hy,e,← X.mem_basicOpen]
    exact (hle hy).2
  rw [aU.fromSpec_preimage_basicOpen,PrimeSpectrum.mem_basicOpen] at hmem
  exact hmem (hm' (Ideal.subset_span (Set.mem_range_self j)))

def combine (s : ι → Values X) (b : ι → k) : Values X :=
  fun z => ∑ i, X.presheaf.germ ⊤ z trivial (scalars p ⊤ (b i)) * s i z

private theorem mix_germ (x : X) {U : X.affineOpens} (f : ι → Γ(X,U.1))
    (hf : ∀ i z (hz : z ∈ U.1), X.presheaf.germ U.1 z hz (f i) =
      s i z * ((l.frame x z)⁻¹).val) (b : ι → k) (z : X) (hz : z ∈ U.1) :
    let _ := (scalars p U.1).toAlgebra
    X.presheaf.germ U.1 z hz (mix f b) = combine p s b z * ((l.frame x z)⁻¹).val := by
  let _ := (scalars p U.1).toAlgebra
  have eq (r : k) : X.presheaf.germ U.1 z hz (algebraMap k Γ(X,U.1) r) =
      X.presheaf.germ ⊤ z trivial (scalars p ⊤ r) := by
    let t := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom r
    exact (X.presheaf.germ_res_apply (homOfLE (show U.1 ≤ ⊤ from le_top)) z hz t).trans
      (X.presheaf.germ_res_apply (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)) z trivial t).symm
  change X.presheaf.germ U.1 z hz (mix f b) = _
  simp only [mix,combine,map_sum,map_mul,eq,hf,Finset.sum_mul,mul_assoc]

/-- 有限点を避ける場合にも使う。ここでは滑らかさは要らない。 -/
theorem combine_section (hs : ∀ j, l.IsSection (s j)) (gen : ∀ x, ∃ j, IsUnit (s j x))
    (b : ι → k) : l.IsSection (combine p s b) := by
  intro x
  obtain ⟨U,hx,f,_,he⟩ := local_family hs gen x
  let _ := (scalars p U.1).toAlgebra
  exact ⟨U.1,hx,mix f b,mix_germ p x (U:=U) _ he b⟩

theorem smooth_section [IsIntegral X] [CompactSpace X] [CharZero k] [Smooth p] (h : Generated l) :
    ∃ t : Values X, l.IsSection t ∧ ∀ z, LocalEquation p t z := by
  classical
  obtain ⟨ι,inst,s,hs,gen⟩ := h
  let : Fintype ι := inst
  choose U hx f hf he using local_family hs gen
  have good (x : X) : ∃ P : MvPolynomial ι k, P ≠ 0 ∧
      ∀ b, MvPolynomial.eval b P ≠ 0 → ∀ z ∈ (U x).1, LocalEquation p (combine p s b) z := by
    have : Nonempty (U x).1 := ⟨⟨x,hx x⟩⟩
    let _ := (scalars p (U x).1).toAlgebra
    have : Algebra.Smooth k Γ(X,(U x).1) := smooth_scalars p (U x)
    obtain ⟨P,hP,hg⟩ := affine (k:=k) (f x) (hf x)
    refine ⟨P,hP,fun b hb z hz => ⟨U x,hz,mix (f x) b,(hg b hb).1,?_,?_⟩⟩
    · intro y hy
      rw [mix_germ p x (U:=U x) _ (he x) b y hy]
      exact Ideal.span_singleton_mul_right_unit (Units.isUnit _) _
    · rw [← spec_scalars,← Spec.map_comp]
      apply HasRingHomProperty.Spec_iff.mpr
      exact (hg b hb).2
  choose P hn hp using good
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x).1 : Set X))
    (fun x => (U x).1.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have nz : ∏ x ∈ F, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hn x)
  obtain ⟨b,hb⟩ : ∃ b, MvPolynomial.eval b (∏ x ∈ F, P x) ≠ 0 := by
    by_contra! none
    exact nz (MvPolynomial.funext fun b => by rw [none,map_zero])
  rw [map_prod,Finset.prod_ne_zero_iff] at hb
  refine ⟨combine p s b,fun x => ?_,fun z => ?_⟩
  · let _ := (scalars p (U x).1).toAlgebra
    exact ⟨(U x).1,hx x,mix (f x) b,mix_germ p x (U:=U x) _ (he x) b⟩
  · obtain ⟨x,hxF,hz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ z))
    exact hp x b (hb x hxF) z hz

#print axioms smooth_section
end H4.LM.Bertini
end
