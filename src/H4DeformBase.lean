import H4DeformChain
import H4BProjective

/-! # The base of each exceptional component and positivity of the fibre dimension -/
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open H4.LM H4.LM.LogModel H4.Generic.Cycles Desingularization.Blowup
open H4.Stacks433 H4.Work.T06
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {M U V : Source p}

private theorem dim_blowup (J : V.Y.IdealSheafData) {π : M.Y ⟶ total V}
    (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J)) : M.dim = V.dim + 1 := by
  have := LocallyOfFiniteType.isLocallyNoetherian ((ambient V).f ≫ p)
  have hn : ((centreIdeal V J).support : Set (total V)) ≠ Set.univ := by
    intro e
    exact (zeroPrime V).generic_away (centre_support_le V J
      (show genericPoint (total V) ∈ ((centreIdeal V J).support : Set (total V)) by rw [e]; trivial))
  obtain ⟨_,W,_,hd,hi⟩ := isIntegral_and_exists_dense_isIso_restrict _ _ π _ hπ hn
  have : Nonempty (π ⁻¹ᵁ W).toScheme := hd.nonempty.to_subtype
  have := isIntegral_of_isOpenImmersion (π ⁻¹ᵁ W).ι
  rw [← ambient_dim V]
  unfold Source.dim
  rw [genericHeightOpen (M.f ≫ p) (π ⁻¹ᵁ W).ι,
    genericHeightOpen ((ambient V).f ≫ p) ((π ∣_ W) ≫ W.ι)]

/-- Reducedness of the prime turns containment of supports into a lift to the centre. -/
theorem exceptional_map {J : V.Y.IdealSheafData} {π : M.Y ⟶ total V}
    (e : Prime M) (he : Set.range e.c.i ⊆
      ((exceptionalIdeal π (centreIdeal V J)).support : Set M.Y)) :
    ∃ r : e.c.D.Y ⟶ J.subscheme, (r ≫ J.subschemeι) = (e.c.i ≫ π ≫ down V) := by
  let f := e.c.i ≫ π ≫ down V
  have h : J.subschemeι.ker ≤ f.ker := by
    rw [J.ker_subschemeι, ← Scheme.Hom.ker_comp_of_isIso (𝟙 _) f,
      Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot_of_isIso,
      Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff,
      ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
    refine top_unique fun x _ => ?_
    have hx := he (Set.mem_range_self x)
    change e.c.i x ∈ ((centreIdeal V J).comap π).support at hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    have le : J.comap (down V) ≤ centreIdeal V J := by rw [centreIdeal_eq_sup]; exact le_sup_right
    have hm := Scheme.IdealSheafData.support_antitone le
      (show π (e.c.i x) ∈ (centreIdeal V J).support from hx)
    rw [Scheme.IdealSheafData.support_comap] at hm
    exact hm
  exact ⟨_, IsClosedImmersion.lift_fac J.subschemeι f h⟩

variable [CharZero k] {D J : V.Y.IdealSheafData} {π : M.Y ⟶ total V}

/-- The image lies in a clopen component of the smooth centre. Its dimension is
strictly less than the dimension of the exceptional prime, without a bundle hypothesis. -/
theorem exceptional_base {g : U.Y ⟶ V.Y} (hb : WeakFactorisation.IsBlowup g J)
    (hc : WeakFactorisation.IsSNCCentre D J) (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J))
    (hover : (π ≫ (ambient V).f) = M.f) (e : Prime M)
    (he : Set.range e.c.i ⊆ ((exceptionalIdeal π (centreIdeal V J)).support : Set M.Y)) :
    ∃ (Z : Source p) (i : Z.Y ⟶ J.subscheme) (r : e.c.D.Y ⟶ Z.Y),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧ (i ≫ J.subschemeι ≫ V.f) = Z.f ∧
      (r ≫ i ≫ J.subschemeι) = (e.c.i ≫ π ≫ down V) ∧ (r ≫ Z.f) = e.c.D.f ∧ Z.dim < e.c.D.dim := by
  obtain ⟨f,hf⟩ := exceptional_map (V := V) (M := M) (J := J) (π := π) e he
  have hs := smooth_of_snc (V.f ≫ p) hc
  let C := irreducibleComponent (f (genericPoint e.c.D.Y))
  have hC : C ∈ irreducibleComponents J.subscheme := irreducibleComponent_mem_irreducibleComponents _
  have hcl := isClopen_irreducibleComponent_of_smooth _ hs hC
  let A : J.subscheme.Opens := ⟨C,hcl.isOpen⟩
  have hi : IsClosedImmersion A.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [A.range_ι]; exact hcl.isClosed)
  have hr : Set.range f ⊆ Set.range A.ι := by
    rw [A.range_ι]
    rintro _ ⟨x,rfl⟩
    exact ((genericPoint_specializes x).map f.continuous).mem_closed hcl.isClosed
      mem_irreducibleComponent
  let r := IsOpenImmersion.lift A.ι f hr
  have hri : (r ≫ A.ι) = f := IsOpenImmersion.lift_fac _ _ _
  let j := A.ι ≫ J.subschemeι
  have hj : IsClosedImmersion j := by unfold j; infer_instance
  have sm : Smooth (j ≫ V.f ≫ p) := by unfold j; rw [Category.assoc]; infer_instance
  have : IrreducibleSpace A.toScheme := Subtype.irreducibleSpace hC.1
  have := isReduced_of_smooth (j ≫ V.f ≫ p)
  have := isIntegral_of_irreducibleSpace_of_isReduced A.toScheme
  let Z : Source p := {
    Y := A.toScheme
    f := j ≫ V.f
    smooth := by rw [Category.assoc]; exact sm
    compact := by rw [Category.assoc]; infer_instance
    qp := by
      obtain ⟨n,l,hl,h⟩ := V.qp
      exact ⟨n,j ≫ l,inferInstance,by simp only [Category.assoc,h]⟩ }
  have hrj : (r ≫ j) = (e.c.i ≫ π ≫ down V) := by unfold j; rw [← Category.assoc,hri,hf]
  refine ⟨Z,A.ι,r,inferInstance,hi,(Category.assoc _ _ _).symm,hrj,?_,?_⟩
  · change (r ≫ j ≫ V.f) = _
    rw [← Category.assoc, hrj]
    simp only [Category.assoc]
    change (e.c.i ≫ π ≫ (ambient V).f) = _
    rw [hover, e.c.overBase]
  · obtain ⟨x,hx⟩ := Relative.off_center (U := U) (V := V) hb
    have hη : j (genericPoint Z.Y) ≠ genericPoint V.Y := by
      intro eq
      have hmem : j (genericPoint Z.Y) ∈ (J.support : Set V.Y) := by
        rw [← J.range_subschemeι]
        exact Set.mem_range_self _
      rw [eq] at hmem
      exact hx (.inr ((genericPoint_specializes x).mem_closed J.support.isClosed hmem))
    have lt : j (genericPoint Z.Y) < genericPoint V.Y :=
      ⟨genericPoint_specializes _,fun h => hη (Specializes.antisymm h (genericPoint_specializes _)).eq⟩
    have dim := Order.height_strictMono lt (by
      rw [← height_closed]; exact lt_top_iff_ne_top.mpr Z.finiteDim)
    rw [← height_closed, ← ENat.natCast_toNat Z.finiteDim, ← ENat.natCast_toNat V.finiteDim] at dim
    have hdim : Z.dim < V.dim := by exact_mod_cast dim
    have h1 := e.c.codim
    rw [dim_blowup (M := M) (V := V) J hπ] at h1
    omega

theorem bundle_over {Z Y : Source p} (r : Y.Y ⟶ Z.Y) (hr : (r ≫ Z.f) = Y.f)
    (lt : Z.dim < Y.dim) (l : Line Y.Y) {n : ℕ}
    (charts : Fiber.Charts (Z.f ≫ p) r (frames l) n) (ls : List (Line Z.Y)) :
    B.ParityPencil.Projective ⟨Y,ls.map (Line.pull r)⟩ := by
  have : IsProper r := charts.property _ inferInstance
  have : Smooth r := charts.property _ (Cotangent.smooth_projective k n)
  let W := overSource (W := Z) (Y := Y) r hr
  have : Smooth W.f := (inferInstance : Smooth r)
  have : GeometricallyIntegral W.f := charts.integral
  have dim : Y.dim = Z.dim + n := Fiber.relative_dim W l charts
  exact B.ParityPencil.Projective.of_over (A := Z) (Z := Y) r hr l charts (by omega) ls

/-- Remaining local geometry: projective charts with a common hyperplane line on
one exceptional component over the corresponding component of the centre. -/
def ExceptionalCharts (V : Source p) (J : V.Y.IdealSheafData) (M : Source p)
    (π : M.Y ⟶ total V) : Prop :=
  ∀ (e : Prime M) (C : Set (exceptionalIdeal π (centreIdeal V J)).subscheme),
    C ∈ irreducibleComponents (exceptionalIdeal π (centreIdeal V J)).subscheme →
    Set.range e.c.i = (exceptionalIdeal π (centreIdeal V J)).subschemeι '' C →
    ∀ (Z : Source p) (i : Z.Y ⟶ J.subscheme) (r : e.c.D.Y ⟶ Z.Y),
      IsOpenImmersion i → IsClosedImmersion i → (i ≫ J.subschemeι ≫ V.f) = Z.f →
      (r ≫ i ≫ J.subschemeι) = (e.c.i ≫ π ≫ down V) → (r ≫ Z.f) = e.c.D.f →
      Z.dim < e.c.D.dim → ∃ (l : Line e.c.D.Y) (n : ℕ), Fiber.Charts (Z.f ≫ p) r (frames l) n

theorem projective_chain (g : U.Y ⟶ V.Y) (hg : (g ≫ V.f) = U.f)
    (hb : WeakFactorisation.IsBlowup g J) (hc : WeakFactorisation.IsSNCCentre D J)
    (charts : ¬ WeakFactorisation.IsEffectiveCartier J → ∀ (M : Source p) (π : M.Y ⟶ total V),
      (π ≫ (ambient V).f) = M.f → IsBlowupAlongIdealSheaf π (centreIdeal V J) →
      ExceptionalCharts V J M π) (ls : List (Line V.Y)) :
    Chain {w | B.ParityPencil.Projective w} ⟨U,ls.map (Line.pull g)⟩ ⟨V,ls⟩ := by
  by_cases h : WeakFactorisation.IsEffectiveCartier J
  · exact chain_of_changes (Relative.cartier (U := U) (V := V) hg hb h ls)
  obtain ⟨M,π,hover,hπ⟩ := ambient_of_snc V hc
  apply blowup_chain (M := M) (U := U) (V := V) g hg hb hc hπ hover ls
  intro e C hC he
  have hs : Set.range e.c.i ⊆ ((exceptionalIdeal π (centreIdeal V J)).support : Set M.Y) := by
    rw [he, ← Scheme.IdealSheafData.range_subschemeι]
    exact Set.image_subset_range _ _
  obtain ⟨Z,i,r,hi,hj,hiZ,hr,hrZ,lt⟩ :=
    exceptional_base (M := M) (U := U) (V := V) hb hc hπ hover e hs
  obtain ⟨l,n,c⟩ := charts h M π hover hπ e C hC he Z i r hi hj hiZ hr hrZ lt
  have eq : ls.map (Line.pull (e.c.i ≫ π ≫ down V)) =
      (ls.map (Line.pull (i ≫ J.subschemeι))).map (Line.pull r) := by
    rw [← hr, List.map_map]
    exact List.map_congr_left fun a _ => Line.pull_comp _ _ a
  rw [eq]
  exact bundle_over (Z := Z) (Y := e.c.D) r hrZ lt l c _

#check @exceptional_base
#check @projective_chain
#print axioms exceptional_base
#print axioms bundle_over
#print axioms projective_chain
end H4.LM.Corrected.Pencil.Deformation
