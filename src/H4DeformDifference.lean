import H4DeformBase

/-! # Correction differences along a supplied relative weak factorisation

We work directly in `Pencil.Chain`, since a single step may have several
exceptional primes. No characteristic-zero factorisation existence is asserted.
-/
open AlgebraicGeometry CategoryTheory TopologicalSpace WeakFactorisation
open H4.LM H4.LM.Truncated H4.Stacks433 H4.Stacks433.A3 H4.Work.T06
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {Y Z : Source p}

def AllExceptionalCharts (p : P ⟶ Spec (.of k)) : Prop :=
  ∀ (V : Source p) (D J : V.Y.IdealSheafData), IsSNCCentre D J → ¬ IsEffectiveCartier J →
    ∀ (M : Source p) (π : M.Y ⟶ total V), (π ≫ (ambient V).f) = M.f →
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π (centreIdeal V J) →
      ExceptionalCharts V J M π

theorem weak_chain (charts : AllExceptionalCharts p) (φ : Y.Y ⟶ Z.Y)
    (hover : (φ ≫ Z.f) = Y.f) {I : Z.Y.IdealSheafData} {D : Closeds Z.Y}
    (small : ∃ x : Z.Y, x ∉ (D : Set Z.Y) ∪ (I.support : Set Z.Y))
    (wf : IsWeakFactorisation φ I D) :
    Chain {w | B.ParityPencil.Projective w} ⟨Y,[]⟩ ⟨Z,[]⟩ := by
  obtain ⟨l,V,v,⟨e,he⟩,last,reg,bl,step⟩ := wf
  let W : Fin (l+1) → Source p := fun j => Relative.model Z (v j) small (reg j) (bl j)
  let w : Fin (l+1) → Decorated p := fun j => ⟨W j,[]⟩
  let S : Set (Decorated p) := {x | B.ParityPencil.Projective x}
  have start : Chain S (w 0) ⟨Y,[]⟩ := by
    refine .rel _ _ (.iso ⟨e,?_,.nil⟩)
    change (e.hom ≫ Y.f) = (v 0 ≫ Z.f)
    rw [← hover,← Category.assoc,he]
  have finish : Chain S (w (Fin.last l)) ⟨Z,[]⟩ := by
    have : IsIso (v (Fin.last l)) := last
    exact .rel _ _ (.iso ⟨asIso (v (Fin.last l)),rfl,.nil⟩)
  have along (j m : Fin (l+1)) (g : V j ⟶ V m) (hg : (g ≫ v m) = v j)
      {O : Set (V m)} (hb : IsSNCCentreBlowup g (preimageCloseds (v m) D) O) :
      Chain S (w j) (w m) := by
    obtain ⟨J,hJ,hc,_⟩ := hb
    have ho : (g ≫ (W m).f) = (W j).f := by
      change (g ≫ v m ≫ Z.f) = (v j ≫ Z.f)
      rw [← Category.assoc,hg]
    exact projective_chain (U := W j) (V := W m) g ho hJ hc (charts (W m) _ J hc) []
  have seq (j : Fin (l+1)) : Chain S (w 0) (w j) := by
    induction j using Fin.induction with
    | zero => exact .refl _
    | succ j ih =>
      refine .trans _ _ _ ih ?_
      rcases step j with ⟨g,hg,_,hb⟩ | ⟨g,hg,_,hb⟩
      · exact .symm _ _ (along _ _ g hg hb)
      · exact along _ _ g hg hb
  exact .trans _ _ _ (.symm _ _ start) (.trans _ _ _ (seq (Fin.last l)) finish)

variable [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- A single witness in degree `d+3` works for all three components and for
any choice of cotangent models. This does not use the kernel formula. -/
theorem chain_difference (M : H4.Work.T06.Models p) {d : ℤ} (hy : Corrected.codim Y = d)
    (hz : Corrected.codim Z = d) (h : Chain {w | B.ParityPencil.Projective w} ⟨Y,[]⟩ ⟨Z,[]⟩) :
    let C := corrected (chernData M).terms
    ∃ γ : C.M (d + 3), C.gen Y - C.gen Z = C.v γ.val := by
  rw [EulerGeometry.model_data M (Cotangent.models p)]
  let H := A6.intersection (p := p) d
  let F := H.specialization
  have vanish : ∀ w ∈ {x : Decorated p | B.ParityPencil.Projective x}, val F w = 0 := by
    intro w hw
    change (system p).lift (Intersection.value _ d) H.additive ((system p).gen w) = 0
    exact ((system p).lift_gen _ H.additive w).trans
      ((QuotientAddGroup.eq_zero_iff _).mpr (B.ParityPencil.Projective.multiples hw d))
  have eq := invariant F vanish h
  change F.apply ((system p).gen ((system p).bare Y)) =
    F.apply ((system p).gen ((system p).bare Z)) at eq
  rw [F.bare,F.bare,if_pos hy,if_pos hz] at eq
  let C := corrected (chernData (Cotangent.models p)).terms
  have diff : C.gen Y - C.gen Z ∈ C.multiples d := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_sub,sub_eq_zero]
    exact eq
  obtain ⟨γ,hγ,e⟩ := diff
  exact ⟨⟨γ,hγ⟩,e.symm⟩

/-- The degree-one generator of the correction difference. Both factorisations
and the exceptional projective charts are still explicit inputs. -/
theorem eq8_degree_one (M : H4.Work.T06.Models p) (r : Resolution p)
    (charts : AllExceptionalCharts p) (hy : Corrected.codim Y = 2) (hd : Y.degree = 1)
    {W : Source p} (left : Relative.Factors W Y) (right : Relative.Factors W (r.model Y.image)) :
    let C := corrected (chernData M).terms
    ∃ γ : C.M 5, C.gen Y - Y.degree • C.gen (r.model Y.image) = C.v γ.val := by
  have compare (A : Source p) (h : Relative.Factors W A) :
      Chain {w | B.ParityPencil.Projective w} ⟨W,[]⟩ ⟨A,[]⟩ := by
    obtain ⟨g,I,hg,hb,wf⟩ := h
    exact weak_chain (Y := W) (Z := A) charts g hg (Relative.off_center (U := W) (V := A) hb) wf
  have hz := (codim_model r Y.image).trans ((pointCodim_image Y (hd.symm ▸ one_ne_zero)).trans hy)
  have h := chain_difference (Y := Y) (Z := r.model Y.image) M hy hz
    (.trans _ _ _ (.symm _ _ (compare Y left)) (compare (r.model Y.image) right))
  intro C
  rw [hd,one_smul]
  obtain ⟨γ,hγ⟩ := h
  exact ⟨γ,hγ⟩

#check @chain_difference
#check @eq8_degree_one
#print axioms weak_chain
#print axioms chain_difference
#print axioms eq8_degree_one
end H4.LM.Corrected.Pencil.Deformation
