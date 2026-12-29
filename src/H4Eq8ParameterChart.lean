import H4DeformCentre

/-! # The parameter chart of a pencil, including nonreduced test schemes -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM H4.LM.Segre H4.LM.ProjectiveIdeal H4.Generic.Cycles
open H4.Work.FlagProbe.Plane H4.Work.T04.Hyperplane
namespace H4.LM.Corrected.Pencil.Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P S T : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {V : Source p} {f g : T ⟶ total V} {t : Γ(T,⊤)}

def Parameter (f : T ⟶ total V) (t : Γ(T,⊤)) : Prop :=
  ∃ a : T ⟶ Spec (.of (RingAt k (0 : Fin 2))),
    f ≫ₘ param V = a ≫ₘ chart k (0 : Fin 2) ∧ coord a 1 = t

theorem Parameter.comp (h : Parameter f t) (b : S ⟶ T) : Parameter (b ≫ₘ f) (b.appTop t) := by
  obtain ⟨a,e,rfl⟩ := h
  exact ⟨b ≫ₘ a, by rw [Category.assoc,e,Category.assoc],coord_comp ..⟩

theorem Parameter.ext (h : Parameter f t) (h' : Parameter g t)
    (e : f ≫ₘ down V = g ≫ₘ down V) : f = g := by
  obtain ⟨a,ha,va⟩ := h
  obtain ⟨b,hb,vb⟩ := h'
  apply pullback.hom_ext e
  change f ≫ₘ param V = g ≫ₘ param V
  have eq : a = b := by
    apply chart_ext
    · rw [← Category.assoc,← ha,← Category.assoc b,← hb,Category.assoc,Category.assoc]
      have cond : param V ≫ₘ projectiveMap k 1 = down V ≫ₘ V.f ≫ₘ p := pullback.condition.symm
      rw [cond,← Category.assoc,e,Category.assoc]
    intro l
    fin_cases l
    · exact (coord_self a).trans (coord_self b).symm
    · exact va.trans vb.symm
  rw [ha,hb,eq]

theorem parameter_exists (v : T ⟶ V.Y) (s : Γ(T,⊤)) :
    ∃ a : T ⟶ total V, a ≫ₘ down V = v ∧ Parameter a s := by
  let r : Fin 2 → Γ(T,⊤) := ![1,s]
  let a := make (v ≫ₘ V.f ≫ₘ p) r (i := 0) rfl
  have e : v ≫ₘ V.f ≫ₘ p = (a ≫ₘ chart k (0 : Fin 2)) ≫ₘ projectiveMap k 1 := by
    rw [Category.assoc,make_base]
  exact ⟨pullback.lift _ _ e,pullback.lift_fst ..,a,pullback.lift_snd ..,coord_make _ r _ 1⟩

theorem Parameter.zero (h : Parameter f t) : t = 0 ↔ f = f ≫ₘ down V ≫ₘ zeroSection V := by
  obtain ⟨a,e,rfl⟩ := h
  constructor
  · intro hz
    apply pullback.hom_ext
    · change f ≫ₘ down V = (f ≫ₘ down V ≫ₘ zeroSection V) ≫ₘ down V
      rw [Category.assoc,Category.assoc,zeroSection_down,Category.comp_id]
    let β := dropLast k (0 : I 0) a ≫ₘ chart k (0 : I 0)
    have eq : f ≫ₘ param V = β ≫ₘ incl k 0 := by
      rw [e]
      change a ≫ₘ chart k (0 : I 0).castSucc = _
      rw [← back k (0 : I 0) a hz,Category.assoc,← chart_incl]
      simp only [β,Category.assoc]
    change f ≫ₘ param V = (f ≫ₘ down V ≫ₘ zeroSection V) ≫ₘ param V
    rw [Category.assoc,Category.assoc,zeroSection_param,eq,through_zero]
    have base : β ≫ₘ projectiveMap k 0 = f ≫ₘ down V ≫ₘ V.f ≫ₘ p := by
      rw [← over_base k 0,← Category.assoc,← eq,Category.assoc]
      exact congrArg (f ≫ₘ ·) pullback.condition.symm
    rw [base]
    simp only [Category.assoc]
  · intro hf
    apply vanishes k (0 : I 1) a (f ≫ₘ down V ≫ₘ V.f ≫ₘ p ≫ₘ pointZero)
    rw [← e]
    conv_lhs => lhs; rw [hf]
    simp only [Category.assoc,zeroSection_param,zeroPoint]

/-- Pullback of the ideal of the zero fibre, not just its support. -/
theorem Parameter.ideal (h : Parameter f t) :
    (zeroSection V).ker.comap f = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}) := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  apply H4.Work.T05.OnFiber.Compactification.Faces.ker_eq
  · apply (h.comp (pullback.fst f (zeroSection V))).zero.mpr
    rw [pullback.condition,Category.assoc,← Category.assoc (zeroSection V),zeroSection_down,Category.id_comp]
  intro R b hb
  have e := (h.comp b).zero.mp hb
  let c := pullback.lift b ((b ≫ₘ f) ≫ₘ down V)
    (show b ≫ₘ f = ((b ≫ₘ f) ≫ₘ down V) ≫ₘ zeroSection V by rw [Category.assoc (b ≫ₘ f)]; exact e)
  exact ⟨c,pullback.lift_fst ..,fun l hl => (cancel_mono (pullback.fst f (zeroSection V))).mp
    (hl.trans (pullback.lift_fst ..).symm)⟩

theorem Parameter.global [IsAffine T] (h : Parameter f t) :
    globalIdeal ((zeroSection V).ker.comap f) = Ideal.span {t} := by
  rw [h.ideal,globalIdeal,Scheme.IdealSheafData.ofIdealTop_ideal]
  simp [Ideal.map_span]

#print axioms Parameter.comp
#print axioms Parameter.ext
#print axioms parameter_exists
#print axioms Parameter.zero
#print axioms Parameter.ideal
#print axioms Parameter.global
end H4.LM.Corrected.Pencil.Deformation
end
