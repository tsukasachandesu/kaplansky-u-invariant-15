import H4Eq8Dilation
import H4Eq8LineAction
import H4DeformInfinity

/-! # Nontrivial action on all exceptional primes for the deformation of an arbitrary centre -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open H4.LM H4.Generic.Cycles H4.Stacks433 H4.Stacks433.Homogeneous
open Desingularization.Blowup H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

omit [CharZero k] in
/-- At a fixed point the pulled-back row is read by the endomorphism of the stalk. -/
theorem fixed_row (τ : projectiveSpace k 1 ⟶ projectiveSpace k 1)
    {z : projectiveSpace k 1} (hz : τ z = z) (i : Fin 2) :
    fixedStalk hz (std (𝟙 (projectiveSpace k 1)) i z) = std τ i z := by
  let X := projectiveSpace k 1
  have tr (w : X) (e : z = w) : (X.presheaf.stalkCongr (.of_eq e)).hom (std (𝟙 X) i z) =
      std (𝟙 X) i w := by
    subst w
    simp [TopCat.Presheaf.stalkCongr]
  have r := std_read τ (𝟙 X)
  rw [Category.comp_id] at r
  rw [fixedStalk, CommRingCat.comp_apply, tr _ hz.symm, ← r]
  rfl

/-- Use the ratio of the two standard germs, independently of the chosen local frame. -/
theorem pencil_parameter (V : Source p) :
    let X := projectiveSpace k 1
    let z := zeroPoint (k := k) (IsLocalRing.closedPoint k)
    ∃ τ : X ⟶ X, IsIso τ ∧ τ ≫ₘ projectiveMap k 1 = projectiveMap k 1 ∧
      zeroPoint ≫ₘ τ = zeroPoint ∧ Homogeneous.Same (twiceAt 1 (std (𝟙 X))) (std τ) ∧
      ∃ (hz : τ z = z) (a : X.presheaf.stalk z),
        ¬IsUnit a ∧ fixedStalk hz a = 2 * a ∧
        ∀ sp : param V (genericPoint (total V)) ⤳ z, IsUnit (X.presheaf.stalkSpecializes sp a) := by
  intro X z
  obtain ⟨τ,hi,hk,hz,h⟩ := dilation k
  have fix : τ z = z := by
    unfold z
    rw [← Scheme.Hom.comp_apply, hz]
  let s := std (𝟙 X)
  have bad : ¬IsUnit (s 1 z) := fun u =>
    avoid_last k 0 (pointZero (IsLocalRing.closedPoint k)) ((nonvanishing (𝟙 X) 1 z).mp u)
  have h0 : IsUnit (s 0 z) := by
    obtain ⟨i,ui⟩ := std_spans (𝟙 X) z
    fin_cases i
    · exact ui
    · exact (bad ui).elim
  let a := s 1 z * (h0.unit⁻¹).val
  have ae : a * s 0 z = s 1 z := by
    change s 1 z * (h0.unit⁻¹).val * h0.unit.val = s 1 z
    rw [mul_assoc, Units.inv_mul, mul_one]
  refine ⟨τ,hi,hk,hz,h,fix,a,fun unit => bad (ae ▸ unit.mul h0),?_,?_⟩
  · obtain ⟨u,hu⟩ := h.symm z
    have e0 : fixedStalk fix (s 0 z) = u.val * s 0 z := by
      rw [show s = std (𝟙 X) from rfl, fixed_row, hu]; rfl
    have e1 : fixedStalk fix (s 1 z) = u.val * (2 * s 1 z) := by
      rw [show s = std (𝟙 X) from rfl, fixed_row, hu]; rfl
    have eq := congrArg (fixedStalk fix).hom ae
    rw [map_mul, e0, e1] at eq
    apply (u.isUnit.mul h0).mul_right_cancel
    rw [eq, ← ae]
    ring
  · intro sp
    let t := infinitySection V (genericPoint V.Y)
    have ht : t ∈ patch (param V) 1 := by
      obtain ⟨j,hj⟩ := exists_chart (param V) t
      fin_cases j
      · exact (infinity_not_zero V _ hj).elim
      · exact hj
    have hu : IsUnit (s 1 (param V (genericPoint (total V)))) :=
      (nonvanishing (𝟙 X) 1 _).mpr ((genericPoint_specializes t).mem_open (patch (param V) 1).isOpen ht)
    have gen := H4.Work.T04.Moving.unit_germ (std_regular (𝟙 X) 1) sp hu
    change IsUnit ((X.presheaf.stalkSpecializes sp).hom (s 1 z)) at gen
    rw [← ae, map_mul] at gen
    exact isUnit_of_mul_isUnit_left gen

variable [LocallyOfFiniteType p] [QuasiCompact p]

/-- Construct the actual deformation, resolution and marked sequence. The sole condition
on the centre is generic avoidance; there is no assumed action or divisibility result. -/
theorem moving_pencil (V : Source p) (J : V.Y.IdealSheafData) (off : genericPoint V.Y ∉ J.support) :
    ∃ (X : Scheme.{0}) (π : X ⟶ total V) (W : Source p) (u : W.Y ⟶ X) (σ : W.Y ⟶ W.Y),
      IsBlowupAlongIdealSheaf π (centreIdeal V J) ∧ IsIntegral X ∧ IsProper u ∧
      ∃ _ : IsProper π, IsIso (u ∣_ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus) ∧
      let f := u ≫ₘ π
      let I := (centreIdeal V J).comap f
      let g := f ≫ₘ down V
      f ≫ₘ (ambient V).f = W.f ∧ f (genericPoint W.Y) = genericPoint (total V) ∧
      IsIso σ ∧ σ ≫ₘ W.f = W.f ∧ I.comap σ = I ∧ σ ≫ₘ g = g ∧
      (∃ τ : projectiveSpace k 1 ⟶ projectiveSpace k 1, IsIso τ ∧
        τ ≫ₘ projectiveMap k 1 = projectiveMap k 1 ∧ zeroPoint ≫ₘ τ = zeroPoint ∧
        Homogeneous.Same (twiceAt 1 (std (𝟙 (projectiveSpace k 1)))) (std τ) ∧
        σ ≫ₘ f ≫ₘ param V = (f ≫ₘ param V) ≫ₘ τ) ∧
      Diagonal.Embedded 2 (W.f ≫ₘ p) σ ∧
      ∃ hn : NonzeroOnComponents I,
      let s := kollarPrincipalization k W.Y (W.f ≫ₘ p) I hn [] (isSNCPosition_nil _)
      s.finalIdeal = ⊤ ∧ ∃ (l : TowerLift σ s.toBlowupSeq) (L : PrimeLists W s hn),
        (∀ i hi, Diagonal.Embedded 2 ((level W s hn i hi).f ≫ₘ p) (l.map i hi)) ∧
        ∀ i, ∀ e ∈ L.primes i,
          let A := level W s hn (i.val+1) i.isLt
          let x := e.c.i (genericPoint e.c.D.Y)
          let j := A.Y.fromSpecResidueField x
          let q := s.structMap (i.val+1) ≫ₘ g
          let b := l.map (i.val+1) i.isLt
          ∃ (n : ℕ) (ρ : A.Y.residueField x ⟶ A.Y.residueField x)
            (v : Spec (A.Y.residueField x) ⟶ e.c.D.Y), 0 < n ∧ IsIso ρ ∧ SurjectiveOnStalks v ∧
            (∀ w, v w = genericPoint e.c.D.Y) ∧ v ≫ₘ e.c.i = j ∧
            Spec.map ρ ≫ₘ j = j ≫ₘ homIter b n ∧ Spec.map ρ ≫ₘ j ≫ₘ q = j ≫ₘ q ∧
            ∃ (m : ℕ) (y : A.Y.residueField x), 0 < m ∧ y ≠ 0 ∧ ρ y = 2 ^ m * y ∧ ρ y ≠ y := by
  obtain ⟨τ,hi,hk,hz,hrow,fix,a,ha,scale,gen⟩ := pencil_parameter V
  obtain ⟨X,π,W,u,σ,hb,ix,pu,pr,iso,wo,top,si,hs,hI,hg,hd,act⟩ := resolved_pencil V J τ hk hz
  let f := u ≫ₘ π
  obtain ⟨hn,drop,zero,sp⟩ := pencil_support V J off f top
  have emb := act (Diagonal.dilation_acts hk hrow)
  refine ⟨X,π,W,u,σ,hb,ix,pu,pr,iso,wo,top,si,hs,hI,hg,⟨τ,hi,hk,hz,hrow,hd⟩,emb,hn,?_⟩
  obtain ⟨final,l,L,H⟩ := principal_motion W ((centreIdeal V J).comap f) hn σ hs hI (f ≫ₘ down V) hg
    (f ≫ₘ param V) τ hd drop fix zero a ha scale sp (by
      revert sp
      rw [Scheme.Hom.comp_apply, top]
      exact gen)
  exact ⟨final,l,L,Diagonal.principal_embeddings W _ hn emb hs l,H⟩

#check moving_pencil
#print axioms fixed_row
#print axioms pencil_parameter
#print axioms moving_pencil

end H4.LM.Corrected.Pencil.Deformation
end
