import H4LowSurjection
import H4LowCover
import H4LowDimension
import H4Integrated

/-! The maps of CH² with coefficients in ℤ/8 along actual quadric charts.
The base field of each new scheme is the chart field used by ChartPath. -/
noncomputable section
open Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.LowFlag
open H4.Generic H4.Generic.Cycles H4Coordinates QuadricCycle.Chart
local infixr:80 " ≫ₛ " => CategoryStruct.comp

abbrev Two (V : Scheme.{0}) := ↥(degree V 8 2)

variable {F E : Type} [Field F] [Field E] {V Y : Scheme.{0}}

section Base
variable {m : ℕ} (b : Fin (m+3) → F) [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand b + 0*t)]
    (hb : ∀ i, b i ≠ 0)

set_option backward.isDefEq.respectTransparency false in
theorem spec_base :
    let := (projective_integral_open b hb).1
    Spec.map (CommRingCat.ofHom (projectiveBaseMap b hb)) =
      eta (projective b) ≫ₛ projectBase b := by
  let := (projective_integral_open b hb).1
  let := (projective_integral_open b hb).2
  let U := standardOpen b
  have aux : U.toSpecΓ ≫ₛ Spec.map (baseSections b) = U.ι ≫ₛ projectBase b := by
    unfold U Scheme.Opens.toSpecΓ baseSections
    rw [Category.assoc, ←Spec.map_comp, Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id,
      Spec.map_comp, ←Category.assoc, ←Scheme.toSpecΓ_naturality,
      ←SpecMap_ΓSpecIso_hom, Category.assoc, ←Spec.map_comp,Iso.inv_hom_id,Spec.map_id,
      Category.comp_id]
  change Spec.map (baseSections b ≫ₛ (projective b).germToFunctionField U) = _
  rw [Spec.map_comp]
  have e : Spec.map ((projective b).germToFunctionField U) = etaOpen U ≫ₛ U.toSpecΓ :=
    (Scheme.Opens.fromSpecStalkOfMem_toSpecΓ _ _ _).symm
  rw [e,Category.assoc,aux,←Category.assoc]
  simp [etaOpen,eta]

abbrev baseSpec (K : Type) [Field K] := Spec (CommRingCat.of K)

def nextBase (hb : ∀ i, b i ≠ 0) [IsIntegral (projective b)] (v : V ⟶ Spec (.of F)) :
    fiber (projectBase b) v ⟶ baseSpec (Chart b) :=
  pullback.fst (eta (projective b) ≫ₛ projectBase b) v ≫ₛ
    Spec.map (CommRingCat.ofHom (projectiveField b hb).toRingHom)

set_option backward.isDefEq.respectTransparency false in
theorem nextBase_comp (v : V ⟶ Spec (.of F)) :
    let := (projective_integral_open b hb).1
    nextBase b hb v ≫ₛ Spec.map (CommRingCat.ofHom (algebraMap F (Chart b))) =
      pullback.snd (eta (projective b) ≫ₛ projectBase b) v ≫ₛ v := by
  intro inst
  have e : CommRingCat.ofHom (algebraMap F (Chart b)) ≫ₛ
      CommRingCat.ofHom (projectiveField b hb).toRingHom =
      CommRingCat.ofHom (projectiveBaseMap b hb) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (projectiveField_const b hb)
  let i := CommRingCat.ofHom (algebraMap F (Chart b))
  let j := CommRingCat.ofHom (projectiveField b hb).toRingHom
  let u := pullback.fst (eta (projective b) ≫ₛ projectBase b) v
  have he : Spec.map j ≫ₛ Spec.map i = eta (projective b) ≫ₛ projectBase b :=
    (Spec.map_comp i j).symm.trans ((congrArg Spec.map e).trans (spec_base b hb))
  exact (Category.assoc u (Spec.map j) (Spec.map i)).trans
    ((congrArg (u ≫ₛ ·) he).trans pullback.condition)
end Base

section Map
variable {n : ℕ}

/-- The projectivity argument applies to all four ranks of the flag. -/
theorem proper (b : Fin n → F) : IsProper (projectBase b) := by
  have : IsScalarTower F (pieces b 0) (Cone b) :=
    IsScalarTower.of_algebraMap_eq (R:=F) (S:=↥(pieces b 0)) (A:=Cone b) fun _ => rfl
  have : Algebra.FiniteType (pieces b 0) (Cone b) :=
    Algebra.FiniteType.of_restrictScalars_finiteType F _ _
  have h : Function.Surjective (zeroMap b) := by
    rintro ⟨_, f, hf, rfl⟩
    have h0 : f.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hf
    refine ⟨f.coeff 0, Subtype.ext ?_⟩
    exact congrArg (Ideal.Quotient.mk (equationIdeal b))
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0).symm
  let g := Spec.map (CommRingCat.ofHom (zeroMap b))
  have : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ h
  have : IsProper (Proj.toSpecZero (pieces b) ≫ₛ g) := inferInstance
  exact this

/-- The geometric conditions used at a stage. Flatness, finite
presentation, Noetherianity, the codimension formula and both conditions for
pullback of divisors are derived. -/
structure Data (v : V ⟶ Spec (.of F)) (b : Fin n → F) [IsIntegral (projective b)] : Prop where
  [integral : IsIntegral V]
  [ft : LocallyOfFiniteType v]
  [qc : QuasiCompact v]
  [quadric : GeometricallyIntegral (projectBase b)]
  gen : Low.SectionsAt v (projectBase b) 8

variable {v : V ⟶ Spec (.of F)} {b : Fin n → F} [IsIntegral (projective b)]

private theorem noetherian {T : Scheme.{0}} (u : T ⟶ Spec (.of F))
    [LocallyOfFiniteType u] [QuasiCompact u] : AlgebraicGeometry.IsNoetherian T := by
  have := LocallyOfFiniteType.isLocallyNoetherian u
  have := QuasiCompact.compactSpace_of_compactSpace u
  exact ⟨⟩

def Data.map (d : Data v b) : Two V →+ Two (fiber (projectBase b) v) := by
  have := d.integral
  have := d.ft
  have := d.qc
  have := d.quadric
  have := proper b
  have := noetherian v
  have := noetherian (pullback.fst v (projectBase b) ≫ₛ v)
  exact Low.resTwo v (projectBase b)
    (H4.Generic.Cycles.Flag.conditions_of_geometricallyReduced (pullback.fst v (projectBase b)))
    (Low.graded_of_finiteType (pullback.fst v (projectBase b) ≫ₛ v)) 8

theorem Data.onto (d : Data v b) : Function.Surjective d.map := by
  have := d.integral
  have := d.ft
  have := d.qc
  have := d.quadric
  have := proper b
  have := noetherian v
  have := noetherian (pullback.fst v (projectBase b) ≫ₛ v)
  exact Low.surjectiveAt v (projectBase b)
    (H4.Generic.Cycles.Flag.conditions_of_geometricallyReduced (pullback.fst v (projectBase b)))
    (Low.graded_of_finiteType (pullback.fst v (projectBase b) ≫ₛ v)) d.gen
end Map

set_option maxHeartbeats 330000
/-- The dimension list and the composite field map are indexed exactly
as in ChartPath. All maps in the sequence are constructed from cycles. -/
inductive Along : ∀ {K L : Type} [Field K] [Field L], (K →+* L) → List ℕ →
    ∀ {A B : Scheme.{0}}, (A ⟶ baseSpec K) → (B ⟶ baseSpec L) → (Two A →+ Two B) → Prop
  | nil {K : Type} [Field K] {A : Scheme.{0}} (v : A ⟶ Spec (.of K)) :
      Along (RingHom.id K) [] v v (AddMonoidHom.id _)
  | cons {K L : Type} [Field K] [Field L] {m : ℕ} (b : Fin (m+3) → K)
      (hb : ∀ i, b i ≠ 0) [Fact (∀ t : ChartFrac K m, t^2 ≠ radicand b + 0*t)]
      {A B : Scheme.{0}} {v : A ⟶ Spec (.of K)} {w : B ⟶ Spec (.of L)}
      [IsIntegral (projective b)] (d : Data v b)
      {p : Chart b →+* L} {ds : List ℕ}
      {r : Two (fiber (projectBase b) v) →+ Two B}
      (tail : Along (K:=Chart b) (L:=L) (A:=fiber (projectBase b) v) (B:=B) p ds (nextBase b hb v) w r) :
      Along (p.comp (algebraMap K (Chart b))) ((m+3)::ds) v w (r.comp d.map)

variable {p : F →+* E} {ds : List ℕ} {v : V ⟶ Spec (.of F)} {w : Y ⟶ Spec (.of E)}
  {r : Two V →+ Two Y}

theorem Along.onto (h : Along p ds v w r) : Function.Surjective r := by
  induction h with
  | nil => exact Function.surjective_id
  | cons b hb d _ ih =>
    exact ih.comp d.onto

theorem Along.path (h : Along p ds v w r) : ChartPath F E p ds := by
  induction h with
  | nil => exact .nil _
  | cons b hb _ _ ih => exact .cons b hb ih

#print axioms Along.onto
end Kap15.LowFlag
end
