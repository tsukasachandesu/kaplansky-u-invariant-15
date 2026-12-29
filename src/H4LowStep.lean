import H4LowPath
import H4LowDegrees
import H4CorrectedTower

/-! Equation (8) from localized CH² and exactness of the constant term.
The two instances of Layer.surj used by the corrected tower are derived
from localization, for the first chart and the full flag. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.LowFlag
open H4.Generic H4.Generic.Cycles H4.LM H4.LM.Corrected QuadricCycle.Chart
open _root_.Kaplansky
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 900000

variable {F : Type} [Field F] {V Y : Scheme.{0}} {A E L : Type}

section Constant
variable {P : Scheme.{0}} [IsIntegral P] {u : P ⟶ Spec (.of F)} [LocallyOfFiniteType u]
  [AddCommGroup A] [Module (ZMod 8) A] {M : Corrected u A}

/-- The ordinary cycle in the grading used in the localization proof. -/
def twoMap (R : Corrected.Reduction M) : M.M 2 →+ Two P where
  toFun x := ⟨R.red x.val, by
    rw [← Low.chow_eq u 2]
    exact R.red_mem 2 x.property⟩
  map_zero' := Subtype.ext (R.red.map_zero)
  map_add' x y := Subtype.ext (R.red.map_add x.val y.val)

theorem twoMap_onto (R : Corrected.Reduction M) (r : Resolution u) :
    Function.Surjective (twoMap R) := by
  rintro ⟨z,hz⟩
  rw [← Low.chow_eq u 2] at hz
  obtain ⟨x,hx⟩ := R.surjective r 2 ⟨z,hz⟩
  exact ⟨x,Subtype.ext hx⟩

end Constant

/-- The constant term and the coefficient calculation on one corrected
module. Only the degree-two instance of the geometric formulas is used. -/
structure Reduction [IsIntegral Y] {q : Y ⟶ Spec (.of F)} [LocallyOfFiniteType q]
    [AddCommGroup A] [Module (ZMod 8) A] (M : Corrected q A)
    (base : E → Coeff) (red₀ : E → Two V) (coord : L → Coeff)
    (res : Two V →+ Two Y) where
  identify : L ≃ M.M 2
  extend : E → L
  constant : Corrected.Reduction M
  commute : ∀ x, twoMap constant (identify (extend x)) = res (red₀ x)
  formula : ∃ r : Resolution q, M.Formula r 2
  stable : ∀ x, same (coord (extend x)) (base x)
  read : A →+ Triple
  coords : ∀ x, read (identify x).val = encode (coord x)
  tail : M.M 5 → Coeff
  vread : ∀ γ : M.M 5, read (M.v γ.val) = encode (shift (tail γ))

namespace Reduction
variable [IsIntegral Y] {q : Y ⟶ Spec (.of F)} [LocallyOfFiniteType q] [AddCommGroup A] [Module (ZMod 8) A]
    {M : Corrected q A} {base : E → Coeff} {red₀ : E → Two V} {coord : L → Coeff}
    {r : Two V →+ Two Y} (d : Reduction M base red₀ coord r)

theorem difference (x y : L) (h : twoMap d.constant (d.identify x) = twoMap d.constant (d.identify y)) :
    ∃ γ : M.M 5, (d.identify x).val = (d.identify y).val + M.v γ.val := by
  obtain ⟨_,hf⟩ := d.formula
  exact hf.difference d.constant (d.identify x).property (d.identify y).property
    (congrArg Subtype.val h)

/-- Equation (8) in the ambient group, before reading any coefficients. -/
theorem split (lift : Function.Surjective red₀) (onto : Function.Surjective r) (x : L) :
    ∃ (a : E) (γ : M.M 5), (d.identify x).val = (d.identify (d.extend a)).val + M.v γ.val := by
  obtain ⟨c,hc⟩ := onto (twoMap d.constant (d.identify x))
  obtain ⟨a,rfl⟩ := lift c
  exact ⟨a,d.difference x (d.extend a) (hc.symm.trans (d.commute a).symm)⟩

def layer (lift : Function.Surjective red₀) (onto : Function.Surjective r) :
    Layer E L (M.M 5) (Two V) (Two Y) base where
  red x := twoMap d.constant (d.identify x)
  red₀ := red₀
  res := r
  extend := d.extend
  surj := onto
  lift := lift
  commute := d.commute
  coord := coord
  tail := d.tail
  stable := d.stable
  fiber := by
    intro x y h
    obtain ⟨γ,eq⟩ := d.difference x y h
    refine ⟨γ,encode_eq.mp ?_⟩
    rw [encode_plus,←d.coords,eq,map_add,d.coords,d.vread]

end Reduction

variable {f : K₀ →+* F} {b : Fin 16 → F}
  [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)] [IsIntegral (projective b)]

local instance chart16 : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m:=13) b + 0*t) := hn

/-- Data for a single actual Reached.extend. The target restriction on the
flag factors through the first chart and then the specified map p.g. -/
structure Geometry (p : H4Index.Indices f b) (hb : Aniso b)
    (base : E → Coeff) (next : L → Coeff) where
  V : Scheme.{0}
  v : V ⟶ Spec (.of F)
  [intV : IsIntegral V]
  [ft : LocallyOfFiniteType v]
  [qc : QuasiCompact v]
  [prodInt : IsIntegral (total (projectBase b) v)]
  [fiberInt : IsIntegral (fiber (projectBase b) v)]
  qp : QuasiProjective v
  first : Data v b
  Z : Scheme.{0}
  [intZ : IsIntegral Z]
  z : Z ⟶ Spec (.of p.L)
  [ftZ : LocallyOfFiniteType z]
  r : Two (fiber (projectBase b) v) →+ Two Z
  rest : Along p.g [14,12,10]
    (nextBase (m:=13) b (anisotropic_coeff_ne_zero b hb) v) z r
  A : Type
  B : Type
  J : Type
  W : Type
  [addA : AddCommGroup A]
  [modA : Module (ZMod 8) A]
  [addB : AddCommGroup B]
  [modB : Module (ZMod 8) B]
  [addJ : AddCommGroup J]
  [modJ : Module (ZMod 8) J]
  [addW : AddCommGroup W]
  C : Corrected (pullback.fst (projectBase b) v ≫ₛ projectBase b) A
  D : Corrected (pullback.fst (eta (projective b) ≫ₛ projectBase b) v) B
  R : Corrected z J
  ρ : A →ₗ[ZMod 8] B
  compat : Corrected.Compatible C D (incl (projectBase b) v) ρ
  U : Type
  [addU : AddCommGroup U]
  [modU : Module (ZMod 8) U]
  P : Corrected v U
  initial : Corrected.Reduction P
  basis : E ≃ P.M 2
  atFlag : R.M 2 → Coeff
  generic : Reduction D base ((twoMap initial) ∘ basis) next first.map
  flag : Reduction R base ((twoMap initial) ∘ basis) atFlag (r.comp first.map)
  projection : Corrected.Projection C D ρ base generic.tail atFlag W
  parity : FlagTest (R.M 5) flag.tail

attribute [instance] Geometry.intV Geometry.ftZ Geometry.addU Geometry.modU Geometry.ft Geometry.qc Geometry.prodInt Geometry.fiberInt Geometry.intZ
  Geometry.addA Geometry.modA Geometry.addB Geometry.modB Geometry.addJ Geometry.modJ Geometry.addW

namespace Geometry
variable {p : H4Index.Indices f b} {hb : Aniso b} {base : E → Coeff} {next : L → Coeff}
    (d : Geometry p hb base next)

theorem allFour : Along (p.g.comp (algebraMap F (Quad b))) [16,14,12,10]
    d.v d.z (d.r.comp d.first.map) :=
  .cons (m:=13) b (anisotropic_coeff_ne_zero b hb) d.first d.rest

variable (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
include res

theorem lift : Function.Surjective ((twoMap d.initial) ∘ d.basis) := by
  have := charZero_stage f
  exact (twoMap_onto d.initial
    (resolutionOfHironaka res d.v d.qp (blowupPreservesQP F))).comp d.basis.surjective

theorem eq8_exact (w : L) :
    ∃ (a : E) (γ : d.D.M 5), (d.generic.identify w).val =
      (d.generic.identify (d.generic.extend a)).val + d.D.v γ.val :=
  d.generic.split (d.lift res) d.first.onto w

theorem eq8Flag_exact (w : d.R.M 2) :
    ∃ (a : E) (γ : d.R.M 5), (d.flag.identify w).val =
      (d.flag.identify (d.flag.extend a)).val + d.R.v γ.val :=
  d.flag.split (d.lift res) d.allFour.onto w

theorem eq8 (w : L) : ∃ a γ, same (next w) (plus (base a) (shift (d.generic.tail γ))) :=
  decompose (d.generic.layer (d.lift res) d.first.onto) w

theorem eq8Flag (w : d.R.M 2) :
    ∃ a γ, same (d.atFlag w) (plus (base a) (shift (d.flag.tail γ))) :=
  decompose (d.flag.layer (d.lift res) d.allFour.onto) w

def step (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) : CorrectedChow.Step (projectBase b) base next where
  V := d.V
  v := d.v
  qp := d.qp
  A := d.A
  B := d.B
  W := d.W
  C := d.C
  D := d.D
  ρ := d.ρ
  compat := d.compat
  CM := Two d.V
  CL := Two (fiber (projectBase b) d.v)
  CK := Two d.Z
  K := d.R.M 2
  G := d.R.M 5
  generic := d.generic.layer (d.lift res) d.first.onto
  flag := d.flag.layer (d.lift res) d.allFour.onto
  projection := d.projection
  parity := d.parity
  target := rfl

end Geometry


/-- The same seed and point as the corrected tower. The extension uses
the actual two restrictions instead of assuming surjectivity of Layer. -/
structure Inputs where
  M₂ : ∀ {F : Type} [Field F], (K₀ →+* F) → Type
  coord : ∀ {F : Type} [Field F] (f : K₀ →+* F), M₂ f → Coeff
  seed : ∀ x, ∃ r t, same (coord (RingHom.id K₀) x) (generated r t)
  extend : ∀ {F : Type} [Field F] (f : K₀ →+* F), Reached F f → LargeIndex (coeff f) →
    ∀ b : Fin 16 → F, ∀ hb : Aniso b, ∀ [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)],
    ∀ (p : H4Index.Indices f b), p.LastChart → H4Brauer.Flags f b →
    ∀ [IsIntegral (projective b)], Nonempty (Geometry p hb (coord f)
      (coord ((algebraMap F (Quad b)).comp f)))
  point : ∀ {F : Type} [Field F] (f : K₀ →+* F), Reached F f → MatrixCase (coeff f) →
    ¬ Aniso (coeff f) → ∃ x, same (coord f x) ⟨0, 0, 1⟩

def Inputs.corrected (d : Inputs)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) : CorrectedChow.Inputs.{0} where
  M₂ := d.M₂
  coord := d.coord
  seed := d.seed
  point := d.point
  extend := by
    intro F inst f r h b hb hn p l flags hi
    obtain ⟨g⟩ := d.extend f r h b hb p l flags
    exact ⟨g.step res⟩

theorem of_localization (d : Inputs)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) :
    KaplanskyUInvariant.IsUInvariant 15 :=
  CorrectedChow.of_corrected (d.corrected res) res

#print axioms Geometry.lift
#print axioms Geometry.eq8_exact
#print axioms Geometry.eq8Flag_exact
#print axioms Geometry.eq8
#print axioms Geometry.eq8Flag
#print axioms of_localization

end Kap15.LowFlag

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2

/-- Use the polynomial obstruction already defined in tmp/kap15/Split15.
The proof of the division case and the construction of the field tower
are those of ThreeVerified and its dependencies. -/
theorem h4_of_localization (d : Kap15.LowFlag.Inputs)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) : H4 := by
  apply h4_of_aniso
  intro F inst f r
  exact (d.corrected res).aniso res r

theorem fifteen_of_localization (d : Kap15.LowFlag.Inputs)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  of_last (h4_of_localization d res)

#print axioms h4_of_localization
#print axioms fifteen_of_localization
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
end
