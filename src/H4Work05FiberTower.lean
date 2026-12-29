import H4SeedGrSelfIntersection
import H4Work05Projective
import H4SeedGrSmooth

/-! # 一般ファイバー上の六段を直接 H4 に接続する -/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.LM.IAS
open H4.Work.T05.OnFiber Kap15 Kaplansky Kap15.LowFlag Corrected Truncated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem model_qp : QuasiProjective (genericMap Gr.π) := H4.Work.T05.Plucker.fiber_qp

variable {u : Op Gr.fiber} (zero : PrincipalDescent)
  (higher : ∀ (k : I) (hk : k.val < 6), 0 < k.val →
    H4.Work.T05.OnFiber.Top (i:=k) (stage k.val hk.le) hk u)
  {t : Terms (genericMap Gr.π)}
  {a : Operators t (quotientChern (H4.Work.T05.OnFiber.chern (withSixth zero u)))}
  {inc : Initial.Incidence}
  (h₂ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 2)
  (h₅ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 5)
  {M₂ : ∀ {E : Type} [Field E], (K₀ →+* E) → Type}
  {coord : ∀ {E : Type} [Field E] (g : K₀ →+* E), M₂ g → Coeff}
  (baseChange : M₂ (RingHom.id K₀) → (corrected t).M 2)
  (b : inc.ModuleFrame) (amb : a.AmbientSpecialization model_qp inc)
  (compare : ∀ x (y : b.M), y.val = amb.res 2 (baseChange x) →
    same (coord (RingHom.id K₀) x) (splitCoeff (b.single y)))

/-- 一般ファイバー内の六段により初期条件を与える。Gr 上の作用は登場しない。 -/
def fiber_inputs (ext : ExtensionLaw @M₂ @coord) : AnisoInputs where
  M₂ := @M₂
  coord := @coord
  seed x := by
    obtain ⟨y,hy,m,n,h⟩ := amb.seed b
      (H4.Work.T05.OnFiber.initial_span (six_laws zero higher)) h₂ h₅ (baseChange x)
    exact ⟨m,n,encode_eq.mp ((encode_eq.mpr (compare x y hy)).trans (encode_eq.mpr h))⟩
  extend := ext

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 in
include zero higher h₂ h₅ compare in
theorem h4_of_fiber_tower (ext : ExtensionLaw @M₂ @coord) : H4 :=
  h4_iff_no_late_pencil.mpr
    ((fiber_inputs zero higher h₂ h₅ baseChange b amb compare ext).noLate
      Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds)

#check @h4_of_fiber_tower
#print axioms h4_of_fiber_tower
end H4.LM.IAS
end
