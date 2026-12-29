import H4SeedGraphAtlas
import H4SeedGrassmann
import H4SeedGenericPoints
import H4SeedModuleSeed
import H4SeedAmbientRead
import H4GenericResolution
import H4SeedCoordinates
import H4SeedPaper
import H4FirstLossTower

/-!
# 一般対称行列の体で (H) を示し、K₀ では係数だけを読む

入射多様体の一般ファイバーで三次数の生成を使う。K₀ からの
通常または補正 Chow 群の引き戻しの単射性は使わない。体拡大と分裂後の座標の両立、
二次数の還元公式および塔の保存は別の幾何学的入力である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Kaplansky
namespace H4.LM.IAS
open Generic.Cycles Generic.Cycles.Frame Generic.Cycles.Diagonal Generic.Cycles.Product
  Generic.IncidenceChart Corrected Truncated Kap15.LowFlag
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {Z : Scheme.{0}} (π : Z ⟶ Spec (.of Symmetric.Base))

/-- 一般対称行列の座標を実際に Tᵀ diag(a) T で評価したファイバー。 -/
abbrev genericOGr := pullback Symmetric.eta π
abbrev genericMap : genericOGr π ⟶ Spec (.of Symmetric.F) := pullback.fst Symmetric.eta π
abbrev inclusion : genericOGr π ⟶ Z := pullback.snd Symmetric.eta π

local instance genericCompact [AlgebraicGeometry.IsNoetherian Z] :
    QuasiCompact (genericMap π) := by
  have : TopologicalSpace.NoetherianSpace (genericOGr π) :=
    (inclusion π).isEmbedding.isInducing.noetherianSpace
  infer_instance

/-- 平坦な前埋め込みの像が空でなければ一般点を含み、茎は変わらない。 -/
theorem generic_integral [IsIntegral Z] [Nonempty (genericOGr π)] :
    IsIntegral (genericOGr π) := by
  let j := inclusion π
  obtain ⟨y⟩ := (inferInstance : Nonempty (genericOGr π))
  obtain ⟨z,_,hz⟩ := Flat.generalizingMap j (genericPoint_specializes (j y))
  have gen : IsGenericPoint z Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    rw [← specializes_iff_mem_closure]
    apply j.isEmbedding.toIsInducing.specializes_iff.mp
    rw [hz]
    exact genericPoint_specializes _
  have : IrreducibleSpace (genericOGr π) := (irreducibleSpace_def _).mpr gen.isIrreducible
  have red (x : genericOGr π) : _root_.IsReduced ((genericOGr π).presheaf.stalk x) := by
    have := Generic.stalkIso j x
    exact isReduced_of_injective _
      (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv.injective
  have := isReduced_of_isReduced_stalk (genericOGr π)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {G : Scheme.{0}} [IsIntegral G] [AlgebraicGeometry.IsNoetherian G]
  {𝒰 : G.OpenCover.{0}} [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀]
  (atlas : Atlas 𝒰) (s : G ⟶ Spec (.of ℚ)) [LocallyOfFiniteType s]

/-- パラメータ射の局所有限型性は Z → G → Spec ℚ から従う。 -/
instance parameterFiniteType : LocallyOfFiniteType (atlas.parameters s) := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap ℚ Symmetric.Base))
  have eq : (atlas.parameters s ≫ t) = (atlas.bundle ≫ s) := by
    apply H4.LM.Segre.read_mono
    exact Subsingleton.elim _ _
  have : LocallyOfFiniteType (atlas.parameters s ≫ t) := eq.symm ▸
    (inferInstanceAs (LocallyOfFiniteType (atlas.bundle ≫ s)))
  exact locallyOfFiniteType_of_comp _ t

variable [Nonempty (genericOGr (atlas.parameters s))]

local instance integralFiber : IsIntegral (genericOGr (atlas.parameters s)) := by
  have := atlas.rank.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian atlas.bundle
  exact generic_integral _

variable {Q : Op G} {U : Op (genericOGr (atlas.parameters s))}
  (compat : Compatible (toFiber atlas.rank (inclusion (atlas.parameters s))) Q (quotientChern U))
  (gen : ∀ d, d = 2 ∨ d = 5 ∨ d = 8 → degree G 0 d ≤ words Q d)

include compat gen in
theorem generic_span : Operators.InitialSpan (quotientChern U) :=
  incidence_span atlas.rank (inclusion (atlas.parameters s)) (genericMap (atlas.parameters s)) s compat gen

variable [Smooth (genericMap (atlas.parameters s))]
  {u : Terms (genericMap (atlas.parameters s))} {a : Operators u (quotientChern U)}
  {qp : QuasiProjective (genericMap (atlas.parameters s))} {inc : Initial.Incidence}
  (d : inc.Paper) (f : a.Specialization qp d.split)
  (h₂ : (corrected u).Formula (resolution (genericMap (atlas.parameters s)) qp) 2)
  (h₅ : (corrected u).Formula (resolution (genericMap (atlas.parameters s)) qp) 5)
  {M₂ : ∀ {E : Type} [Field E], (K₀ →+* E) → Type}
  {coord : ∀ {E : Type} [Field E] (g : K₀ →+* E), M₂ g → Coeff}
  (baseChange : M₂ (RingHom.id K₀) → (corrected u).M 2)
  (agree : ∀ x, same (coord (RingHom.id K₀) x)
    (splitCoeff (d.single (f.res 2 (baseChange x)))))

include compat gen h₂ h₅ agree in
/-- 各元を一般対称行列の体へ送るだけで初期値を得る。
    元の一意性、写像の単射性・全射性、K₀ 上での生成は不要。 -/
theorem generic_seed (x : M₂ (RingHom.id K₀)) :
    ∃ m n, same (coord (RingHom.id K₀) x) (generated m n) := by
  obtain ⟨m,n,h⟩ := f.seed (generic_span atlas s compat gen) d.five h₂ h₅ (baseChange x)
  exact ⟨m,n,encode_eq.mp ((encode_eq.mpr (agree x)).trans (encode_eq.mpr h))⟩

def generic_inputs (ext : ExtensionLaw @M₂ @coord) : AnisoInputs where
  M₂ := @M₂
  coord := @coord
  seed := generic_seed atlas s compat gen d f h₂ h₅ baseChange agree
  extend := ext

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 in
include compat gen h₂ h₅ agree in
theorem h4_of_incidence (ext : ExtensionLaw @M₂ @coord) : H4 :=
  h4_iff_no_late_pencil.mpr
    ((generic_inputs atlas s compat gen d f h₂ h₅ baseChange agree ext).noLate
      Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds)

#print axioms generic_span
#print axioms generic_seed
#print axioms h4_of_incidence

/- 分裂後の M が加群である場合。係数の一致は入射類の積を取った後、
選んだ持ち上げの張る部分加群に戻った元に対してだけ比較する。 -/
variable (b : inc.ModuleFrame) (amb : a.AmbientSpecialization qp inc)
  (compare : ∀ x (y : b.M), y.val = amb.res 2 (baseChange x) →
    same (coord (RingHom.id K₀) x) (splitCoeff (b.single y)))

include compat gen h₂ h₅ compare in
theorem module_seed (x : M₂ (RingHom.id K₀)) :
    ∃ m n, same (coord (RingHom.id K₀) x) (generated m n) := by
  obtain ⟨y,hy,m,n,h⟩ :=
    amb.seed b (generic_span atlas s compat gen) h₂ h₅ (baseChange x)
  exact ⟨m,n,encode_eq.mp ((encode_eq.mpr (compare x y hy)).trans (encode_eq.mpr h))⟩

def module_inputs (ext : ExtensionLaw @M₂ @coord) : AnisoInputs where
  M₂ := @M₂
  coord := @coord
  seed := module_seed atlas s compat gen h₂ h₅ baseChange b amb compare
  extend := ext

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 in
include compat gen h₂ h₅ compare in
theorem h4_of_module_incidence (ext : ExtensionLaw @M₂ @coord) : H4 :=
  h4_iff_no_late_pencil.mpr
    ((module_inputs atlas s compat gen h₂ h₅ baseChange b amb compare ext).noLate
      Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds)

#print axioms module_seed
#print axioms h4_of_module_incidence
end H4.LM.IAS
end
