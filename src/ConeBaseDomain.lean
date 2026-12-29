import GeometricCone
import GradedFactor

/-! Geometric integrality for any presentation by the diagonal cone. -/
noncomputable section
namespace Kap15.Moving.Cone
open scoped TensorProduct
variable {F A σ : Type} [Field F] [CharZero F] [CommRing A] [Algebra F A]
    [Fintype σ] [DecidableEq σ] {a : σ → F} {x : σ → A}

theorem Universal.domain (h : Universal a x) (D : Dilation F x)
    (hn : 3 ≤ Fintype.card σ) (ha : ∀ i, a i ≠ 0) : IsDomain A := by
  haveI := domain_of_nonzero hn ha
  obtain ⟨f,hf⟩ := h.represent _ (root_universal a).null
  obtain ⟨g,hg⟩ := (root_universal a).represent _ h.null
  have he : g.comp f = AlgHom.id F A := by
    apply AlgHom.ext_of_adjoin_eq_top D.generates
    rintro _ ⟨i,rfl⟩
    change g ((f ∘ x) i) = _
    rw [hf]
    exact congrFun hg i
  have hi : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse g f from fun t => DFunLike.congr_fun he t)
  exact hi.isDomain f

theorem Universal.geom (E : Type) [Field E] [Algebra F E] (h : Universal a x)
    (D : Dilation F x) (hn : 3 ≤ Fintype.card σ) (ha : ∀ i, a i ≠ 0) :
    IsDomain (E ⊗[F] A) := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  exact (h.base E).domain (D.extend E) hn (fun i => (map_ne_zero _).mpr (ha i))

#print axioms Universal.geom
end Kap15.Moving.Cone
end
