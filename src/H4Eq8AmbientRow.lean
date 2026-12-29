import H4Eq8Equivariant
import H4DeformAmbient

/-! # Equivariant immersion of the product with the parameter line -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM H4.LM.Segre H4.Stacks433
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation (total param ambient)
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

theorem trivial_embedding (V : Source p) (u : k) : Embedded u (V.f ≫ₘ p) (𝟙 V.Y) := by
  obtain ⟨m,j,ij,hj⟩ := V.qp
  refine ⟨m,j,fun _ => 0,ij,hj,?_⟩
  intro T f i a ha
  rw [Category.id_comp, ha]
  congr 1
  apply chart_ext
  · rw [shifted_base, ← Category.assoc, ← ha, Category.assoc, hj]
  intro l
  rw [shifted_coord]
  simp

def lineWeight (i : Fin 2) : ℤ := if i = 1 then 1 else 0

theorem ambient_embedding [CharZero k] (V : Source p) {s : total V ⟶ total V}
    (sd : s ≫ₘ Deformation.down V = Deformation.down V) {τ : projectiveSpace k 1 ⟶ projectiveSpace k 1}
    (sp : s ≫ₘ param V = param V ≫ₘ τ)
    (ht : Acts 2 lineWeight (projectiveMap k 1) τ (𝟙 _)) :
    Embedded 2 ((ambient V).f ≫ₘ p) s := by
  have hv : param V ≫ₘ projectiveMap k 1 = Deformation.down V ≫ₘ V.f ≫ₘ p := pullback.condition.symm
  change Embedded 2 ((Deformation.down V ≫ₘ V.f) ≫ₘ p) s
  rw [Category.assoc]
  have hc : Acts 2 lineWeight (param V ≫ₘ projectiveMap k 1) s (param V ≫ₘ 𝟙 _) := ht.precomp sp
  rw [hv, Category.comp_id] at hc
  refine (trivial_embedding V 2).graph (by norm_num) (Category.id_comp _)
    (sd.trans (Category.comp_id _).symm) hv hc ?_
  have e : pullback.lift (Deformation.down V) (param V) hv.symm = 𝟙 (total V) := by
    apply pullback.hom_ext <;> simp [Deformation.down, param]
  rw [e]; infer_instance

#print axioms trivial_embedding
#print axioms ambient_embedding
end H4.LM.Corrected.Pencil.Diagonal
end
