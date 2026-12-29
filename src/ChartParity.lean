import BPlane
import CurveQuadric
import Extension

/-!
# Plane parity for the second quadric over the first one's function field

The frame is first transported along an arbitrary field extension.
The index bound after adjoining the generic isotropic point of the
fifteen-dimensional form then gives exactly the parity predicate
needed by the curve degree argument.
-/

namespace Kap15.Hilbert
open Module Index
open scoped TensorProduct
variable {F : Type} [Field F] [NeZero (2 : F)] {a : Fin 15 → F} {b : Fin 16 → F}

theorem plane_of_bound (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (E : Type) [Field E] [Algebra F E]
    (hi : IndexBound E 6 (EvenAlg (fun i => algebraMap F E (a i)))) :
    Curve.PlaneParity (fun i => algebraMap F E (b i)) := by
  let f := algebraMap F E
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  let C := EvenAlg (fun i => f (a i))
  let : Algebra F C := Algebra.compHom C f
  let : IsScalarTower F E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : EvenAlg a →ₐ[F] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars F).comp
      Algebra.TensorProduct.includeRight
  have ha' i : f (a i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (ha i)
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map hf f j.toRingHom (fun r => j.commutes r)
  have hr : finrank E C = 16384 :=
    (cliffordEven_finrank_and_center (n := 7) (fun i => f (a i)) ha').2.1
  exact b_plane_degree hb' hi hr hf'

theorem plane_on_chart (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a))
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    [Fact (∀ t : ChartFrac F 12, t ^ 2 ≠ radicand (m := 12) a + 0*t)] :
    Curve.PlaneParity (fun i => algebraMap F (Chart (m := 12) a) (b i)) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite F (EvenAlg a) := fin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  have hi : IndexBound F 7 (EvenAlg a) := .division (le_refl 7) hr
  exact plane_of_bound ha hb hf _ (odd_bound_step (n := 7) (m := 12) a ha hi a ha
    (by decide) (by decide))

end Kap15.Hilbert
