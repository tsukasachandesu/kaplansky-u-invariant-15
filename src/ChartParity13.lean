import BPlane13
import GeneralQuadric
import Extension

/-!
# Plane parity for the second quadric over the first one's function field

The frame is first transported along an arbitrary field extension.
The index bound after adjoining the generic isotropic point of the
thirteen-dimensional form then gives exactly the parity predicate
needed by the curve degree argument.
-/

namespace Kap15.Hilbert
open Module Index
open scoped TensorProduct
variable {F : Type} [Field F] [NeZero (2 : F)] {a : Fin 13 → F} {b : Fin 14 → F}

theorem plane_of_bound13 (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (E : Type) [Field E] [Algebra F E]
    (hi : IndexBound E 5 (OddEven (n := 6) (fun i => algebraMap F E (a i)))) :
    Curve.General.PlaneParity (fun i => algebraMap F E (b i)) := by
  let f := algebraMap F E
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  let C := OddEven (n := 6) (fun i => f (a i))
  let : Algebra F C := Algebra.compHom C f
  let : IsScalarTower F E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : OddEven (n := 6) a →ₐ[F] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars F).comp
      Algebra.TensorProduct.includeRight
  have ha' i : f (a i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (ha i)
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map14 hf f j.toRingHom (fun r => j.commutes r)
  have hr : finrank E C = 4096 :=
    (cliffordEven_finrank_and_center (n := 6) (fun i => f (a i)) ha').2.1
  exact b_plane_degree14 hb' hi hr hf'

theorem plane_on_chart13 (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a))
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    [Fact (∀ t : ChartFrac F 10, t ^ 2 ≠ radicand (m := 10) a + 0*t)] :
    Curve.General.PlaneParity (fun i => algebraMap F (Chart (m := 10) a) (b i)) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 6) a ha
  let : Module.Finite F (OddEven (n := 6) a) := fin
  have : Nontrivial (OddEven (n := 6) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  have hi : IndexBound F 6 (OddEven (n := 6) a) := .division (le_refl 6) hr
  exact plane_of_bound13 ha hb hf _ (odd_bound_step (n := 6) (m := 10) a ha hi a ha
    (by decide) (by decide))

end Kap15.Hilbert
