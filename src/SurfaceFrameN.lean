import PairVanishN
import BalancedComplexN
import ChartParity
import GrowthParity

/-! Surface congruences after extension to the function field of the smaller quadric. -/
namespace Kap15.Hilbert
open Module Index Filter Kap15.Hilbert.Graded
open scoped TensorProduct Pointwise
variable {F : Type} [Field F] [CharZero F] {a : Fin 15 → F} {b : Fin 16 → F}
theorem surfaceN_of_bound {d : ℕ} (hdim : d ≤ 5) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (E : Type) [Field E] [Algebra F E]
    (hi : IndexBound E 6 (EvenAlg (fun i => algebraMap F E (a i))))
    {T : Type} [Field T] [Algebra E T] (x : Fin 16 → T)
    (hx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0) :
    Nonempty (TailComplexN d 2 (space E x)) := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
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
  haveI : Nontrivial C := Module.nontrivial_of_finrank_pos (R := E) (by rw [hr]; decide)
  exact balanced_complexN hb' hi hr hf' x hx (balanced_of_pairN hb' x hx (pair_balanceN hdim))

theorem surfaceN_on_chart {d : ℕ} (hdim : d ≤ 5) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a))
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    [Fact (∀ t : ChartFrac F 12, t ^ 2 ≠ radicand (m := 12) a + 0*t)] :
    ∀ {T : Type} [Field T] [Algebra (Chart (m := 12) a) T] (x : Fin 16 → T),
      (∑ i, algebraMap (Chart (m := 12) a) T (algebraMap F (Chart (m := 12) a) (b i)) * x i ^ 2 = 0) →
      Nonempty (TailComplexN d 2 (space (Chart (m := 12) a) x)) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite F (EvenAlg a) := fin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  have hi : IndexBound F 7 (EvenAlg a) := .division (le_refl 7) hr
  intro T _ _ x hx
  exact surfaceN_of_bound hdim ha hb hf _ (odd_bound_step (n := 7) (m := 12) a ha hi a ha
    (by decide) (by decide)) x hx

end Kap15.Hilbert


