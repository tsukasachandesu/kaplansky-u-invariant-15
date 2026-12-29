import BalancedComplex
import ScaledComplex
import Gamma
import WeakParity

/-! Arbitrary-dimensional integrality under the index bound alone. -/
namespace Kap15.Hilbert
open Module Index Filter
open scoped TensorProduct Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L] [NeZero (2 : F)]
    {a : Fin 15 → F}

set_option maxHeartbeats 1000000 in
theorem complex_six (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (x : Fin 15 → L) (hx : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData 2 (Submodule.span F (Set.range x))) := by
  let D := EvenAlg a
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite F D := fin
  have hr' : finrank F D = 16384 := hr
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr']; decide)
  obtain ⟨c,hc,γ,hs,ht⟩ := gamma_a ha
  let p i := LinearMap.mulRight F (γ i)
  have hp (i) : p i * p i = algebraMap F (End F D) (c*a i) := right_scalar (hs i)
  have hp' (i j) (hne : i ≠ j) : p i*p j + p j*p i = 0 :=
    right_pair_anti (F := F) (ht i j hne)
  let C : ScaledComplex 8192 2 (Submodule.span F (Set.range x)) :=
    { M := L ⊗[F] D
      T := layer D
      d := differential p x
      fg := layer_fg D
      rank := fun U hu => (layer_dim D U hu).trans (by rw [hr'])
      action := layer_action D _
      div := differential_index_six (p := p) hi hr' (Algebra.lsmul F F D)
        (fun r i => right_central (F := F) r (γ i)) x
      sub := paired_diff_image hp hp' x hx
      sup := paired_diff_kernel hc ha hp hp' x }
  obtain ⟨⟨M,T,d,fg,rank,act,div,sub,sup⟩⟩ := double_scaled C
  exact ⟨⟨M,T,d,fg,rank,act,div,sub,sup⟩⟩

theorem weak_of_index (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (k : ℕ) : WeakParity k a := by
  intro T _ _ x _ hx U hu hdeg
  obtain ⟨C⟩ := complex_six ha hi x hx
  obtain ⟨r,hr⟩ := hdeg.exists_lead
  filter_upwards [complex_tau C (space_fg x) hu hr] with i hi
  rw [pow_succ' (2:ℤ),Nat.cast_ofNat] at hi
  exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hi

#print axioms weak_of_index
end Kap15.Hilbert
