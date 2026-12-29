import SpinGrowth
import SpinShift

/-! The geometric balance statement needed to combine the two Clifford images. -/

namespace Kap15.Hilbert
open Module Filter Kap15.Hilbert.Graded
open scoped TensorProduct Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L] {b : Fin 16 → F}

theorem layer_bot (F L W : Type) [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] : layer W (⊥ : Submodule F L) = ⊥ := by
  rw [← mul_one (⊥ : Submodule F L), layer_action, Submodule.bot_smul]

def PairBalance (F L : Type) [Field F] [Field L] [Algebra F L] : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module F M] [Module L M]
    [IsScalarTower F L M] [FiniteDimensional L M]
    {B : (Fin 16 → F) →ₗ[F] (Fin 16 → F) →ₗ[F] F} {g : (Fin 16 → F) →ₗ[F] L}
    {C : (Fin 16 → F) → (Fin 16 → F) → Bool → End L M}
    {Y : Bool → ℕ → Submodule F M} {V : Submodule F L},
    V.FG → TailDeg 3 (growth V) → 10 ≤ finrank F (Fin 16 → F) →
    (∀ v w, B v w = B w v) → (∀ v, (∀ w, B v w = 0) → v = 0) →
    g.range = V → PairAction B g C Y →
    (∀ s i, Y s i = V^i • Y s 0) → (∀ s, (Y s 0).FG) →
    (∀ s, TailDeg 3 (fun n => dim (Y s n))) →
    (∀ᶠ n in atTop, dim (Y true (n+1)) - dim (Y false (n+1)) =
      dim (Y true n) - dim (Y false n)) →
    ∀ᶠ n in atTop, finrank F (Y true n) = finrank F (Y false n)

set_option maxHeartbeats 950000 in
theorem balanced_of_pair [CharZero F] (hb : ∀ i, b i ≠ 0)
    (x : Fin 16 → L) (hx : (∑ i, algebraMap F L (b i) * x i ^ 2) = 0)
    (h : PairBalance F L) : Balanced F L b x := by
  intro W _ _ _ c hc P Q hp hq hp' hq' V U hu hd
  by_cases hne : U = ⊥
  · subst U
    refine Eventually.of_forall fun m => ?_
    rw [Submodule.mul_bot,layer_bot,Submodule.map_bot,Submodule.map_bot]
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  obtain ⟨B,g,C,hs,hn,he,hC⟩ := spin_action hb hc hp hq hp' hq' x U
  have hr : 10 ≤ finrank F (Fin 16 → F) := by simp
  exact h (M := L ⊗[F] W) (B := B) (g := g) (C := C) (Y := imageLayer P Q x U)
    hv (growth_of_section hv hu hne hd) hr hs hn he hC
    (imageLayer_pow P Q x U) (imageLayer_fg P Q x hu) (imageLayer_growth P Q x hu hd)
    (imageLayer_shift hb hc hp hq hp' hq' x hx hu)

end Kap15.Hilbert
