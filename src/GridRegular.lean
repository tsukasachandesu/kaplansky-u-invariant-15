import GridInduction

/-! Regularity in the first variable uniformly in the other. -/
noncomputable section
namespace Kap15.Hilbert.Grid
open Submodule Kap15.Hilbert.Graded Filter
open scoped Pointwise
variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]

variable {s t : Set L} {X Y Z : ℕ → ℕ → Submodule F M}

def Regular (X Z : ℕ → ℕ → Submodule F M) (p : L) : Prop :=
  ∀ᶠ i in atTop, ∀ j, ∀ z ∈ X i j, p • z ∈ Z (i+1) j → z ∈ Z i j

theorem regular_split {a p : L} (hx : Stable s t X) (hz : Stable s t Z)
    (ht : p ∈ span F s)
    (h1 : Regular X (pre X Z a) p) (h2 : Regular X (Z ⊔ post X a) p) :
    Regular X Z p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h1
  obtain ⟨P,hP⟩ := eventually_atTop.mp h2
  refine eventually_atTop.mpr ⟨max (N+1) P,?_⟩
  intro n hn j z hz' he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hs := hP (i+1) (by omega) j z hz' (show p • z ∈ _ from
    (le_sup_left : Z (i+1+1) j ≤ Z (i+1+1) j ⊔ post X a (i+1+1) j) he)
  simp only [Pi.sup_apply,post_apply] at hs
  obtain ⟨u,hu,v,⟨w,hw,rfl⟩,rfl⟩ := mem_sup.mp hs
  change p • (u + a • w) ∈ Z _ _ at he
  rw [smul_add,smul_comm p a] at he
  have hu' : p • u ∈ Z (i+1+1) j := hz.left _ _ (Submodule.smul_mem_smul ht hu)
  have hw' := hN i (by omega) j w hw ⟨hx.left _ _ (Submodule.smul_mem_smul ht hw),
    show a • (p • w) ∈ Z (i+1+1) j from by simpa only [add_sub_cancel_left] using (Z _ _).sub_mem he hu'⟩
  exact add_mem hu hw'.2

theorem general_regular [Infinite F] {U : Submodule F M} (hs : s.Finite) (ht : t.Finite)
    (hu : U.FG) (hy : Stable s t Y) (hb : Y ≤ Graded.layer (span F s) (span F t) U) :
    ∀ᶠ p in general F (span F s), Regular (Graded.layer (span F s) (span F t) U) Y p.val := by
  let X := Graded.layer (span F s) (span F t) U
  have hx : Stable s t X := stable_layer _
  apply induction_grid hs ht hu (fun T => ∀ᶠ p in general F (span F s), Regular X T p.val) _ hy hb
  intro Z hz hZ ih
  let P := fun p : span F s => ∃ i j, ∃ z ∈ X i j, p.val • z ∉ Z (i+1) j
  by_cases h : ∃ p, P p
  · by_cases e : ∃ p : span F s, ¬ Regular X Z p.val ∧ P p
    · obtain ⟨p,hi,i,j,z,hz',hne⟩ := e
      have h1 : Z < pre X Z p.val := by
        refine ⟨fun i j v h => ⟨hZ _ _ h,hz.left _ _ (Submodule.smul_mem_smul p.property h)⟩,?_⟩
        intro le
        exact hi (Eventually.of_forall fun i j v hv' he => le i j ⟨hv',he⟩)
      have h2 : Z < Z ⊔ post X p.val := by
        refine ⟨le_sup_left,fun le => hne ?_⟩
        have hl := (sup_le_iff.mp le).2 (i+1) j
        rw [post_apply] at hl
        exact hl ⟨_,hz',rfl⟩
      have hp := ih _ (stable_pre hx hz p.val) (fun _ _ => inf_le_left) h1
      have hq := ih _ (stable_sup hz (stable_post hx _)) (sup_le hZ (post_le hx p.property)) h2
      exact (hp.and hq).mono fun q hq' => regular_split hx hz q.property hq'.1 hq'.2
    · have op : ∀ᶠ p in general F (span F s), P p := by
        apply general_event h
        rintro x ⟨i,j,z,hz',hn⟩ y
        filter_upwards [avoid_quadratic hn (y.val • z) 0] with r hr
        refine ⟨i,j,z,hz',?_⟩
        change (x.val + r • y.val) • z ∉ _
        simpa only [add_smul,smul_assoc,smul_zero,add_zero] using hr
      exact op.mono fun p hp => Classical.byContradiction fun bad => e ⟨p,bad,hp⟩
  · apply Eventually.of_forall
    intro p
    refine eventually_atTop.mpr ⟨1,?_⟩
    intro n hn j z hz' _
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hb : span F s • X i j ≤ Z (i+1) j := by
      refine Submodule.smul_le.mpr ?_
      intro x hx' u hu'
      exact Classical.byContradiction fun he => h ⟨⟨x,hx'⟩,i,j,u,hu',he⟩
    exact hb (by rw [←layer_succ]; exact hz')

#print axioms general_regular

end Kap15.Hilbert.Grid
end
