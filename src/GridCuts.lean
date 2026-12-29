import GridRegular
import PairQuotient
import PrimeFiltration

/-! Realize forward differences by graded subquotients, uniformly in the other variable. -/
noncomputable section
namespace Kap15.Hilbert.Grid
open Submodule Kap15.Hilbert.Graded Filter
open scoped Pointwise
variable {F T : Type} [Field F] [Infinite F] [Field T] [Algebra F T]
variable {s t : Set T} {U : Submodule F T}

theorem cuts (hs : s.Finite) (ht : t.Finite) (hu : U.FG) (d : ℕ) :
    ∃ Z : ℕ → ℕ → Submodule F T, Stable s t Z ∧ Z ≤ Graded.layer (span F s) (span F t) U ∧
      ∀ᶠ i in atTop, ∀ j, dim (Graded.layer (span F s) (span F t) U (i+d) j) - dim (Z (i+d) j) =
        delta d (fun m => dim (Graded.layer (span F s) (span F t) U m j)) i := by
  let X := Graded.layer (span F s) (span F t) U
  have hx : Stable s t X := stable_layer _
  have hf : ∀ i j, (X i j).FG := finite_layer (fg_span hs) (fg_span ht) hu
  induction d with
  | zero =>
    refine ⟨fun _ _ => ⊥,⟨?_,?_⟩,fun _ _ => bot_le,Eventually.of_forall ?_⟩
    · simp only [Submodule.smul_bot,implies_true,le_refl]
    · simp only [Submodule.smul_bot,implies_true,le_refl]
    · intro i j
      simp [dim]
  | succ d ih =>
    obtain ⟨Z,hz,hle,he⟩ := ih
    obtain ⟨p,hr⟩ := (general_regular hs ht hu hz hle).exists
    refine ⟨Z ⊔ post X p.val,stable_sup hz (stable_post hx _),
      sup_le hle (post_le hx p.property),?_⟩
    filter_upwards [he,shift_event he 1,shift_event hr d] with i hi hi' hr'
    rw [Nat.add_comm 1] at hi'
    rw [Nat.add_comm d] at hr'
    intro j
    let g := fun m => dim (X m j)
    have hq := image_quotient ((LinearMap.lsmul T T p.val).restrictScalars F)
      (hf (i+d) j) ((hf (i+d+1) j).of_le (hle (i+d+1) j)) (hle (i+d) j)
      (fun u hu' => ⟨hr' j u hu',fun h => hz.left _ _ (Submodule.smul_mem_smul p.property h)⟩)
    have ha : g (i+d) - dim (Z (i+d) j) = delta d g i := hi j
    have hb : g (i+1+d) - dim (Z (i+1+d) j) = delta d g (i+1) := hi' j
    rw [show i+1+d=i+d+1 by omega] at hb
    rw [←diff_delta,diff_apply,←Nat.add_assoc,Pi.sup_apply,Pi.sup_apply,post_apply]
    change g (i+d+1) - dim _ = delta d g (i+1) - delta d g i
    rw [←ha,←hb]
    dsimp only [g]
    omega

theorem parity_cuts {n k : ℕ} {a : Fin n → F} {x : Fin n → T} {V : Submodule F T}
    (h : GrowthParity k a) (hv : V.FG) (hu : U.FG)
    (hq : (∑ i,algebraMap F T (a i) * x i ^ 2) = 0) (d : ℕ) :
    ∀ᶠ m in atTop, TailDeg (k+1)
      (fun j => delta d (fun i => dim (V^i * (space F x ^ j * U))) m) →
        EvenSection k (fun j => delta d (fun i => dim (V^i * (space F x ^ j * U))) m) := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hv
  obtain ⟨Z,hz,hle,he⟩ := cuts hs (Set.finite_range x) hu d
  filter_upwards [he] with m hm
  let A := (span F s)^(m+d) * U
  have hA : A.FG := ((fg_span hs).pow _).mul hu
  have hc : Coherent (space F x) (Z (m+d)) := hz.right _
  have heq (j) :
      Graded.layer (span F s) (span F (Set.range x)) U (m+d) j = space F x ^ j * A := by
    rw [layer_swap]
    rfl
  have hb (j) : Z (m+d) j ≤ space F x ^ j * A := (hle _ _).trans_eq (heq j)
  have hr : (fun j => delta d (fun i => dim ((span F s)^i * (space F x ^ j * U))) m) =
      (fun j => dim (space F x ^ j * A) - dim (Z (m+d) j)) := by
    ext j
    rw [←heq]
    exact (hm j).symm
  rw [hr]
  exact parity_quotient h hA hc hb (by intro j u _; rw [hq,zero_mul]; exact zero_mem _)

#print axioms parity_cuts
end Kap15.Hilbert.Grid
end
