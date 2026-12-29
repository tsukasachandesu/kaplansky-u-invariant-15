import MotionOuter

/-!
# Isolating one block of independent parameters
Replace one block by new variables, then specialize those variables back.
No permutation of fraction field towers is necessary.
-/
noncomputable section
namespace Kap15.Moving
open MvPolynomial
variable {F A σ τ : Type} [CommRing F] [CommRing A] [Algebra F A] [DecidableEq τ]

abbrev Params (τ σ A : Type) [CommRing A] := MvPolynomial (τ × σ) A
def knobs (A : Type) [CommRing A] (k : τ) (i : σ) : Params τ σ A := X (k,i)

def replace (k : τ) : Params τ σ A →ₐ[F] MvPolynomial σ (Params τ σ A) :=
  (aeval (R := A) (fun p : τ × σ =>
    if p.1 = k then (X p.2 : MvPolynomial σ (Params τ σ A)) else C (X p))).restrictScalars F

theorem replace_C (k : τ) (x : A) :
    replace (F := F) (σ := σ) k (C x) = C (C x) := by
  unfold replace
  rw [AlgHom.restrictScalars_apply,aeval_C]
  rfl

theorem replace_knobs (k j : τ) (i : σ) :
    replace (F := F) k (knobs A j i) = if j = k then X i else C (knobs A j i) := by
  unfold knobs replace
  rw [AlgHom.restrictScalars_apply,aeval_X]

theorem replace_same (k : τ) :
    replace (F := F) k ∘ (knobs A k : σ → _) = X := by
  funext i
  rw [Function.comp_apply,replace_knobs,if_pos rfl]

theorem replace_diff {k j : τ} (h : j ≠ k) :
    replace (F := F) k ∘ (knobs A j : σ → _) = C ∘ knobs A j := by
  funext i
  rw [Function.comp_apply,replace_knobs,if_neg h]
  rfl

theorem restore (k : τ) (f : Params τ σ A) :
    aeval (knobs A k) (replace (F := F) k f) = f := by
  induction f using MvPolynomial.induction_on with
  | C x => rw [replace_C,aeval_C];rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p z hp =>
    rcases z with ⟨j,i⟩
    change aeval _ (replace (F := F) k (p * knobs A j i)) = _
    rw [map_mul,map_mul,hp,replace_knobs]
    split
    · subst j
      rw [aeval_X]
      rfl
    · rw [aeval_C]
      rfl

variable [Fintype σ] [DecidableEq σ]
    (a : σ → F) (u e : τ → σ → F)

def rotated (l : List τ) (x : σ → A) := turn a u e (knobs A) l (C ∘ x)

set_option maxHeartbeats 950000 in
theorem replace_off {k : τ} {l : List τ} (hl : k ∉ l) (x : σ → A) :
    replace (F := F) k ∘ rotated a u e l x = C ∘ rotated a u e l x := by
  let j := IsScalarTower.toAlgHom F (Params τ σ A) (MvPolynomial σ (Params τ σ A))
  change _ = j ∘ rotated a u e l x
  unfold rotated
  rw [turn_map,turn_map]
  have h : replace (F := F) k ∘ (C ∘ x : σ → Params τ σ A) = j ∘ (C ∘ x) :=
    by
      funext i
      simp only [Function.comp_apply,replace_C]
      rfl
  rw [h]
  exact turn_congr a u e (fun i hi => replace_diff (F := F) (A := A) (by
    intro heq; exact hl (heq ▸ hi))) _

attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option maxHeartbeats 950000 in
theorem replace_head {k : τ} {r : List τ} (hr : k ∉ r) (x : σ → A) :
    replace (F := F) k ∘ rotated a u e (k::r) x =
      moved a (u k) (e k) (rotated a u e r x) := by
  let j := replace (F := F) (σ := σ) (A := A) k
  have hv (v : σ → F) :
      j ∘ (algebraMap F (Params τ σ A) ∘ v) = algebraMap F (MvPolynomial σ (Params τ σ A)) ∘ v :=
    by
      funext i
      simp only [Function.comp_apply,j.commutes]
  change j ∘ motion (diagonal a (Params τ σ A)) (algebraMap F (Params τ σ A) ∘ u k) (algebraMap F (Params τ σ A) ∘ e k) (knobs A k) (rotated a u e r x) = _
  rw [motion_map,hv,hv]
  unfold j
  rw [replace_off a u e hr,replace_same]
  rfl

set_option maxHeartbeats 950000 in
theorem replace_word {k : τ} {l r : List τ} (hl : k ∉ l) (hr : k ∉ r) (x : σ → A) :
    replace (F := F) k ∘ rotated a u e (l ++ k::r) x =
      afterChart a u e (knobs F) l k (rotated a u e r x) := by
  unfold rotated
  rw [turn_append,turn_map,show replace (F := F) k ∘ turn a u e (knobs A) (k::r) (C ∘ x) =
    moved a (u k) (e k) (rotated a u e r x) from replace_head a u e hr x]
  refine turn_congr a u e ?_ _
  intro i hi
  have hn : i ≠ k := by intro heq; exact hl (heq ▸ hi)
  rw [replace_diff (F := F) hn]
  funext j
  simp [knobs]

end Kap15.Moving
end

