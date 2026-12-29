import SectionMotion

/-! Recover the unshifted rows on the entire quadric. -/
noncomputable section
namespace Kap15.Moving
open QuadraticMap Submodule
variable {F A E V σ τ : Type} [Field F] [CommRing A] [Algebra F A]
    [AddCommGroup V] [Module A V]

theorem slide_neg (q : QuadraticForm A V) (u v x : V)
    (hu : q u = 0) (hv : polar q u v = 0) :
    slide q u (slide q u x v) (-v) = x := by
  simp only [slide,polar_sub_right,polar_add_right,polar_smul_right,
    polar_sub_left,polar_add_left,polar_smul_left,polar_neg_right,polar_self,
    q.map_neg,hu,hv,smul_eq_mul]
  module

theorem motion_neg (q : QuadraticForm A V) (u e t x : V)
    (hu : q u = 0) (he : polar q u e = 1) :
    motion q u e (-t) (motion q u e t x) = x := by
  have ht : tangent q u e (-t) = -tangent q u e t := by
    rw [tangent,tangent,polar_neg_right,neg_smul]
    abel
  rw [motion,motion,ht]
  exact slide_neg q u _ x hu (tangent_perp _ _ _ _ he)

variable [Fintype σ] [DecidableEq σ] (a : σ → F) (u e : τ → σ → F)
    {a u e}

theorem turn_neg (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    (t : τ → σ → A) (l : List τ) (x : σ → A) :
    turn a u e (-t) l.reverse (turn a u e t l x) = x := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have hq := (diagonal_map a (Algebra.ofId F A) (u k)).symm
    have hp := (polar_map a (Algebra.ofId F A) (u k) (e k)).symm
    rw [hu,map_zero] at hq
    rw [he,map_one] at hp
    change diagonal a A (algebraMap F A ∘ u k) = 0 at hq
    change polar (diagonal a A) (algebraMap F A ∘ u k) (algebraMap F A ∘ e k) = 1 at hp
    rw [List.reverse_cons,turn_append,turn,turn,turn,Pi.neg_apply,motion_neg _ _ _ _ _ hq hp]
    exact ih

variable [Field E] [Algebra F E] [Algebra E A] [IsScalarTower F E A]

theorem turn_sub (a : σ → F) (u e : τ → σ → F) (t : τ → σ → E)
    (l : List τ) (x : σ → A) :
    span E (Set.range (turn a u e (fun k => algebraMap E A ∘ t k) l x)) ≤ span E (Set.range x) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [turn_expand]
  apply Submodule.sum_mem
  intro k _
  let j := IsScalarTower.toAlgHom F E A
  have hj : j ∘ (Pi.single k 1 : σ → E) = Pi.single k 1 := by
    ext m
    by_cases h : m = k <;> simp [Pi.single_apply,h]
  have ht := congrFun (turn_map a u e j t l (Pi.single k 1)) i
  rw [hj] at ht
  change j (turn a u e t l (Pi.single k 1) i) =
    turn a u e (fun m => algebraMap E A ∘ t m) l (Pi.single k 1) i at ht
  rw [← ht]
  change algebraMap E A (turn a u e t l (Pi.single k 1) i) * x k ∈ span E (Set.range x)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self k))

theorem turn_span (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    (t : τ → σ → E) (l : List τ) (x : σ → A) :
    span E (Set.range (turn a u e (fun k => algebraMap E A ∘ t k) l x)) = span E (Set.range x) := by
  apply le_antisymm (turn_sub _ _ _ _ _ _)
  have h := turn_sub a u e (-t) l.reverse
    (turn a u e (fun k => algebraMap E A ∘ t k) l x)
  have hn : (fun k => algebraMap E A ∘ (-t) k) = -(fun k => algebraMap E A ∘ t k) := by
    funext k i
    simp
  rw [hn,turn_neg hu he] at h
  exact h

def Dilation.change {x y : σ → A} (D : Dilation E x)
    (h : span E (Set.range y) = span E (Set.range x)) : Dilation E y where
  toAlgHom := D.toAlgHom
  coord i := D.linear (h ▸ (show y i ∈ span E (Set.range y) from subset_span (Set.mem_range_self i)))
  generates := by rw [← Algebra.adjoin_span,h,Algebra.adjoin_span,D.generates]

#print axioms turn_span
end Kap15.Moving
end

