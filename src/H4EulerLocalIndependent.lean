import H4EulerLocalWord

/-!
# 双対数による連続切断の共通判定

一次の切断を先に置き、その後で同じ一次切断を法として冪になる切断を処理する。
重複度は各パラメータの独立性と、冪で生成されるイデアルの等式から決まる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Bertini H4.Work.T04.Surface H4.Work.T06
namespace H4.Stacks433.EulerGeometry.LocalCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.Euler
open scoped Classical
variable {ι : Type} {X : Scheme.{0}} {z : X} (a : ι → LocalRing z) (l : List ι)

def IndependentAt (K : Type) [Field K] (I : Ideal (LocalRing z)) (i : ι) : Prop :=
  ∃ g : LocalRing z →+* DualNumber K, IsLocalHom g ∧ I ≤ RingHom.ker g ∧
    g (a i) ≠ 0 ∧ g (a i) ∈ maximalIdeal _ ∧
    ∀ j ∈ l, i ≠ j → g (a j) = 0

variable {K : Type} [Field K]

theorem independent_param {I : Ideal (LocalRing z)} {i : ι} (s : IndependentAt a l K I i) :
    Parameter I (a i) := by
  obtain ⟨g,hg,h,e,m,_⟩ := s
  exact Parameter.detect g dual_square h e m

theorem independent_step {I : Ideal (LocalRing z)} {i j : ι} (s : IndependentAt a l K I i)
    (hj : j ∈ l) (ne : i ≠ j) : IndependentAt a l K (I ⊔ Ideal.span {a j}) i := by
  obtain ⟨g,hg,h,e,m,t⟩ := s
  exact ⟨g,hg,sup_le h ((Ideal.span_singleton_le_iff_mem _).mpr (t _ hj ne)),e,m,t⟩

theorem independent_chain (s : ι → Values X) (d : ι → ℕ) (basic : List ι)
    (incl : basic ⊆ l) (nd : l.Nodup) (ord : l.Pairwise fun i j => i ∈ basic ∨ j ∉ basic)
    (linear : ∀ i ∈ basic, s i z = a i ^ d i)
    (power : ∀ i ∈ l, i ∉ basic → ∀ I : Ideal (LocalRing z), (∀ j ∈ basic, a j ∈ I) →
      I ⊔ Ideal.span {s i z} = I ⊔ Ideal.span {a i ^ d i})
    (test : ∀ i ∈ l, IndependentAt a l K ⊥ i) :
    Along s z a d ⊥ l := by
  suffices ∀ (t : List ι) (I : Ideal (LocalRing z)), t ⊆ l → t.Nodup →
      (t.Pairwise fun i j => i ∈ basic ∨ j ∉ basic) →
      (∀ i ∈ basic, i ∉ t → a i ∈ I) →
      (∀ i ∈ t, IndependentAt a l K I i) → Along s z a d I t from
    this l ⊥ (List.Subset.refl _) nd ord
      (fun _ hi hn => (hn (incl hi)).elim) test
  intro t
  induction t with
  | nil => intros; trivial
  | cons i t ih =>
    intro I sub nod order prior tm
    obtain ⟨notmem,no⟩ := List.nodup_cons.mp nod
    obtain ⟨before,next⟩ := List.pairwise_cons.mp order
    have mem := sub List.mem_cons_self
    rw [Along]
    refine ⟨independent_param a l (tm i List.mem_cons_self),?_,?_⟩
    · by_cases h : i ∈ basic
      · rw [linear i h]
      apply power i mem h
      intro j hj
      apply prior j hj
      intro e
      rcases List.mem_cons.mp e with rfl|m
      · exact h hj
      exact ((before j m).resolve_left h) hj
    · apply ih _ (fun _ b => sub (List.mem_cons_of_mem _ b)) no next
      · intro j m e
        by_cases h : j = i
        · rw [h]
          exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
        exact Ideal.mem_sup_left (prior j m (by simp [e,h]))
      intro j m
      exact independent_step a l (tm j (List.mem_cons_of_mem _ m)) mem (fun h => notmem (h ▸ m))

#print axioms independent_chain

end H4.Stacks433.EulerGeometry.LocalCut
end
