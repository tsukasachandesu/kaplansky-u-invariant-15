import H4Bertini
import H4SurfaceBridge

/-!
# 主因子に対して二つの切断を同時に動かす

OpenAICycles.md §04 の第一段。非正規な台も扱えるよう、位数だけを
見ず、各零点で有理関数の単元の代表を選ぶ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace H4.Generic.Cycles H4.LM
namespace H4.Work.T04.Moving
open H4.LM.Bertini
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k ι : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k))

section
variable [Fintype ι] (s : ι → Values X) (x : X)

/-- 点の剰余体が基礎体より大きくても、係数の悪い集合は k 線形。 -/
def bad : Submodule k (ι → k) where
  carrier := {b | Bertini.combine p s b x ∈ IsLocalRing.maximalIdeal (LocalRing x)}
  zero_mem' := by simp [Bertini.combine]
  add_mem' := by
    intro a b ha hb
    change Bertini.combine p s (a+b) x ∈ IsLocalRing.maximalIdeal (LocalRing x)
    have e : Bertini.combine p s (a+b) x = Bertini.combine p s a x + Bertini.combine p s b x := by
      simp only [Bertini.combine,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    rw [e]
    exact Ideal.add_mem _ ha hb
  smul_mem' := by
    intro r b hb
    change Bertini.combine p s (r • b) x ∈ IsLocalRing.maximalIdeal (LocalRing x)
    have e : Bertini.combine p s (r • b) x =
        X.presheaf.germ ⊤ x trivial (scalars p ⊤ r) * Bertini.combine p s b x := by
      simp only [Bertini.combine,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]
    rw [e]
    exact Ideal.mul_mem_left _ _ hb

theorem bad_ne_top (gen : ∃ j, IsUnit (s j x)) : bad p s x ≠ ⊤ := by
  classical
  obtain ⟨j,hj⟩ := gen
  let b := fun i : ι => if i = j then (1 : k) else 0
  intro h
  have hb : b ∈ bad p s x := h.symm ▸ Submodule.mem_top
  change Bertini.combine p s b x ∈ IsLocalRing.maximalIdeal (LocalRing x) at hb
  have e : Bertini.combine p s b x = s j x := by
    rw [Bertini.combine,Finset.sum_eq_single j]
    · simp [b]
    · intro i _ hi; simp [b,hi]
    · simp
  rw [e] at hb
  exact (IsLocalRing.mem_maximalIdeal _).mp hb hj
end

variable [Infinite k]

include p in
theorem section_avoiding {l : Line X} (h : Generated l)
    {S : Set X} (hf : S.Finite) :
    ∃ t : Values X, l.IsSection t ∧ ∀ x ∈ S, IsUnit (t x) := by
  obtain ⟨ι,inst,s,hs,gen⟩ := h
  let : Fintype ι := inst
  let : Finite S := hf
  obtain ⟨b,hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun x : S => bad p s x.val) (fun x => bad_ne_top p s x.val (gen x.val))
  refine ⟨Bertini.combine p s b,combine_section p hs gen b,fun x hx => ?_⟩
  by_contra hn
  exact hb ⟨x,hx⟩ ((IsLocalRing.mem_maximalIdeal _).mpr hn)

attribute [local instance] MvPolynomial.gradedAlgebra
variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

/-- 任意の点の直下の全特殊化で使う。同じ二つの切断を全ての枝で使える。 -/
theorem pair_at (qp : H4.LM.QuasiProjective p) (l : Line X) (x : X)
    (g : LocalRing x) (hg : IsUnit g) :
    ∃ (A : Line X) (s t : Values X), (l.tensor A).IsSection s ∧ A.IsSection t ∧
      IsUnit (s x) ∧ IsUnit (t x) ∧
      ∀ y : X, ∀ h : y ⋖ x, (¬ IsUnit (s y) ∨ ¬ IsUnit (t y)) →
        ∃ a : LocalRing y, IsUnit a ∧ germ h.1.le a = g := by
  obtain ⟨U,hx,a,ha⟩ := X.presheaf.exists_germ_eq g
  let W := X.basicOpen (U:=U) a
  have hxW : x ∈ W := (X.mem_basicOpen a x hx).mpr (ha.symm ▸ hg)
  have fin := (finite_boundary x W hxW).insert x
  obtain ⟨n,i,hi,_⟩ := qp
  obtain ⟨A,gl,ga⟩ := Bertini.Forms.generated_pair
    (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k) i l
  obtain ⟨s,hs,us⟩ := section_avoiding p gl fin
  obtain ⟨t,ht,ut⟩ := section_avoiding p ga fin
  refine ⟨A,s,t,hs,ht,us x (Set.mem_insert _ _),ut x (Set.mem_insert _ _),?_⟩
  intro y h hy
  have inside : y ∈ W := by
    by_contra hn
    have badPt : y ∈ insert x {v : X | v ⋖ x ∧ v ∉ W} := Set.mem_insert_of_mem _ ⟨h,hn⟩
    exact hy.elim (fun e => e (us _ badPt)) (fun e => e (ut _ badPt))
  have inU := X.basicOpen_le a inside
  exact ⟨X.presheaf.germ U y inU a,(X.mem_basicOpen a y inU).mp inside,
    (germ_of_section h.1.le inU a).trans ha⟩

/-- 主因子の各既約成分の一般点で消えない二つの切断を同時に得る。 -/
theorem pair_on_principal (qp : H4.LM.QuasiProjective p) (l : Line X)
    {z : H4.Generic.Cycles.Cycle X} (hz : Principal z) :
    ∃ (A : Line X) (s t : Values X), (l.tensor A).IsSection s ∧ A.IsSection t ∧
      ∀ y, z y ≠ 0 → IsUnit (s y) ∧ IsUnit (t y) := by
  obtain ⟨x,g,hg,supp,ord⟩ := hz
  obtain ⟨A,s,t,hs,ht,_,_,avoid⟩ := pair_at p qp l x g hg
  refine ⟨A,s,t,hs,ht,?_⟩
  intro y hy
  have h := supp y hy
  by_contra hn
  obtain ⟨a,ha,ea⟩ := avoid y h (not_and_or.mp hn)
  exact hy (order_unique h.1.le (ord y h) (ea ▸ order_zero_of_unit h.1.le a ha))

open Topology H4.LM.LogModel

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem unit_germ {l : Line X} {s : Values X} (hs : l.IsSection s)
    {x y : X} (h : x ⤳ y) (u : IsUnit (s x)) : IsUnit (germ h (s y)) := by
  obtain ⟨U,hy,a,e⟩ := hs y
  have eq : germ h (s y * ((l.frame y y)⁻¹).val) =
      s x * ((l.frame y x)⁻¹).val := by
    exact (congrArg (germ h) (e y hy).symm).trans ((germ_of_section h hy a).trans (e x _))
  rw [map_mul] at eq
  exact isUnit_of_mul_isUnit_left (eq.symm ▸ u.mul (Units.isUnit _))

/-- 余次元二の全ての点で、同じ切断対を局所交点数の交換に使う。 -/
theorem pair_for_exchange (qp : H4.LM.QuasiProjective p) (l : Line X)
    (g : (LocalRing (genericPoint X))ˣ) :
    ∃ (A : Line X) (s t : Values X), (l.tensor A).IsSection s ∧ A.IsSection t ∧
      ∀ y : X, s y ≠ 0 ∧ t y ≠ 0 ∧ Surface.Avoids g (s y) ∧ Surface.Avoids g (t y) := by
  obtain ⟨A,s,t,hs,ht,sx,tx,avoid⟩ := pair_at p qp l _ g.val g.isUnit
  refine ⟨A,s,t,hs,ht,fun y => ?_⟩
  have nonzero {b : Line X} {v : Values X} (hv : b.IsSection v)
      (vu : IsUnit (v (genericPoint X))) : v y ≠ 0 := by
    intro eq
    have h := unit_germ hv (genericPoint_specializes y) vu
    rw [eq,map_zero] at h
    exact h.ne_zero rfl
  refine ⟨nonzero hs sx,nonzero ht tx,?_,?_⟩
  · intro x h hx mem
    obtain ⟨a,ha,ea⟩ := avoid x hx (.inl (fun u => mem (unit_germ hs h u)))
    exact ⟨ha.unit,ea⟩
  · intro x h hx mem
    obtain ⟨a,ha,ea⟩ := avoid x hx (.inr (fun u => mem (unit_germ ht h u)))
    exact ⟨ha.unit,ea⟩

#print axioms pair_for_exchange
#print axioms pair_on_principal
#print axioms section_avoiding
#print axioms pair_at
end H4.Work.T04.Moving
end
