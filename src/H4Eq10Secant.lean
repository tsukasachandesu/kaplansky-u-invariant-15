import H4Eq10Reduced

/-! # 一本の割線の二つの枝。指定点側では茎のイデアルまで一致する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open Spread Transverse
variable {c : Fin 3 → k}

def comparison (p : X ⟶ Spec (.of k)) (a : Axis → Values X) (c : Fin 3 → k) : Set X :=
  locus (planeEq a) ∩ locus (lines p a c)

variable (h : Grid p L d a) {z : X}

include h in
theorem secant_product (I : Ideal (LocalRing z)) (v : ∀ j, secant p a c j z ∈ I) :
    a (ax 0) z * a (ay 0) z ∈ I := by
  have e := h.relation z
  unfold quad at e
  rw [Fin.sum_univ_succ,add_assoc] at e
  rw [eq_neg_of_add_eq_zero_left e]
  refine I.neg_mem (I.add_mem (I.sum_mem fun j _ => ?_) (I.sum_mem fun l _ => ?_))
  · exact I.mul_mem_left _ (v (.inl (.inr j)))
  · rw [pow_two]
    exact I.mul_mem_left _ (I.mul_mem_left _ (v (.inl (.inl l))))

theorem secant_point (I : Ideal (LocalRing z)) (c : Fin 3 → k)
    (x0 : a (ax 0) z ∈ I) (v : ∀ j, secant p a c j z ∈ I) : ∀ l, pointEq a l z ∈ I := by
  rintro (l|j)
  · exact v (.inl l)
  cases j using Fin.cases with
  | zero => exact x0
  | succ j =>
    have h : a (ax j.succ) z - κ p z (c j) * a (ax 0) z ∈ I := v (.inr j)
    have w := I.add_mem h (I.mul_mem_left (κ p z (c j)) x0)
    rw [sub_add_cancel] at w
    exact w

theorem point_secant (I : Ideal (LocalRing z)) (v : ∀ l, pointEq a l z ∈ I) (j : Compare) :
    secant p a c j z ∈ I := by
  rcases j with l|l
  · exact v (.inl l)
  exact I.sub_mem (v (.inr l.succ)) (I.mul_mem_left _ (v (.inr 0)))

include h in
theorem point_span (c : Fin 3 → k) (u : IsUnit (a (ay 0) z)) :
    Ideal.span (Set.range fun l => pointEq a l z) =
      Ideal.span (Set.range fun j => secant p a c j z) := by
  let I := Ideal.span (Set.range fun j => secant p a c j z)
  have mem (j) : secant p a c j z ∈ I := Ideal.subset_span ⟨j,rfl⟩
  have x0 := (I.unit_mul_mem_iff_mem u).mp
    (by rw [mul_comm]; exact secant_product h I mem)
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨l,rfl⟩
  · exact secant_point (p:=p) (a:=a) I c x0 mem l
  · exact point_secant (p:=p) (c:=c) (a:=a) (Ideal.span (Set.range fun l => pointEq a l z))
      (fun i => Ideal.subset_span ⟨i,rfl⟩) l

include h in
theorem compare_pivot (v : z ∈ comparison p a c) : IsUnit (a (ax 0) z) := by
  by_contra hn
  obtain ⟨j,hj⟩ := h.pivot v.1
  have sec : ∀ l, secant p a c l z ∈ maximalIdeal (LocalRing z) := by
    rintro (l|l)
    · exact (mem_maximalIdeal _).mpr (short_of_plane (z:=z) (a:=a)
        (P:=fun x => ¬ IsUnit x) 0 v.1 l)
    exact (mem_maximalIdeal _).mpr (v.2 l)
  exact (mem_maximalIdeal _).mp (secant_point (p:=p) (a:=a) _ c
    ((mem_maximalIdeal _).mpr hn) sec (.inr j)) hj

include h in
theorem secant_union (c : Fin 3 → k) :
    locus (secant p a c) = comparison p a c ∪ locus (pointEq a) := by
  ext z
  let I := maximalIdeal (LocalRing z)
  constructor
  · intro v
    have mem (j) : secant p a c j z ∈ I := (mem_maximalIdeal _).mpr (v j)
    by_cases hx : IsUnit (a (ax 0) z)
    · exact Or.inl ⟨fun l => (mem_maximalIdeal _).mp
        (h.pivot_ideal hx I (fun j => mem (.inl j)) l),fun l => v (.inr l)⟩
    exact Or.inr fun l => (mem_maximalIdeal _).mp
      (secant_point (a:=a) (p:=p) I c ((mem_maximalIdeal _).mpr hx) mem l)
  · rintro (v|v)
    · rintro (l|l)
      · exact short_of_plane (z:=z) (a:=a) (P:=fun x => ¬ IsUnit x) 0 v.1 l
      exact v.2 l
    exact fun j => (mem_maximalIdeal _).mp (point_secant (p:=p) (c:=c) (a:=a) I
      (fun l => (mem_maximalIdeal _).mpr (v l)) j)

include h in
theorem separate (c : Fin 3 → k) : Disjoint (comparison p a c) (locus (pointEq a)) :=
  Set.disjoint_left.mpr fun _ hv hn => hn (.inr 0) (compare_pivot h hv)

#print axioms point_span
#print axioms secant_union
end H4.Stacks433.Eq10
end
