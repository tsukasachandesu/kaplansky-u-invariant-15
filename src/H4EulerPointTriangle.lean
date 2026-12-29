import H4EulerPointSlots
import H4EulerLocalWord

/-!
# 共通零点の一意性と対角の平方

体上では上三角に残り得る成分を直交性で消す。局所環では対角ごとに
二次式を用い、先行する線形条件を法として平方に帰着する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}

namespace Column

theorem concentrated {d : Fin 3 → F} (hd : d 0 ≠ 0) (u : Col → Column F)
    (nz : ∀ i, (u i).x = 0 → (u i).y = 0 → (u i).z = 0 → False)
    (q : ∀ i, quad d (u i) = 0) (p : ∀ i j, pair d (u i) (u j) = 0)
    (zero : ∀ a ∈ Slot.all, a.eqn (u a.col) = 0) :
    ∀ i, (u i).x i ≠ 0 ∧ u i = mul ((u i).x i) (axis F i) := by
  have x (i j : Col) (h : j ≠ i) : (u i).x j = 0 := zero _ (Slot.left_all i j h)
  have y (i j : Col) (h : i ≤ j) : (u i).y j = 0 := by
    rcases h.eq_or_lt with rfl|lt
    · exact zero _ (Slot.extra_all i 0)
    exact zero _ (Slot.right_all i j lt)
  have t (i : Col) : (u i).z 1 = 0 := zero _ (Slot.extra_all i 1)
  have s (i : Col) : (u i).z 2 = 0 := zero _ (Slot.extra_all i 2)
  have z (i : Col) : (u i).z = 0 := by
    have b : ∑ j, (u i).x j * (u i).y j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases h : j = i
      · rw [h,y i i le_rfl,mul_zero]
      rw [x i j h,zero_mul]
    have a := q i
    rw [quad,b,zero_add] at a
    have l : (u i).z 0 = 0 := by
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
        show (0 : Fin 2).succ = 1 from rfl,show (0 : Fin 1).succ.succ = 2 from rfl,
        t,s,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at a
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left hd)
    funext k
    fin_cases k
    · exact l
    · exact t i
    · exact s i
  have tri (i : Col) : (u i).y = 0 ∧ (u i).x i ≠ 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have a : (u i).y = 0 := by
        funext j
        rcases le_or_gt i j with h|h
        · exact y i j h
        obtain ⟨v,w⟩ := ih j h
        have hp := p j i
        simp only [pair,v,z,Pi.zero_apply,zero_mul,mul_zero,add_zero,Finset.sum_const_zero] at hp
        rw [Finset.sum_eq_single j] at hp
        · exact (mul_eq_zero.mp hp).resolve_left w
        · intro k _ ne
          rw [x j k ne,zero_mul]
        · simp
      exact ⟨a,fun h => nz i (funext fun j => if e : j = i then e.symm ▸ h else x i j e) a (z i)⟩
  intro i
  refine ⟨(tri i).2,?_⟩
  have ax : (u i).x = fun j => (u i).x i * (if j = i then 1 else 0) := by
    funext j
    split
    · subst j; simp
    · rw [x i j ‹_›,mul_zero]
  conv => lhs; change Column.mk (u i).x (u i).y (u i).z
  simp only [mul,axis,Pi.zero_apply,mul_zero]
  rw [ax,(tri i).1,z]
  simp only [↓reduceIte,mul_one]
  rfl

end Column
#print axioms Column.concentrated

theorem span_mod {I : Ideal R} {a b : R} (u v : R) (hu : IsUnit u) (hv : IsUnit v)
    (h : Ideal.Quotient.mk I (u*a) = Ideal.Quotient.mk I (v*b)) :
    I ⊔ Ideal.span {a} = I ⊔ Ideal.span {b} := by
  let t := Ideal.Quotient.mk I
  have e : Ideal.map t (Ideal.span {u*a}) = Ideal.map t (Ideal.span {v*b}) := by
    rw [Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,h]
  have g := congrArg (Ideal.comap t) e
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot,Ideal.mk_ker,Ideal.span_singleton_mul_left_unit hu,
    Ideal.span_singleton_mul_left_unit hv,sup_comm,sup_comm _ I] at g
  exact g

theorem square_mod {d : Fin 3 → R} (hd : IsUnit (d 0)) (u : Col → Column R)
    (q : ∀ i, Column.quad d (u i) = 0) (hu : ∀ i, IsUnit ((u i).x i))
    (I : Ideal R) (h : ∀ a ∈ Slot.linear, a.param (u a.col) ∈ I) (i : Col) :
    I ⊔ Ideal.span {(u i).y i} = I ⊔ Ideal.span {(u i).z 0 ^ 2} := by
  let t := Ideal.Quotient.mk I
  have x (j : Col) (ne : j ≠ i) : t ((u i).x j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h _ ((Slot.in_left i j).mpr ne))
  have a : t ((u i).z 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h _ ((Slot.in_extra i 1).mpr (by decide)))
  have b : t ((u i).z 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h _ ((Slot.in_extra i 2).mpr (by decide)))
  have e : t (Column.quad d (u i)) = 0 := by rw [q,map_zero]
  rw [Column.quad,map_add,map_sum,Finset.sum_eq_single i] at e
  · rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at e
    change t ((u i).x i * (u i).y i) +
      t (d 0 * (u i).z 0 ^ 2 + (d 1 * (u i).z 1 ^ 2 + d 2 * (u i).z 2 ^ 2)) = 0 at e
    rw [map_add,map_add,map_mul t (d 1),map_mul t (d 2),map_pow,map_pow,a,b] at e
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at e
    apply span_mod _ _ (hu i) hd.neg
    rw [neg_mul,map_neg]
    exact eq_neg_of_add_eq_zero_left e
  · intro j _ ne
    rw [map_mul,x j ne,zero_mul]
  · simp

#print axioms square_mod

end H4.Stacks433.Two.Ground.PointCut
end
