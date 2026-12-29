import H4EtaleLength
import H4LowCover
import Mathlib.RingTheory.LocalRing.Quotient

/-! # 被約閉部分の局所方程式を元の茎の余長へ戻す -/
noncomputable section
open IsLocalRing H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Etale
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R : Type} [CommRing R] (I : Ideal R)

theorem regular_quot (rad : I.IsRadical) (a : R)
    (away : ∀ P ∈ I.minimalPrimes, a ∉ P) :
    Ideal.Quotient.mk I a ∈ nonZeroDivisors (R ⧸ I) := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro y
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
  intro mul
  rw [← rad.radical,← Ideal.sInf_minimalPrimes]
  exact Ideal.mem_sInf.mpr fun P h => (h.isPrime.mem_or_mem (h.le mul)).resolve_right (away P h)

theorem height_quot (a : R) (J : Ideal (R ⧸ I)) :
    Order.coheight (J ⊔ Ideal.span {Ideal.Quotient.mk I a}) =
      Order.coheight (J.comap (Ideal.Quotient.mk I) ⊔ Ideal.span {a}) := by
  let f := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  rw [← closed_coheight_comap f hs]
  have eq : (J.comap f ⊔ Ideal.span {a}).map f = J ⊔ Ideal.span {f a} := by
    rw [Ideal.map_sup,Ideal.map_comap_of_surjective _ hs,Ideal.map_span,Set.image_singleton]
  rw [← eq,Ideal.comap_map_of_surjective _ hs,sup_eq_left.mpr]
  exact le_trans (Ideal.comap_mono bot_le) le_sup_left

variable [IsNoetherianRing R] [IsLocalRing R]
def primes := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).toFinset

theorem relative (ht : I ≠ ⊤) (rad : I.IsRadical)
    (dim : ∀ J : Ideal R, J.IsPrime → I ≤ J → J ∈ I.minimalPrimes ∨ J = maximalIdeal R)
    (a : R) (away : ∀ P ∈ I.minimalPrimes, a ∉ P)
    (fin : Order.coheight (I ⊔ Ideal.span {a}) ≠ ⊤) :
    ((Order.coheight (I ⊔ Ideal.span {a})).toNat : ℤ) =
      ∑ P ∈ primes I, ((Order.coheight (P ⊔ Ideal.span {a})).toNat : ℤ) := by
  let f := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have inj := Ideal.comap_injective_of_surjective f hs
  have zero : (⊥ : Ideal (R ⧸ I)).comap f = I := Ideal.mk_ker
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  have := IsLocalRing.of_surjective' f hs
  have := IsLocalHom.of_surjective f hs
  have := (Ideal.isRadical_iff_quotient_reduced _).mp rad
  have pull : I.minimalPrimes = Ideal.comap f '' (⊥ : Ideal (R ⧸ I)).minimalPrimes := by
    rw [← Ideal.comap_minimalPrimes_eq_of_surjective hs,zero]
  have d (J : Ideal (R ⧸ I)) (h : J.IsPrime) (n : J ∉ (⊥ : Ideal (R ⧸ I)).minimalPrimes) :
      J = maximalIdeal _ := by
    have le : I ≤ J.comap f := le_trans zero.ge (Ideal.comap_mono bot_le)
    apply inj
    have hm : (maximalIdeal (R ⧸ I)).comap f = maximalIdeal R := by
      ext b
      change ¬IsUnit (f b) ↔ ¬IsUnit b
      rw [isUnit_map_iff]
    rw [hm]
    refine (dim (J.comap f) inferInstance le).resolve_left ?_
    rw [pull]
    rintro ⟨P,hP,e⟩
    exact n ((inj e) ▸ hP)
  have eq : Order.coheight (Ideal.span {f a}) = Order.coheight (I ⊔ Ideal.span {a}) := by
    have e := height_quot I a ⊥
    change Order.coheight (⊥ ⊔ Ideal.span {f a}) = Order.coheight (Ideal.comap f ⊥ ⊔ Ideal.span {a}) at e
    rw [zero] at e
    simpa using e
  have fi : IsFiniteLength (R ⧸ I) ((R ⧸ I) ⧸ Ideal.span {f a,0}) := by
    apply Module.length_ne_top_iff.mp
    rw [Module.length_quotient,Ideal.span_insert]
    simpa using eq.trans_ne fin
  rw [← eq,branches (f a) (regular_quot I rad a away) fi d]
  simp only [Ideal.span_singleton_zero]
  refine Finset.sum_bij (fun J _ => J.comap f) ?_ (fun _ _ _ _ e => inj e) ?_
    (fun J _ => by rw [height_quot])
  · intro J hJ
    rw [primes,Set.Finite.mem_toFinset,pull]
    exact ⟨J,(Set.Finite.mem_toFinset _).mp hJ,rfl⟩
  · intro J hJ
    rw [primes,Set.Finite.mem_toFinset,pull] at hJ
    obtain ⟨P,hP,rfl⟩ := hJ
    exact ⟨P,(Set.Finite.mem_toFinset _).mpr hP,rfl⟩

#print axioms relative
end H4.Etale
end
