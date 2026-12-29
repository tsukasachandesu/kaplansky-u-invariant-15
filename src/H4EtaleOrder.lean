import H4EtaleQuotient
import H4EtaleComponents

/-! # 分離拡大前の一つの余長を、実際の逆像点ごとの余長に分ける -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T04.Surface H4.LM.BaseChange
namespace H4.Etale
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
variable {X W : Scheme.{0}} (p : W ⟶ X) [Flat p] [∀ x, T1Space (p.fiber x)]
    [IsLocallyNoetherian X] [GeometricallyReduced p] {t : W} {x : X}

theorem max_map (t : W) :
    (maximalIdeal (LocalRing (p t))).map (closedStalk p t) = maximalIdeal (LocalRing t) := by
  let h := specializes_refl (p t)
  have e := (point_max h).mpr rfl
  rw [← e]
  have rad : (extended p h).IsRadical := Flag.radical_map p t (vanishing h)
  refine le_antisymm ?_ ?_
  · change extended p h ≤ _
    rw [← (point_max (specializes_refl t)).mpr rfl]
    exact (over_le p h _).mpr h
  · change _ ≤ extended p h
    rw [← rad.radical,Ideal.radical_eq_sInf]
    apply le_sInf
    intro J hJ
    have := hJ.2
    obtain ⟨u,a,rfl⟩ := of_prime J
    have pu := (over_le p h a).mp hJ.1
    have eq := (Specializes.antisymm (a.map p.continuous) pu).eq
    exact ((point_max a).mpr (single_specialization p a eq)).ge

variable [AlgebraicGeometry.IsNoetherian W]

/-- 有限次数を仮定せず、被約閉包の逆像の成分サイクルの台を使う。 -/
def lifts (x : X) := (components (p ⁻¹' closure {x})).support

omit [GeometricallyReduced p] [IsLocallyNoetherian X] in
@[simp] theorem mem_lifts (s : W) : s ∈ lifts p x ↔ p s = x := by
  simp [lifts,components_at]

def term (t : W) (a : LocalRing t) (s : W) : ℤ :=
  if h : s ⤳ t then (colength h a).toNat else 0

theorem colength_sum (h : p t ⋖ x) (a : LocalRing (p t)) (u : IsUnit (germ h.1.le a)) :
    ((colength h.1.le a).toNat : ℤ) =
      ∑ s ∈ lifts p x, term t (closedStalk p t a) s := by
  let I := extended p h.1.le
  have ht : I ≠ ⊤ := by
    apply ne_top_of_le_ne_top (maximalIdeal.isMaximal (LocalRing t)).ne_top
    rw [← (point_max (specializes_refl t)).mpr rfl]
    exact (over_le p _ _).mpr h.1.le
  have rad : I.IsRadical := Flag.radical_map p t (vanishing h.1.le)
  have eq : colength h.1.le a = Order.coheight (I ⊔ Ideal.span {closedStalk p t a}) := by
    rw [colength,← Flag.coheight_flat (closedStalk p t) (Flat.stalkMap p t) (max_map p t),
      Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    rfl
  have away : ∀ P ∈ I.minimalPrimes, closedStalk p t a ∉ P := by
    intro P hp
    have := hp.isPrime
    obtain ⟨s,b,rfl⟩ := of_prime P
    have e := (component_iff p h.1.le b).mp hp
    change a ∉ Ideal.comap (closedStalk p t) (vanishing b)
    rw [closed_vanishing]
    subst x
    exact fun bad => bad u
  rw [eq,relative I ht rad (fun J hj le => alternatives p h J le) _ away
    (eq ▸ colength_finite h u)]
  symm
  rw [← Finset.sum_filter_of_ne (p:=fun s : W => s ⤳ t) (by
    intro s _ ne
    by_contra b
    exact ne (dif_neg b))]
  refine Finset.sum_bij (fun s hs => vanishing (Finset.mem_filter.mp hs).2) ?_ ?_ ?_ ?_
  · intro s hs
    rw [primes,Set.Finite.mem_toFinset]
    exact (component_iff p h.1.le _).mpr ((mem_lifts p _).mp (Finset.mem_filter.mp hs).1)
  · intro s hs v hv e
    exact unique_point _ _ e
  · intro J hJ
    rw [primes,Set.Finite.mem_toFinset] at hJ
    have := hJ.isPrime
    obtain ⟨s,b,rfl⟩ := of_prime J
    exact ⟨s,Finset.mem_filter.mpr ⟨(mem_lifts p _).mpr ((component_iff p _ _).mp hJ),b⟩,rfl⟩
  · intro s hs
    rw [term,dif_pos (Finset.mem_filter.mp hs).2]; rfl

#print axioms colength_sum
end H4.Etale
end
