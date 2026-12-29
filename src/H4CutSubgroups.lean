import H4DivisorGeneration

/-! The full homogeneous Chow subgroups, with integral or reduced coefficients. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart H4.Generic.Cycles H4.Generic.Cycles.Product
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem Spans.degree_eq {Y : Scheme.{0}} {k : ℕ} {u : Y} (h : Spans k u)
    (hu : Order.coheight u = k) (m : ℤ) :
    degree Y m k = AddSubgroup.zmultiples (prime m u) := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    apply Low.of_primes
    intro t ht
    obtain ⟨n,hn⟩ := h t (hz t ht)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n,?_⟩
    change n • reduce m (prime 0 u) = reduce m (prime 0 t)
    rw [hn,map_zsmul]
  · apply AddSubgroup.zmultiples_le.mpr
    exact ⟨_,Low.single_hom hu,rfl⟩

theorem spans_iff_degree_eq {Y : Scheme.{0}} {k : ℕ} {u : Y}
    (hu : Order.coheight u = k) :
    Spans k u ↔ degree Y 0 k = AddSubgroup.zmultiples (prime 0 u) := by
  refine ⟨fun h => h.degree_eq hu 0,?_⟩
  intro h t ht
  have hmem : prime 0 t ∈ degree Y 0 k := ⟨_,Low.single_hom ht,rfl⟩
  rw [h,AddSubgroup.mem_zmultiples_iff] at hmem
  obtain ⟨n,hn⟩ := hmem
  exact ⟨n,hn.symm⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] {n : ℕ}
  (a : Fin (n+5) → F) (g : Spec (.of E) ⟶ Spec (.of F)) (ha : ∀ i, a i ≠ 0)

theorem chow_one (m : ℤ) :
    degree (pullback g (projectBase a)) m 1 = AddSubgroup.zmultiples (prime m (hyperplane a g ha)) :=
  (spans_one a g ha).degree_eq (by simpa using hyperplane_codim a ha g) m

#print axioms chow_one
#print axioms spans_iff_degree_eq
end Kap15.H4Coordinates.Cuts
end
