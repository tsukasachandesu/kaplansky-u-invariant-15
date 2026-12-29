import H4EulerLocalWord

/-!
# 余次元と同数の方程式で切った正則閉部分スキーム

商の極大イデアルの生成元を持ち上げる。一つでも切断が一次で従属なら、
中山の補題により極大イデアルを埋込次元より少ない本数で生成できてしまう。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini IsLocalRing
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 160000
open LocalCut
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem equations {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (f : R →+* S) (hf : Function.Surjective f)
    (a : ι → R) (h : RingHom.ker f = Ideal.span (Set.range a))
    (hd : (maximalIdeal R).spanFinrank = (maximalIdeal S).spanFinrank + Fintype.card ι)
    (i : ι) (I : Ideal R) (hi : I ≤ Ideal.span (a '' {i}ᶜ)) : Parameter I (a i) := by
  obtain ⟨s,hs,hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal S)).exists_span_finset_card_eq_spanFinrank
  let t := s.image (Function.surjInv hf)
  have hmap : (Ideal.span (t : Set R)).map f = maximalIdeal S := by
    simpa [Ideal.map_span, t, Set.image_image, Function.surjInv_eq hf] using hspan
  let := hf.isLocalHom
  have hsup : Ideal.span (t : Set R) ⊔ RingHom.ker f = maximalIdeal R := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective f hf, hmap, maximalIdeal_comap]
  have hk : Ideal.span (Set.range a) ≤ maximalIdeal R := by
    rw [← h, ← hsup]
    exact le_sup_right
  refine ⟨hk (Ideal.subset_span (Set.mem_range_self i)),fun bad => ?_⟩
  let u := (Finset.univ.erase i).image a
  let v := t ∪ u
  have hu : (u : Set R) = a '' {i}ᶜ := by simp [u,Set.sdiff_eq]
  have hv : Ideal.span (v : Set R) = Ideal.span (t : Set R) ⊔ Ideal.span (a '' {i}ᶜ) := by
    rw [← hu, ← Ideal.span_union, Finset.coe_union]
  have ht : maximalIdeal R = Ideal.span (v : Set R) := by
    refine le_antisymm ?_ ?_
    · apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (maximalIdeal_le_jacobson ⊥)
      rw [Ideal.smul_eq_mul, ← sq, hv, sup_assoc]
      refine hsup.ge.trans (sup_le_sup_left ?_ _)
      rw [h, Ideal.span_le]
      rintro x ⟨j,rfl⟩
      by_cases eq : j = i
      · subst j
        exact (sup_le_sup_right hi (maximalIdeal R ^ 2)) bad
      · exact Ideal.mem_sup_left (Ideal.subset_span ⟨j,eq,rfl⟩)
    · rw [hv]
      exact sup_le (le_sup_left.trans hsup.le) (le_trans (Ideal.span_mono (Set.image_subset_range a _)) hk)
  have low : (maximalIdeal R).spanFinrank ≤ v.card := by
    rw [ht]
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) v.finite_toSet
  have high : v.card ≤ s.card + (Finset.univ.erase i).card :=
    (Finset.card_union_le t u).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have positive : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,hs] at high
  omega

#print axioms equations

omit [Fintype ι] in
theorem along_once {X : Scheme.{0}} (s : ι → Values X) (x : X)
    (a : ι → LocalRing x) (e : ∀ i, s i x = a i)
    (indep : ∀ (i : ι) (I : Ideal (LocalRing x)), I ≤ Ideal.span (a '' {i}ᶜ) → Parameter I (a i))
    {l : List ι} (hl : l.Nodup) {I : Ideal (LocalRing x)}
    (hi : ∀ i ∈ l, I ≤ Ideal.span (a '' {i}ᶜ)) : Along s x a (fun _ => 1) I l := by
  induction l generalizing I with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hl
    refine ⟨indep i I (hi i (.head _)),by rw [e,pow_one],ih hl ?_⟩
    intro j hj
    exact sup_le (hi j (.tail _ hj)) ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.subset_span ⟨i,fun h => hne ((show i = j from h).symm ▸ hj),rfl⟩))

#print axioms along_once

end H4.Stacks433.EulerGeometry.Spread
end
