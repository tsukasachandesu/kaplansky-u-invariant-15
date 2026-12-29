import H4BertiniSections

/-!
# 生成する切断族から H4 の Cut を構成する

滑らかな閉部分スキームの既約成分は開かつ閉であり、異なる成分は交わらない。
各成分の茎の核はその点で切断が生成するイデアルに等しい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
namespace H4.LM.Bertini
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}

theorem cut [CharZero k] {l : Line W.Y} (h : Generated l) : ∃ ds, Cut p W l ds := by
  classical
  have := source_noetherian p W
  have : CompactSpace W.Y := QuasiCompact.compactSpace_of_compactSpace (W.f ≫ p)
  obtain ⟨s,hs,hlocal⟩ := smooth_section (W.f ≫ p) h
  obtain ⟨D,hd,hz,he⟩ := divisor hlocal
  have := isNoetherian_of_locallyOfFiniteType D.subschemeι
  let F := irreducibleComponents D.subscheme
  let := (NoetherianSpace.finite_irreducibleComponents (α := ↥D.subscheme)).fintype
  choose f hf hk using fun c : F => IAS.one_piece D hd c.val c.property
  let g (c : F) := (f c).c
  let cs := Finset.univ.toList.map g
  refine ⟨cs.map (fun c => ⟨c.D,Line.pull c.i⟩),s,cs,hs,?_,?_,?_,?_,rfl⟩
  · by_contra hn
    apply effectiveCartierNoComponent _ _ hd.1 Set.univ
      (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
    intro z _
    exact (genericPoint_specializes z).mem_closed D.support.isClosed ((hz _).mpr hn)
  · apply List.pairwise_map.mpr
    refine (Finset.nodup_toList _).pairwise_of_forall_ne ?_
    intro a _ b _ hab
    change Disjoint (Set.range (f a).c.i) (Set.range (f b).c.i)
    rw [hf,hf,Set.disjoint_left]
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
    obtain rfl := D.subschemeι.isEmbedding.injective eq
    have hcl (c : F) := isClopen_irreducibleComponent_of_smooth _ hd.2 c.property
    exact hab (Subtype.ext (Set.Subset.antisymm
      (a.property.1.2.isPreconnected.subset_isClopen (hcl b) ⟨_,hy,hz⟩)
      (b.property.1.2.isPreconnected.subset_isClopen (hcl a) ⟨_,hz,hy⟩)))
  · intro z
    rw [← hz]
    change z ∈ (D.support : Set W.Y) ↔ _
    rw [← D.range_subschemeι]
    constructor
    · rintro ⟨y,rfl⟩
      let a : F := ⟨irreducibleComponent y,irreducibleComponent_mem_irreducibleComponents y⟩
      refine ⟨g a,List.mem_map.mpr ⟨a,by simp,rfl⟩,?_⟩
      change D.subschemeι y ∈ Set.range (f a).c.i
      rw [hf]
      exact ⟨y,mem_irreducibleComponent,rfl⟩
    · rintro ⟨c,hc,hm⟩
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
      change z ∈ Set.range (f a).c.i at hm
      rw [hf] at hm
      exact Set.image_subset_range _ _ hm
  · intro c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    exact fun x => (hk a x).trans (he _)

#print axioms cut
end H4.LM.Bertini
end
