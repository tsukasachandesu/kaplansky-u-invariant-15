import H4TowerGenerate

/-! # 最後の関係加群の特殊化は自由

各次数の独立な生成元を低い次数から加える。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}

variable (h : Ready w N)


theorem reaches_mono {M L : Submodule (R q) (I → R q)} (le : M ≤ L)
    (hr : Reaches w N M n) : Reaches w N L n := fun x hx => le (hr x hx)

variable [Fintype I] [Infinite K]
include h

theorem Ready.blocks (split : Splits q) (r : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (g : J → I → R q),
      LinearIndependent (R q) g ∧ (∀ l, g l ∈ N.map (atOne q I)) ∧
      (∀ l j, (r:ℤ) ≤ w j + 1 → g l j = 0) ∧
      (∀ k : ℤ, k < r → Reaches w N (Submodule.span (R q) (Set.range g)) k) := by
  classical
  induction r with
  | zero =>
    refine ⟨Empty,inferInstance,fun j => j.elim,linearIndependent_empty_type,fun l => l.elim,
      fun l => l.elim,?_⟩
    intro k hk x hx
    rw [hx.2.neg_degree (by simpa using hk),map_zero]
    exact Submodule.zero_mem _
  | succ r ih =>
    obtain ⟨L,inst,g,li,mem,low,reach⟩ := ih
    obtain ⟨U,st,ind,full⟩ := split I w N h r
    have : Module.Free K U := Module.Free.of_divisionRing K U
    let b := Module.finBasis K U
    let G := Sum.elim g (atoms b)
    let M := Submodule.span (R q) (Set.range G)
    have le : Submodule.span (R q) (Set.range g) ≤ M :=
      Submodule.span_mono (by rintro _ ⟨l,rfl⟩; exact ⟨.inl l,rfl⟩)
    have base : ∀ j, atoms b j ∈ M :=
      fun j => Submodule.subset_span ⟨.inr j,rfl⟩
    refine ⟨_,inferInstance,G,h.extend_independent st ind b li (fun l j e => low l j e.le),
      ?_,?_,?_⟩
    · rintro (l|j)
      · exact mem l
      · exact Submodule.mem_map.mpr ⟨_,(rep_mem (b j).val).1,rfl⟩
    · rintro (l|i) j hj
      · exact low l j (by omega)
      · change specialize q (rep (b i).val j) = 0
        rw [term_below h.minimal (rep_mem _).1 (rep_mem _).2 j (by omega),map_zero]
    · intro k hk
      by_cases e : k = r
      · subst k
        exact h.reach_all (reaches_mono le (reach _ (by omega))) b base st full
      exact reaches_mono le (reach k (by omega))

theorem Ready.free_image (split : Splits q) :
    ∃ (J : Type) (_ : Fintype J) (g : J → I → R q),
      LinearIndependent (R q) g ∧ Submodule.span (R q) (Set.range g) = N.map (atOne q I) := by
  obtain ⟨L,inst,u,f,hf,eq,_,_⟩ := presentation h.quad h.graded
  obtain ⟨J,instJ,g,li,mem,_,reach⟩ := h.blocks split (Finset.univ.sup u + 1)
  refine ⟨J,instJ,g,li,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact mem j
  have hr : (matrix f).range = N := eq
  rw [←hr,image_matrix,affineMatrix,Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  have hl : u l ≤ Finset.univ.sup u := Finset.le_sup (f:=u) (Finset.mem_univ l)
  have inc : f l ∈ N := by
    rw [←eq,Fintype.range_linearCombination]
    exact Submodule.subset_span ⟨_,rfl⟩
  exact reach (u l) (by omega) (f l) ⟨inc,hf l⟩

#print axioms Ready.blocks
#print axioms Ready.free_image
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
