import H4SeedMinor

/-!
# 普遍部分束の基底変換

P 上の一つの階数 6 の束を入力にし、各段のベクトルの選択空間を作る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {P X Z : Scheme.{0}} {p : P ⟶ Spec (.of K₀)} {D : Planes p}
  {s : Stage X P} {i : I}

structure Taut (D : Planes p) where
  E : Scheme.{0}
  q : E ⟶ P
  [flat : Flat q]
  [fp : LocallyOfFinitePresentation q]
  [aff : IsAffineHom q]
  rank : Rank q 6
  v : I → Γ(E, ⊤)
  sub : ∀ {Z : Scheme.{0}} (u : Z ⟶ P),
    ∃ N : Submodule Γ(Z, ⊤) (I → Γ(Z, ⊤)), ∀ w, D.contains u w ↔ w ∈ N
  mem : ∀ {Z : Scheme.{0}} (a : Z ⟶ E), D.contains (a ≫ q) (a.appTop.hom ∘ v)
  vector : ∀ {Z : Scheme.{0}} (u : Z ⟶ P) (w : I → Γ(Z, ⊤)), D.contains u w →
    ∃! a : Z ⟶ E, (a ≫ q) = u ∧ a.appTop.hom ∘ v = w

attribute [instance] Taut.flat Taut.fp Taut.aff

namespace Taut
variable (t : Taut D)
include t

theorem rank_pull (s : Stage X P) (hi : i.val < 6) :
    Rank (pullback.fst s.π t.q) (i.val + codim i) := by
  rw [codim,if_pos hi,Nat.add_sub_of_le hi.le]
  intro K _ a
  obtain ⟨e⟩ := t.rank K (a ≫ s.π)
  exact ⟨pullbackRightPullbackFstIso s.π t.q a ≪≫ e⟩

theorem early (h : Good D s i.val) (hi : i.val < 6) :
    Nonempty (VectorSpaceStep D s i (pullback.fst s.π t.q)) := by
  let a := pullback.fst s.π t.q
  let b := pullback.snd s.π t.q
  have e : (a ≫ s.π) = (b ≫ t.q) := pullback.condition
  have ev {Z : Scheme.{0}} (f : Z ⟶ pullback s.π t.q) :
      (f ≫ b).appTop.hom ∘ t.v = f.appTop.hom ∘ b.appTop.hom ∘ t.v := by
    rw [Scheme.Hom.comp_appTop]; rfl
  refine tautological h hi a (b.appTop.hom ∘ t.v) ?_ t.sub ?_
  · intro Z f
    rw [Category.assoc,e,← Category.assoc,← ev]
    exact t.mem _
  · intro Z f w hw
    obtain ⟨g,⟨hg,he⟩,un⟩ := t.vector _ _ hw
    refine ⟨pullback.lift f g hg.symm,⟨pullback.lift_fst _ _ _,?_⟩,?_⟩
    · rw [← ev,show (pullback.lift f g hg.symm ≫ b) = g from pullback.lift_snd ..,he]
    · rintro k ⟨hk,hv⟩
      apply pullback.hom_ext
      · exact hk.trans (pullback.lift_fst ..).symm
      · refine (un (k ≫ b) ⟨?_,(ev k).trans hv⟩).trans (pullback.lift_snd ..).symm
        rw [Category.assoc,← e,← Category.assoc,hk]

/-- 各段の階数、平坦性、ベクトルの表現、閉埋め込みをまとめる。 -/
theorem ambient (h : Good D s i.val) :
    ∃ (E : Scheme.{0}) (q : E ⟶ X), Flat q ∧ LocallyOfFinitePresentation q ∧
      IsAffineHom q ∧ Rank q (i.val + codim i) ∧ Nonempty (VectorSpaceStep D s i q) := by
  by_cases hi : i.val < 6
  · exact ⟨_,pullback.fst s.π t.q,inferInstance,inferInstance,
      MorphismProperty.pullback_fst _ _ t.aff,t.rank_pull s hi,t.early h hi⟩
  · exact ⟨_,𝔸(I; X) ↘ X,flat_free I (s.π ≫ p),inferInstance,inferInstance,
      VectorSpaceStep.large_rank i (le_of_not_gt hi) X,⟨completion h (le_of_not_gt hi)⟩⟩

#print axioms ambient
end Taut
end H4.Generic.Cycles.Diagonal
end
