import H4SeedTaut
import H4SeedFiber
import H4SeedInverse

/-!
# 普遍部分束から十五段の基底選択を構成する

幾何から必要な Chow の公式は、零切断による戻しと、商束の最高 Chern
作用素の計算である。引き戻しは各素サイクルのファイバーの一般点で指定する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.LM H4.LM.Corrected Product Low
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P X E : Scheme.{0}} {p : P ⟶ Spec (.of K₀)}
    {D : Planes p} {U Q : Op P} {i : I} {s : Stage X P} {ρ : CH P 0 →+ CH X 0}

/-- 作用素に要求するのは、指定された正次数での斉次性と部分束の押し出しの公式。
    作用素が生成するという仮定や、基底空間の Chow 群に関する仮定はない。 -/
structure Laws (D : Planes p) (U Q : Op P) : Prop where
  zero : ∀ {X E : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian E] (q : E ⟶ X) [Flat q] [LocallyOfFinitePresentation q]
    [IsAffineHom q] {n : ℕ} (h : Rank q n) (σ : X ⟶ E), (σ ≫ q) = 𝟙 X →
    ∃ back : CH E 0 →+ CH X 0, ∀ x, back (h.pull (prime 0 x)) = prime 0 x
  graded : ∀ i n v, v ∈ degree P 0 n → action U Q i v ∈ degree P 0 (n + codim i)
  euler : ∀ {X E : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian E] {i : I} [AlgebraicGeometry.IsNoetherian (Small i X)]
    {s : Stage X P} [Flat s.π] [LocallyOfFiniteType s.π] {ρ : CH P 0 →+ CH X 0},
    Good D s i.val → Pulls s.π ρ → ∀ {q : E ⟶ X} [Flat q] [LocallyOfFinitePresentation q]
      [IsAffineHom q] (he : Rank q (i.val + codim i)) (r : VectorSpaceStep D s i q),
    letI := flat_free (Fin i.val) (s.π ≫ p)
    ∀ z : P, closedPush r.b 0 ((VectorSpaceStep.small_rank i X).pull (ρ (prime 0 z))) =
      he.pull (ρ (action U Q i (prime 0 z)))

variable (t : Taut D) (l : Laws D U Q) [IsIntegral P] [LocallyOfFiniteType p] [QuasiCompact p]

include t l in
/-- 同じ部分束の引き戻しに沿って一列ずつ追加する。 -/
theorem assemble (n : ℕ) (hn : n ≤ 15) :
    ∃ (X : Scheme.{0}) (s : Stage X P) (ρ : CH P 0 →+ CH X 0),
      IsIntegral X ∧ AlgebraicGeometry.IsNoetherian X ∧ Flat s.π ∧ LocallyOfFiniteType s.π ∧
      Chain D U Q n s ρ ∧ Pulls s.π ρ := by
  induction n with
  | zero =>
    have := noeth p
    have : AlgebraicGeometry.IsNoetherian (Free P) := noeth (𝔸(Index; P) ↘ P)
    have := flat_free Index p
    let h := free_rank Index P
    obtain ⟨b,hb⟩ := l.zero _ h (AffineSpace.homOfVector (𝟙 P) 0)
      (AffineSpace.homOfVector_over _ _)
    let base := affinePull (𝔸(Index; P) ↘ P) h.affine
      (graded_of_finiteType ((𝔸(Index; P) ↘ P) ≫ p)) (h.injective b hb)
    exact ⟨_,start P,base.hom,inferInstance,inferInstance,flat_free Index p,
      inferInstanceAs (LocallyOfFiniteType (𝔸(Index; P) ↘ P)),
      .start base (start_good D),pulls_rank h⟩
  | succ n ih =>
    let j : I := ⟨n,hn⟩
    obtain ⟨X,s,ρ,hx,nx,fs,ts,a,pr⟩ := ih (by omega)
    have good : Good D s j.val := a.geometry.1
    obtain ⟨E,q,fq,tq,aq,he,⟨r⟩⟩ := t.ambient good
    have := noeth q
    have : AlgebraicGeometry.IsNoetherian (Small j X) := noeth (𝔸(Fin j.val; X) ↘ X)
    have := he.integral
    have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
    let x := s.π ≫ p
    let σ := AffineSpace.homOfVector (𝟙 X) (0 : Fin j.val → Γ(X, ⊤)) ≫ r.b
    have eq : (σ ≫ q) = 𝟙 X := by
      unfold σ
      rw [Category.assoc,r.project,AffineSpace.homOfVector_over]
    obtain ⟨back,hb⟩ := l.zero q he σ eq
    have := flat_free (Fin j.val) x
    have cover (y : E) (hy : y ∉ Set.range r.complement.ι) : y ∈ Set.range r.b := by
      rw [Scheme.Opens.range_ι] at hy
      exact not_not.mp hy
    let cut : Cut ρ r.complement (codim j) (action U Q j) :=
      bundleCut x he (VectorSpaceStep.small_rank j X) r.b r.complement.ι cover
        back hb (l.graded j) (l.euler good pr he r)
    obtain ⟨y,-⟩ := in_open r x he (genericPoint X)
    have : Nonempty r.complement.toScheme := ⟨y⟩
    refine ⟨_,r.selection.next,cut.next,isIntegral_of_isOpenImmersion r.complement.ι,
      noeth r.complement.ι,?_,?_,.step j a cut r.selection,pulls_next r x he pr⟩
    · change Flat ((r.complement.ι ≫ q) ≫ s.π)
      infer_instance
    · change LocallyOfFiniteType ((r.complement.ι ≫ q) ≫ s.π)
      infer_instance

/-- 商束の作用素は部分束の全 Chern 作用素の逆級数から作る。 -/
theorem generated_by_quotient (t : Taut D) (l : Laws D (rankSix U) (quotientChern U))
    (d : ℕ) : degree P 0 d ≤ words (quotientChern U) d := by
  obtain ⟨X,s,ρ,-,-,-,-,a,-⟩ := assemble t l 15 le_rfl
  exact a.quotient_generation d

theorem quotient_degrees (t : Taut D) (l : Laws D (rankSix U) (quotientChern U)) :
    chow P 2 ≤ (words (quotientChern U) 2).map (reduce 8) ∧
    chow P 5 ≤ (words (quotientChern U) 5).map (reduce 8) ∧
    chow P 8 ≤ (words (quotientChern U) 8).map (reduce 8) := by
  obtain ⟨X,s,ρ,-,-,-,-,a,-⟩ := assemble t l 15 le_rfl
  exact a.initial_degrees a.quotient_whitney

#print axioms quotient_degrees
#print axioms assemble
#print axioms generated_by_quotient
end H4.Generic.Cycles.Diagonal
end
