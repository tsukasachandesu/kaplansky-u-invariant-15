import H4ProjectiveBaseChange
import H4GraphClosure

/-!
# 一般ファイバー上の射影的生成元のグラフを閉じる

射影空間の固有性は IAS 版 ProjectiveModels/ProjIsProper.lean を移植した。
H4 の Source.projective で与えられる閉埋め込みを基礎体上へ延長する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM
open ProjectiveBaseChange

variable {k K : Type} [Field k] [Field K] {P V : Scheme.{0}}

attribute [local instance] MvPolynomial.gradedAlgebra

theorem properProjectiveMap (k : Type) [Field k] (n : ℕ) : IsProper (projectiveMap k n) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  have : IsScalarTower k (𝒜 0) (MvPolynomial (Fin (n+1)) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := ↥(𝒜 0))
      (A := MvPolynomial (Fin (n + 1)) k) fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (n+1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have h : Function.Surjective (algebraMap k (𝒜 0)) := by
    rintro ⟨f, hf⟩
    have h0 : f.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hf
    exact ⟨f.coeff 0, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0).symm⟩
  let g : Spec (.of (𝒜 0)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))
  have : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ h
  have : IsProper (Proj.toSpecZero 𝒜 ≫ g) := inferInstance
  exact this

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveSquare (b : Spec (.of K) ⟶ Spec (.of k)) (n : ℕ) :
    ∃ m : projectiveSpace K n ⟶ projectiveSpace k n,
      IsPullback m (projectiveMap K n) (projectiveMap k n) b := by
  let φ := Spec.preimage b
  refine ⟨projectiveSpaceBaseChangeMap φ.hom n, ?_⟩
  have h := isPullback_projectiveSpaceOfDim φ.hom n
  have he : Spec.map (CommRingCat.ofHom φ.hom) = b := Spec.map_preimage _
  rw [he] at h
  exact h

/-- 準射影的な空間上の相対射影空間への局所閉埋め込みが必要な箇所。
この条件はグラフの存在や一般ファイバーの同定には使わない。 -/
def ProjectiveAmbient (p : P ⟶ Spec (.of k)) : Prop :=
  ∀ n, QuasiProjective (pullback.fst p (projectiveMap k n) ≫ p)

set_option backward.isDefEq.respectTransparency false in
/-- 一般ファイバーの Source を、整で P 上固有な閉包まで延長する。
最後の含意は、周囲の空間の準射影性を閉包に制限するもの。 -/
theorem spreadSource (p : P ⟶ Spec (.of k)) (q : V ⟶ Spec (.of K))
    (j : V ⟶ P) [Flat j] [IsPreimmersion j] (b : Spec (.of K) ⟶ Spec (.of k))
    (w : q ≫ b = j ≫ p) (a : Source q) :
    ∃ (T : Scheme.{0}) (r : T ⟶ P) (u : a.Y ⟶ T),
      IsIntegral T ∧ IsProper r ∧ IsPullback u a.f r j ∧
      (ProjectiveAmbient p → QuasiProjective (r ≫ p)) := by
  obtain ⟨n, i, hi, hia⟩ := a.projective
  obtain ⟨m, hm⟩ := projectiveSquare b n
  have outer := (IsPullback.of_hasPullback q (projectiveMap K n)).flip.paste_horiz hm
  rw [w] at outer
  obtain ⟨l, square⟩ : ∃ l, IsPullback l (pullback.fst q (projectiveMap K n))
      (pullback.fst p (projectiveMap k n)) j :=
    ⟨_, outer.of_right' (IsPullback.of_hasPullback p (projectiveMap k n)).flip⟩
  have : Flat l := by rw [← square.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion l := by rw [← square.isoPullback_hom_fst]; infer_instance
  obtain ⟨T, t, u, hT, ht, hu⟩ := Generic.spreadClosed l i
  have := properProjectiveMap k n
  have hp := hu.paste_vert square
  rw [hia] at hp
  refine ⟨T, t ≫ pullback.fst p (projectiveMap k n), u, hT, inferInstance, hp, ?_⟩
  intro ambient
  obtain ⟨d, e, he, heq⟩ := ambient n
  exact ⟨d, t ≫ e, inferInstance, by rw [Category.assoc, heq, Category.assoc]⟩

#print axioms spreadSource
end H4.LM
end
