import H4ProjectiveIdeal
import Desingularization.HironakaResolution.Schemes.SchemeMorphismProperties
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import ResolutionCharZero.Blowup.NoetherianBlowup

/-!
# 準射影スキームのイデアルを定める式とブローアップの局所座標
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup
namespace H4.LM.ProjectiveIdeal
open Segre ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X T S : Scheme.{0}} {I : X.IdealSheafData}

theorem extend_ideal {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z]
    (j : X ⟶ Z) [IsImmersion j] (I : X.IdealSheafData) :
    ∃ J : Z.IdealSheafData, J.comap j = I := by
  obtain ⟨W, i, u, hi, hu, he⟩ := (IsImmersion.isImmersion_iff_exists (f := j)).mp inferInstance
  have : TopologicalSpace.NoetherianSpace W := u.isOpenEmbedding.isInducing.noetherianSpace
  refine ⟨((I.map i).subschemeι ≫ u).ker, ?_⟩
  rw [← he, Scheme.IdealSheafData.comap_comp,
    comap_ker_comp_of_isOpenImmersion, Scheme.IdealSheafData.ker_subschemeι,
    comap_map_of_isClosedImmersion]

structure Equations (q : X ⟶ Spec (.of k)) (I : X.IdealSheafData) where
  m : ℕ
  n : ℕ
  d : ℕ
  j : X ⟶ projectiveSpaceOfDim k m
  overBase : j ≫ projectiveMap k m = q
  p : Fin (n+1) → Poly k m
  homogeneous : ∀ l, p l ∈ totalDegreeGrading k m d
  generate : ∀ {S : Scheme.{0}} [IsAffine S] (f : S ⟶ X) {i : Fin (m+1)}
    (a : S ⟶ Spec (.of (RingAt k i))), f ≫ j = a ≫ chart k i →
    globalIdeal (I.comap f) = Ideal.span (Set.range (fun l => read a (dehom k i (p l))))

variable {q : X ⟶ Spec (.of k)}

theorem equations (hq : QuasiProjective q) (I : X.IdealSheafData) :
    Nonempty (Equations q I) := by
  obtain ⟨m, j, hj, he⟩ := hq
  have := properProjectiveMap k m
  have := Hironaka.isNoetherian_of_locallyOfFiniteType (projectiveMap k m)
  obtain ⟨J, rfl⟩ := extend_ideal j I
  obtain ⟨n,d,p,hp,hs⟩ := generators J
  refine ⟨⟨m,n,d,j,he,p,hp,?_⟩⟩
  intro S _ f i a ha
  rw [← Scheme.IdealSheafData.comap_comp, ha, ← atChart_map, hs, Ideal.map_span,
    ← Set.range_comp]
  rfl

/-- Cartier イデアルを生成する任意の元は非零因子。 -/
theorem regular [IsAffine X] (hI : IsLocallyGeneratedByNonZeroDivisor I) (r : Γ(X,⊤))
    (h : globalIdeal I = Ideal.span {r}) : r ∈ nonZeroDivisors Γ(X,⊤) := by
  have hc (s : Γ(X,⊤)) (hs : r * s = 0) : s = 0 := by
    refine X.IsSheaf.section_ext fun x _ => ?_
    obtain ⟨U, u, hx, hu, he⟩ := hI x
    let t := X.presheaf.map (homOfLE (le_top (a := U.1))).op
    refine ⟨U.1, le_top, hx, ?_⟩
    have e : Ideal.span {t r} = Ideal.span {u} := by
      have hm := I.map_ideal (U := U) (V := ⟨⊤, isAffineOpen_top X⟩) (le_top (a := U.1))
      unfold globalIdeal at h
      rw [h, Ideal.map_span, Set.image_singleton, he] at hm
      exact hm
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
      (show u ∈ Ideal.span {t r} by rw [e]; exact Ideal.subset_span (Set.mem_singleton _))
    change t.hom s = t.hom 0
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff.mp hu).1
    rw [show u = t.hom r * a from ha, mul_assoc, mul_comm a, ← mul_assoc, ← map_mul, hs,
      map_zero, zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨hc, fun s hs => hc s ((mul_comm _ _).trans hs)⟩

namespace Equations
variable (E : Equations q I) {i j : Fin (E.m+1)}

def val (a : S ⟶ Spec (.of (RingAt k i))) (l : Fin (E.n+1)) := Segre.read a (dehom k i (E.p l))

theorem val_comp (g : T ⟶ S) (a : S ⟶ Spec (.of (RingAt k i))) (l : Fin (E.n+1)) :
    E.val (g ≫ a) l = g.appTop (E.val a l) := read_comp _ _ _

theorem scale (a : S ⟶ Spec (.of (RingAt k i))) (b : S ⟶ Spec (.of (RingAt k j)))
    (w : a ≫ chart k i = b ≫ chart k j) (l : Fin (E.n+1)) :
    E.val a l = coord a j ^ E.d * E.val b l := eval_transition a b w (E.homogeneous l)

theorem pivot [IsAffine S] (f : S ⟶ X) (a : S ⟶ Spec (.of (RingAt k i)))
    (ha : f ≫ E.j = a ≫ chart k i) {l : Fin (E.n+1)}
    (b : S ⟶ Spec (.of (RingAt k l))) (hb : ∀ r, E.val a r = E.val a l * coord b r) :
    globalIdeal (I.comap f) = Ideal.span {E.val a l} := by
  rw [E.generate f a ha]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨_, hb r⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨l, rfl⟩))

end Equations
end H4.LM.ProjectiveIdeal
end
