import H4Eq8DiagonalChart
import H4Eq8Power

/-! # Weighted equations generating the actual ideal on every affine test scheme -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open H4.LM H4.LM.Segre H4.LM.ProjectiveBaseChange H4.LM.ProjectiveIdeal
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X T : Scheme.{0}} {m : ℕ} {i : Fin (m+1)}
    {u : k} {w : Fin (m+1) → ℤ} {q : X ⟶ Spec (.of k)} {σ : X ⟶ X}
    {v : X ⟶ projectiveSpace k m}

theorem read_dehom (a : T ⟶ Spec (.of (RingAt k i))) (r : T ⟶ Spec (.of k))
    (hr : a ≫ₘ chart k i ≫ₘ projectiveMap k m = r) (p : Poly k m) :
    read a (dehom k i p) = MvPolynomial.eval₂ (read r) (coord a) p := by
  have e : (read a).comp (algebraMapAway k m (MvPolynomial.X i)) = read r := by
    rw [← hr, chart_base]
    exact RingHom.ext fun c => (read_spec a _ c).symm
  rw [dehom, dehomogenize, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, e]
  rfl

theorem Acts.iterate (h : Acts u w q σ v) (hs : σ ≫ₘ q = q)
    (f : T ⟶ X) (a : T ⟶ Spec (.of (RingAt k i))) (e : f ≫ₘ v = a ≫ₘ chart k i) (n : ℕ) :
    ∃ b : T ⟶ Spec (.of (RingAt k i)), (f ≫ₘ homIter σ n) ≫ₘ v = b ≫ₘ chart k i ∧
      ∀ l, coord b l = read (f ≫ₘ q) ((u ^ (w l - w i)) ^ n) * coord a l := by
  induction n generalizing f a with
  | zero => exact ⟨a, by rw [homIter, Category.comp_id, e], fun l => by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,hc⟩ := ih (f ≫ₘ σ) (shifted u w (f ≫ₘ q) a) (by rw [Category.assoc]; exact h f a e)
    refine ⟨b, by rw [homIter, ← Category.assoc, hb], fun l => ?_⟩
    rw [hc, Category.assoc, hs, shifted_coord, pow_succ, map_mul, mul_assoc]

theorem stable_comap (I : X.IdealSheafData) (hI : I.comap σ = I) (n : ℕ) :
    I.comap (homIter σ n) = I := by
  induction n with
  | zero => exact I.comap_id
  | succ n ih => rw [homIter, Scheme.IdealSheafData.comap_comp, ih, hI]

/-- Both gradings, together with the equation-generation proof for this particular
immersion. There is no radical or reduction operation on the invariant ideal. -/
theorem eigen_system (hu : u ≠ 0) (inj : Function.Injective fun a : ℤ => u ^ a)
    (hs : σ ≫ₘ q = q) [IsImmersion v] (hv : v ≫ₘ projectiveMap k m = q)
    (h : Acts u w q σ v) (I : X.IdealSheafData) (hI : I.comap σ = I) :
    ∃ (E : Equations q I) (b : Fin (E.m+1) → ℤ) (c : Fin (E.n+1) → ℤ),
      Acts u b q σ E.j ∧ ∀ l, (E.p l).IsWeightedHomogeneous b (c l) := by
  classical
  have := properProjectiveMap k m
  have := Hironaka.isNoetherian_of_locallyOfFiniteType (projectiveMap k m)
  obtain ⟨J, hJ⟩ := extend_ideal v I
  obtain ⟨n,d,p,hp,gen⟩ := generators J
  have old {S : Scheme.{0}} [IsAffine S] (f : S ⟶ X) {j : Fin (m+1)}
      (a : S ⟶ Spec (.of (RingAt k j))) (e : f ≫ₘ v = a ≫ₘ chart k j) :
      globalIdeal (I.comap f) = Ideal.span (Set.range fun l => read a (dehom k j (p l))) := by
    rw [← hJ, ← Scheme.IdealSheafData.comap_comp, e, ← atChart_map, gen, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨s,h0,g,hd,hw,generate⟩ := Diagonal.equations p
    (fun l => (MvPolynomial.mem_homogeneousSubmodule _ _).mp (hp l)) w hu inj
  let A := Fin (n+1) × ↥s
  have : Nonempty A := ⟨0,⟨0,h0⟩⟩
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := A)).ne'
  let b : Fin (N+1) ≃ A := (Fintype.equivFinOfCardEq hN).symm
  refine ⟨⟨m,N,d,v,hv,g ∘ b, fun l => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hd (b l)),?_⟩,
    w,fun l => (b l).2.val,h,fun l => hw (b l)⟩
  intro S _ f i a ha
  let r := f ≫ₘ q
  let := (read r).toAlgebra
  have ar : a ≫ₘ chart k i ≫ₘ projectiveMap k m = r := by
    rw [← Category.assoc, ← ha, Category.assoc, hv]
  have H := generate Γ(S,⊤) (coord a) (w i) (globalIdeal (I.comap f))
  have gen' : Ideal.span (Set.range fun t => MvPolynomial.eval₂ (read r) (coord a) (g t)) =
      globalIdeal (I.comap f) := by
    apply H
    intro l
    obtain ⟨a',e',hc⟩ := h.iterate hs f a ha l
    have ar' : a' ≫ₘ chart k i ≫ₘ projectiveMap k m = r := by
      rw [← Category.assoc, ← e', Category.assoc, hv, Category.assoc, homIter_over q hs]
    have E := old _ _ e'
    rw [Scheme.IdealSheafData.comap_comp, stable_comap I hI] at E
    rw [E]
    congr 2
    funext t
    rw [read_dehom a' r ar']
    exact congrArg (fun z => MvPolynomial.eval₂ (read r) z (p t)) (funext fun l => (hc l).symm)
  rw [← gen']
  congr 1
  simp_rw [Function.comp_apply, read_dehom a r ar]
  exact (b.surjective.range_comp (fun t => MvPolynomial.eval₂ (read r) (coord a) (g t))).symm

#print axioms read_dehom
#print axioms Acts.iterate
#print axioms stable_comap
#print axioms eigen_system
end H4.LM.Corrected.Pencil.Diagonal
end
