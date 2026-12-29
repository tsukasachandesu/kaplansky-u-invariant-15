import CutAlgebra

/-!
# Cutting the parameter space by a general linear equation

A degree-two bound on growth lets us remove a parameter from any
generating linear system of dimension at least four.
-/

namespace Kap15.Hilbert
open Module Submodule Filter Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L R : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup R] [Module F R]
  [FiniteDimensional F R] {V W J : Submodule F L}

namespace Cut

theorem descent (hw : W.FG) (h : ∃ N : ℕ, V^(N+1) = W * V^N) (hwv : W ≤ V) (hj : J ≤ V)
    (hpow : ∀ x ∈ W, ∃ n : ℕ, x^(n+1) ∈ V^n * J) :
    ∃ N : ℕ, V^(N+1) = J * V^N := by
  obtain ⟨s,hs⟩ := hw
  have hs' : (s : Set L) ⊆ W := by rw [←hs]; exact subset_span
  obtain ⟨m,hm⟩ := Curve.cover_generators (V := V) (J := J)
    (s := s) (fun _ he => hwv (hs' he)) (fun x he => hpow x (hs' he))
  rw [hs] at hm
  obtain ⟨n,hn⟩ := h
  have he (i : ℕ) : V^(n+i) = W^i * V^n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [←Nat.add_assoc,Nat.add_right_comm,_root_.pow_add V (n+1),hn,pow_succ' W,mul_assoc,
        mul_assoc,←_root_.pow_add,ih]
  refine ⟨n+m,le_antisymm ?_ ?_⟩
  · rw [Nat.add_assoc,he,Nat.add_comm n m,_root_.pow_add V m n,←mul_assoc,mul_comm J]
    exact mul_le_mul' hm le_rfl
  · rw [pow_succ']
    exact mul_le_mul' hj le_rfl

theorem relation_cut (g : R →ₗ[F] L) (h : ∃ N : ℕ, V^(N+1) = g.range * V^N)
    (hgV : g.range ≤ V) (ℓ : R →ₗ[F] F) (u : Fin 4 → R)
    {k : ℕ} {p : Box k → F}
    (he : ∑ i, p i • term (g ∘ u) i = 0)
    (hn : (∑ i, p i * term (ℓ ∘ u) i) ≠ 0) :
    ∃ N : ℕ, V^(N+1) = (g.comp ℓ.ker.subtype).range * V^N := by
  let J := (g.comp ℓ.ker.subtype).range
  have hj : J ≤ V := by rintro _ ⟨v,rfl⟩;exact hgV ⟨v,rfl⟩
  apply descent _ h hgV hj
  · rintro _ ⟨r,rfl⟩
    have hr : g r ∈ V := hgV ⟨r,rfl⟩
    refine ⟨order k,power_mem (b := ℓ r) ?_ hr he hn⟩
    intro i
    refine ⟨by rw [pow_one];exact hgV ⟨u i,rfl⟩,?_⟩
    simp only [pow_one,Function.comp_apply]
    apply mul_mem_mul hr
    have hm : ℓ r • u i - ℓ (u i) • r ∈ ℓ.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    refine ⟨⟨_,hm⟩,?_⟩
    change g (ℓ r • u i - ℓ (u i) • r) = _
    rw [map_sub,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]
  · rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _

theorem four (hR : 4 ≤ finrank F R) (B : R →ₗ[F] R →ₗ[F] F)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ u : Fin 4 → R, ∃ f : R →ₗ[F] (Fin 4 → F),
      Function.Surjective f ∧ ∀ v, f v = B v ∘ u := by
  let e := Module.finBasis F R
  let j := Fin.castLE hR
  let u := fun i => e (j i)
  let f : R →ₗ[F] (Fin 4 → F) := LinearMap.pi fun i => B.flip (u i)
  have hi : Function.Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x h =>
      hn x fun y => DFunLike.congr_fun h y)
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank F R = finrank F (R →ₗ[F] F) from Subspace.dual_finrank_eq.symm)).mp hi
  refine ⟨u,f,?_,fun _ => rfl⟩
  intro v
  let g := fun i => v (Function.invFun j i)
  obtain ⟨z,hz⟩ := hs (e.constr F g)
  refine ⟨z,?_⟩
  funext i
  change B z (e (j i)) = v i
  rw [hz,Module.Basis.constr_basis]
  unfold g
  rw [Function.leftInverse_invFun (Fin.castLE_injective hR) i]

end Cut

theorem general_cut [Infinite F] (hv : V.FG) (hg : TailDeg 3 (growth V))
    (hR : 4 ≤ finrank F R) (g : R →ₗ[F] L)
    (h : ∃ N : ℕ, V^(N+1) = g.range * V^N) (hgV : g.range ≤ V)
    (B : R →ₗ[F] R →ₗ[F] F) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∀ᶠ v in general F R, ∃ N : ℕ, V^(N+1) = (g.comp (B v).ker.subtype).range * V^N := by
  obtain ⟨u,f,hf,he⟩ := Cut.four hR B hn
  obtain ⟨k,p,hp,hp'⟩ := Cut.relation hv hg (u := g ∘ u) (fun i => hgV ⟨u i,rfl⟩)
  filter_upwards [Cut.generic f hf hp'] with v h₀
  rw [he] at h₀
  exact Cut.relation_cut g h hgV (B v) u hp h₀

#print axioms general_cut
end Kap15.Hilbert
