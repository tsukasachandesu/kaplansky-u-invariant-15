import GradedShape

/-! Noetherian induction on the denominators of a graded quotient. -/
namespace Kap15.Hilbert
open Submodule Graded
open scoped Pointwise

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]
variable {V : Submodule F L} {Y Z : ℕ → Submodule F M}

/-- Closed under multiplication by degree one. -/
def Coherent (V : Submodule F L) (Y : ℕ → Submodule F M) : Prop :=
  ∀ n, V • Y n ≤ Y (n+1)

theorem coherent_powers (V : Submodule F L) (U : Submodule F M) :
    Coherent V (fun n => V^n • U) := by
  intro n
  simp only [pow_succ', Graded.mul_action, le_refl]

theorem Coherent.pow (hy : Coherent V Y) (n k : ℕ) :
    V^k • Y n ≤ Y (n+k) := by
  induction k with
  | zero => simp only [pow_zero,Submodule.one_smul,le_refl,Nat.add_zero]
  | succ k ih =>
    rw [pow_succ', Graded.mul_action, ← Nat.add_assoc]
    exact (Submodule.smul_mono le_rfl ih).trans (hy _)

theorem Coherent.stable {s : Set L} (hy : Coherent (span F s) Y) :
    Stable s {1} (fun i _ => Y i) := by
  constructor
  · exact fun i _ => hy i
  · intro i j
    rw [← Submodule.one_eq_span,Submodule.one_smul]

theorem seq_induction {U : Submodule F M} (hv : V.FG) (hu : U.FG)
    (P : (ℕ → Submodule F M) → Prop)
    (step : ∀ Y, Coherent V Y → (∀ n, Y n ≤ V^n • U) →
      (∀ Z, Coherent V Z → (∀ n, Z n ≤ V^n • U) → Y < Z → P Z) → P Y)
    (hy : Coherent V Y) (hb : ∀ n, Y n ≤ V^n • U) : P Y := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hv
  let V := span F s
  let X := fun i : ℕ => V^i • U
  let R := ↥(Rees F s {1})
  let pkg := fun (Z : ℕ → Submodule F M) => pack s {1} (fun i _ => Z i)
  have mono (Z T : ℕ → Submodule F M) (hle : Z ≤ T) : pkg Z ≤ pkg T := by
    apply span_mono
    rintro _ ⟨i,j,u,hu',rfl⟩
    exact ⟨i,j,u,hle i hu',rfl⟩
  have fg : (pkg X).FG := by
    apply pack_fg hs (Set.finite_singleton (1:L)) hu
    intro i j
    rw [← Submodule.one_eq_span]
    simp [X,V,Graded.layer,Submodule.one_smul]
  haveI : IsNoetherianRing R := noeth F hs (Set.finite_singleton 1)
  let N := pkg X
  haveI : Module.Finite R N := Module.Finite.iff_fg.mpr fg
  haveI : IsNoetherian R N := isNoetherian_of_isNoetherianRing_of_finite R N
  let J := fun Z => (pkg Z).comap N.subtype
  have all (I : Submodule R N) :
      ∀ Z, Coherent V Z → Z ≤ X → J Z = I → P Z := by
    induction I using IsNoetherian.induction with
    | _ I ih =>
      intro Z hz hZ e
      subst I
      apply step Z hz hZ
      intro T ht hT hlt
      refine ih (J T) ?_ T ht hT rfl
      refine ⟨comap_mono (mono _ _ hlt.le),?_⟩
      intro he
      apply hlt.not_ge
      intro i x hx
      have hm : tag F L i 0 x ∈ pkg T := tag_mem hx
      have hn : tag F L i 0 x ∈ N := mono _ _ hT hm
      have hm' : tag F L i 0 x ∈ pkg Z := he (show (⟨_,hn⟩ : N) ∈ J T from hm)
      exact hz.stable.reflect (j := 0) hm'
  exact all (J Y) Y hy hb rfl

end Kap15.Hilbert
