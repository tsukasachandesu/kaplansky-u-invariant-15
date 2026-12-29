import PairChoice

/-! Quotient by the image of a regular degree-one operator. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L M R S : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [AddCommGroup S] [Module F S]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L}
    {V : Submodule F L} {C : R → R → Bool → End L M}
    {Y Z : Bool → ℕ → Submodule F M}

structure Invariant (V : Submodule F L) (C : R → R → Bool → End L M)
    (Y Z : Bool → ℕ → Submodule F M) : Prop where
  coh : ∀ s, Coherent V (Z s)
  le : ∀ s, Z s ≤ Y s
  send : ∀ v w s n z, z ∈ Z s n → C v w s z ∈ Z (!s) (n+1)

def defect (Y Z : Bool → ℕ → Submodule F M) (s : Bool) (n : ℕ) :=
  dim (Y s n) - dim (Z s n)

def enlarge (Y Z : Bool → ℕ → Submodule F M) (f : Bool → End L M)
    (s : Bool) : ℕ → Submodule F M := Z s ⊔ shifted (Y (!s)) (f (!s)) 1

theorem PairAction.restrict (hc : PairAction B g C Y) (j : S →ₗ[F] R) :
    PairAction (B.compl₁₂ j j) (g.comp j) (fun r t => C (j r) (j t)) Y where
  send r t := hc.send (j r) (j t)
  square r t := hc.square (j r) (j t)
  anti v w r t := hc.anti (j v) (j w) (j r) (j t)

variable [FiniteDimensional L M]

theorem Invariant.enlarge {v w : R} (hz : Invariant V C Y Z) (hc : PairAction B g C Y)
    (hy : ∀ s, Coherent V (Y s)) {j : S →ₗ[F] R}
    (hv : ∀ r, B v (j r) = 0) (hw : ∀ r, B w (j r) = 0) :
    Invariant V (fun r t => C (j r) (j t)) Y (Hilbert.enlarge Y Z (C v w)) where
  coh s := (hz.coh s).sup ((hy _).shifted _ _)
  le s := by
    apply sup_le (hz.le s)
    apply (shifted_le_iff _ _).mpr
    intro n z h
    simpa only [Bool.not_not] using hc.send v w (!s) n z h
  send r t s n z h := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add]
    apply add_mem
    · exact Submodule.mem_sup_left (hz.send _ _ _ _ a ha)
    apply Submodule.mem_sup_right
    cases n with
    | zero =>
      have he : b = 0 := by simpa [shifted] using hb
      rw [he,map_zero]
      exact zero_mem _
    | succ n =>
      rw [shifted_apply] at hb ⊢
      obtain ⟨y,hy',rfl⟩ := hb
      simp only [LinearMap.restrictScalars_apply,Bool.not_not]
      have he := hc.anti v w (j r) (j t) (hv r) (hv t) (hw r) (hw t) (!s) y
      simp only [Bool.not_not] at he
      have hm := hc.send (j r) (j t) (!s) n y hy'
      simp only [Bool.not_not] at hm
      refine ⟨-C (j r) (j t) (!s) y, neg_mem hm,?_⟩
      rw [LinearMap.restrictScalars_apply,map_neg]
      exact neg_eq_of_add_eq_zero_right he

theorem image_quotient {A D P : Submodule F M} (f : M →ₗ[F] M)
    (ha : A.FG) (hp : P.FG) (hd : D ≤ A)
    (h : ∀ x ∈ A, f x ∈ P ↔ x ∈ D) :
    dim (P ⊔ A.map f) - dim P = dim A - dim D := by
  have he : A ⊓ LinearMap.ker (P.mkQ.comp f) = D := by
    ext x
    simp only [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.comp_apply,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx => (h _ hx.1).mp hx.2,fun hx => ⟨hd hx,(h _ (hd hx)).mpr hx⟩⟩
  have h₁ := rank_nullity (P.mkQ.comp f) A ha
  rw [he] at h₁
  have h₂ := rank_nullity P.mkQ _ (hp.sup (ha.map f))
  rw [Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left,Submodule.map_sup,
    Submodule.mkQ_map_self,bot_sup_eq,← Submodule.map_comp] at h₂
  omega

theorem Invariant.recursion {v w : R} (hz : Invariant V C Y Z) (hc : PairAction B g C Y)
    (hy : ∀ s n, (Y s n).FG) (s : Bool)
    (hr : EventuallyRegular (Y (!s)) (Z (!s)) (pairScalar B g v w)) :
    ∀ᶠ n in atTop, defect Y (Hilbert.enlarge Y Z (C v w)) s (n+1) =
      defect Y Z s (n+1) - defect Y Z (!s) n := by
  filter_upwards [hr] with n hn
  have hi : ∀ z ∈ Y (!s) n, (C v w (!s)).restrictScalars F z ∈ Z s (n+1) ↔ z ∈ Z (!s) n := by
    intro z h
    constructor
    · intro he
      apply hn z h
      have hm := hz.send v w s (n+1) _ he
      have eq := hc.square v w (!s) z
      simp only [Bool.not_not] at eq
      rw [←eq]
      exact hm
    · intro he
      simpa only [LinearMap.restrictScalars_apply,Bool.not_not] using hz.send v w (!s) n z he
  have h := image_quotient _ (hy _ _) ((hy _ _).of_le (hz.le s (n+1))) (hz.le (!s) n) hi
  simp only [defect,Hilbert.enlarge,Pi.sup_apply,shifted_apply]
  omega

end Kap15.Hilbert
