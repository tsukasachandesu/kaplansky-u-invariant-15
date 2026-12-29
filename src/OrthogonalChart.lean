import OneParameter

/-!
# An orthogonal basis adapted to two linear forms

The first and last vectors of a basis can be prescribed when they
are nonzero and orthogonal in an anisotropic space.
-/

namespace Kap15.Subform
variable {F : Type} [Field F] {m n r : ℕ}

theorem pvect_add (a x y z : Fin n → F) : B a x (y+z) = B a x y + B a x z := by
  simp [B,mul_add,Finset.sum_add_distrib]

theorem pvect_smul (a x y : Fin n → F) (s : F) : B a x (s • y) = s * B a x y := by
  simp only [B,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem further_vector (a : Fin n → F) (u : Fin r → Fin n → F) (hr : r < n) :
    ∃ v : Fin n → F, v ≠ 0 ∧ ∀ i, B a (u i) v = 0 := by
  let f : (Fin n → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun v i => B a (u i) v
      map_add' := fun x y => funext fun i => pvect_add _ _ _ _
      map_smul' := fun c x => funext fun i => pvect_smul _ _ _ _ }
  by_contra h
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    by_contra hx₀
    exact h ⟨x,hx₀,fun i => congrFun hx i⟩))
  have he := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi,Fintype.card_fin] at he
  omega

theorem fill_orthogonal {a : Fin n → F} (ha : Aniso a) (u : Fin r → Fin n → F)
    (hm : m+r ≤ n) :
    ∃ (v : Fin m → Fin n → F) (b : Fin m → F), Gram a v b ∧ (∀ i, b i ≠ 0) ∧
      (∀ i j, B a (u i) (v j) = 0) := by
  induction m with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ j => Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨v,b,hv,hb,ho⟩ := ih (by omega)
    obtain ⟨z,hz,hz'⟩ := further_vector a (Fin.append u v) (by omega)
    have hu (i) : B a (u i) z = 0 := by simpa using hz' (Fin.castAdd m i)
    have hw (j) : B a z (v j) = 0 := by rw [Bsym]; simpa using hz' (Fin.natAdd r j)
    refine ⟨Fin.cons z v, Fin.cons (Q a z) b,hv.cons z rfl hw,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact fun h => hz (ha z h)
      | succ i => exact hb i
    · intro i j
      cases j using Fin.cases
      · exact hu i
      · exact ho i _

theorem Gram.snoc {a : Fin n → F} {u : Fin r → Fin n → F} {b : Fin r → F}
    (h : Gram a u b) (v : Fin n → F) {c : F}
    (hv : Q a v = c) (ho : ∀ i, B a (u i) v = 0) :
    Gram a (Fin.snoc u v) (Fin.snoc b c) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [Bself,hv]
  · rw [Bsym]; simp [ho,Ne.symm (Fin.castSucc_ne_last _)]
  · simp [ho]
  · simpa using h _ _

theorem orthogonal_ends {a u v : Fin (m+2) → F} (ha : Aniso a)
    (hu : u ≠ 0) (hv : v ≠ 0) (ho : B a u v = 0) :
    ∃ (w : Fin (m+2) → Fin (m+2) → F) (b : Fin (m+2) → F),
      Gram a w b ∧ (∀ i, b i ≠ 0) ∧ w 0 = u ∧ w (Fin.last (m+1)) = v := by
  obtain ⟨w,b,hg,hb,h⟩ := fill_orthogonal ha ![u,v] (m := m) (by omega)
  have hw : Gram a (Fin.cons u w) (Fin.cons (Q a u) b) := hg.cons u rfl (h 0)
  have hl (i : Fin (m+1)) : B a ((Fin.cons u w : Fin (m+1) → Fin (m+2) → F) i) v = 0 := by
    cases i using Fin.cases with
    | zero => exact ho
    | succ i => rw [Bsym]; exact h 1 i
  refine ⟨_,_,hw.snoc v rfl hl,?_,?_,Fin.snoc_last _ _⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact fun he => hv (ha v he)
    | cast i =>
      rw [Fin.snoc_castSucc]
      cases i using Fin.cases with
      | zero => exact fun he => hu (ha u he)
      | succ i => exact hb i
  · rw [show (0 : Fin (m+2)) = (0 : Fin (m+1)).castSucc by rfl,
      Fin.snoc_castSucc, Fin.cons_zero]

end Kap15.Subform
