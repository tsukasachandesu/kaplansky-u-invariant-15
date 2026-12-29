import CurveChart

/-!
# Dimension bound for the affine rings of a linear section

Each homogeneous piece maps into the chart section. Its kernel contains
multiplication by the equation of the hyperplane. A bounded ascending
chain of finite-dimensional images is eventually constant.
-/

namespace Kap15.Curve
open Module
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V : Submodule E L}
variable {r N : ℕ}

def Growth (V : Submodule E L) (r N : ℕ) : Prop :=
  ∀ n ≥ N, finrank E (V^(n+1) : Submodule E L) = finrank E (V^n : Submodule E L) + r

theorem stable_total {A : Type} [AddCommGroup A] [Module E A]
    (P : ℕ → Submodule E A) (hp : Monotone P) (ht : ∀ x, ∃ n, x ∈ P n)
    (hfin : ∀ n, FiniteDimensional E (P n)) (hb : ∀ n ≥ N, finrank E (P n) ≤ r) :
    ∃ m ≥ N, P m = ⊤ := by
  let S : Set ℕ := {k | ∃ n ≥ N, k = finrank E (P n)}
  have hn : S.Nonempty := ⟨_,N,le_rfl,rfl⟩
  have hle : BddAbove S := ⟨r,by rintro _ ⟨n,h,rfl⟩; exact hb n h⟩
  obtain ⟨m,hm,he⟩ := Nat.sSup_mem hn hle
  refine ⟨m,hm,eq_top_iff.mpr ?_⟩
  intro x _
  obtain ⟨n,hx⟩ := ht x
  let k := max n m
  have hmk : m ≤ k := le_max_right _ _
  have h' : finrank E (P k) ≤ finrank E (P m) :=
    he ▸ (le_csSup hle (show finrank E (P k) ∈ S from ⟨k,hm.trans hmk,rfl⟩))
  have : FiniteDimensional E (P k) := hfin k
  rw [Submodule.eq_of_le_of_finrank_le (hp hmk) h']
  exact hp (le_max_left _ _) hx

noncomputable def shift (h : V) (n : ℕ) :
    (V^n : Submodule E L) →ₗ[E] (V^(n+1) : Submodule E L) where
  toFun x := ⟨x.val * h.val,step_mem x.property h.property⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (smul_mul_assoc _ _ _)

theorem shift_injective {h : V} (hh : h.val ≠ 0) (n : ℕ) :
    Function.Injective (shift h n) :=
  fun _ _ e => Subtype.ext (mul_right_cancel₀ hh (congrArg Subtype.val e))

namespace Axis
variable (s : Axis V) (h : V)

theorem stage_shift (n : ℕ) (x : (V^n : Submodule E L)) :
    s.stage h (n+1) (shift ⟨s.val,s.mem⟩ n x) = s.stage h n x := by
  rw [stage_val,stage_val]
  apply congrArg (s.proj h)
  apply Subtype.ext
  change x.val*s.val / s.val^(n+1) = x.val/s.val^n
  rw [pow_succ,mul_div_mul_right _ _ s.nz]

theorem stage_zero (n : ℕ) (x : (V^n : Submodule E L)) :
    s.stage h (n+1) (shift h n x) = 0 := by
  rw [stage_val,proj_zero]
  refine ⟨s.lift n x,Subtype.ext ?_⟩
  change x.val*h.val / s.val^(n+1) = h.val/s.val*(x.val/s.val^n)
  rw [pow_succ',div_mul_div_comm,mul_comm x.val]

theorem stage_mono : Monotone (fun n => LinearMap.range (s.stage h n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rintro _ ⟨x,rfl⟩
  exact ⟨_,s.stage_shift h n x⟩

theorem stage_bound (hV : V.FG) (hh : h.val ≠ 0) (hg : Growth V r N)
    (n : ℕ) (hn : N ≤ n) : finrank E (LinearMap.range (s.stage h (n+1))) ≤ r := by
  have : ∀ n : ℕ, FiniteDimensional E (V^n : Submodule E L) := powers_finite hV
  have hle : LinearMap.range (shift h n) ≤ LinearMap.ker (s.stage h (n+1)) := by
    rintro _ ⟨x,rfl⟩
    exact s.stage_zero h n x
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (shift_injective hh n)] at hdim
  have he := (s.stage h (n+1)).finrank_range_add_finrank_ker
  rw [hg n hn] at he
  omega

theorem full_stage (hV : V.FG) (hh : h.val ≠ 0) (hg : Growth V r N) :
    ∃ n ≥ N+1, Function.Surjective (s.stage h n) := by
  have hf (n : ℕ) : FiniteDimensional E (LinearMap.range (s.stage h n)) := by
    have := powers_finite hV n
    infer_instance
  have hb (m : ℕ) (hm : N+1 ≤ m) : finrank E (LinearMap.range (s.stage h m)) ≤ r := by
    cases m with
    | zero => omega
    | succ n => exact s.stage_bound h hV hh hg n (by omega)
  obtain ⟨m,hm,he⟩ := stable_total _ (s.stage_mono h) (s.total h) hf hb
  exact ⟨m,hm,LinearMap.range_eq_top.mp he⟩

theorem finite_cut (hV : V.FG) (hh : h.val ≠ 0) (hg : Growth V r N) :
    FiniteDimensional E (s.Cut h) := by
  obtain ⟨n,_,hn⟩ := s.full_stage h hV hh hg
  have := powers_finite hV n
  exact Module.Finite.of_surjective _ hn

end Axis
end Kap15.Curve
