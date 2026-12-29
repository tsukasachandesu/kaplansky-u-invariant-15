import ConeFlag

/-! The final rank-two section. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial Submodule Filter Kap15.Hilbert
variable {F σ τ ι κ : Type} [Field F] [Fintype σ] [DecidableEq σ] {a : σ → F} {n : ℕ}

theorem zero_regular {p : MvPolynomial (Fin n) F} (hp : p = 0) (i : Fin n) :
    Function.Injective (fun z : RingOf p => quot p (X i) * z) := by
  have hinj : Function.Injective (quot p) := by
    intro x y he
    apply sub_eq_zero.mp
    have h := (eq_zero p (x-y)).mp (by rw [map_sub,he,sub_self])
    simpa [hp] using h
  intro x y
  obtain ⟨x,rfl⟩ := surj p x
  obtain ⟨y,rfl⟩ := surj p y
  change quot p (X i) * quot p x = quot p (X i) * quot p y → _
  rw [← map_mul,← map_mul]
  exact fun h => congrArg (quot p) (mul_left_cancel₀ (X_ne_zero i) (hinj h))

variable {w : Fin (n+1) → σ → F} {i j : Fin (n+1)}

theorem zero_second (he : equation w a = X i * X j) :
    equation (w ∘ j.succAbove) a = 0 := by
  rw [← omit_eq, he,map_mul,omit_self,mul_zero]

theorem union_regular (he : equation w a = X i * X j) (hne : i ≠ j) :
    Function.Injective (fun z =>
      project w a j (quot (equation w a) (X i)) * z) := by
  obtain ⟨k,hk⟩ := (j.eq_self_or_eq_succAbove i).resolve_left hne
  rw [project,res_quot,hk,omit_other]
  exact zero_regular (zero_second he) _

variable [Fintype τ] [DecidableEq τ]
    (E : Type) [Field E] [Algebra F E] [Algebra (Params τ σ F) E]
    [IsScalarTower F (Params τ σ F) E] [IsFractionRing (Params τ σ F) E]
    (s : Sweep a τ)
    [Fintype ι] [Fintype κ] {g : κ → ι → MvPolynomial σ F} {d : κ → ℕ}

theorem split_sequence (hw : LinearIndependent F w) (he : equation w a = X i * X j)
    (hne : i ≠ j) (hg : ∀ k l, (g k l).IsHomogeneous (d k)) :
    ∀ᶠ m in atTop, sequence E s w g (m+1) =
      sequence E s (w ∘ i.succAbove) g (m+1) + sequence E s (w ∘ j.succAbove) g m := by
  have D (k : Fin (n+1)) : Dilation F (project w a k ∘ point w a) := by
    rw [project_point]
    exact pointDilation _ a (hw.comp _ Fin.succAbove_right_injective)
  have hmul : quot (equation w a) (X i) * quot (equation w a) (X j) = 0 := by
    rw [← map_mul,← he,rel]
  have hu := s.union E (point_null w a) (pointDilation w a hw)
    (project w a i) (project w a j) (D i) (D j) (project_surj w a i)
    (project_surj w a j) (var_linear w a hw i) hmul (union_regular he hne)
    (project_kernel w a i) (project_kernel w a j) hg
  rw [project_point,project_point] at hu
  exact hu

theorem compare {w : Fin 5 → σ → F} {i j : Fin 5}
    (hc : Fintype.card σ = 16) (hw : LinearIndependent F w)
    (he : equation w a = X i * X j) (hne : i ≠ j) :
    ∃ W : Fin 16 → σ → F, LinearIndependent F W ∧
      ∀ {κ ι : Type} [Fintype κ] [Fintype ι] {g : κ → ι → MvPolynomial σ F} {d : κ → ℕ},
      (∀ j i, (g j i).IsHomogeneous (d j)) →
      ∀ᶠ m in atTop, delta 11 (sequence E s W g) m =
        sequence E s (w ∘ i.succAbove) g (11+m) +
        sequence E s (w ∘ j.succAbove) g (10+m) := by
  have h0 : equation w a ≠ 0 := he.symm ▸ mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  obtain ⟨W,hW,_,h⟩ := grow_flag E s hw h0 11 (by omega)
  refine ⟨W,hW,?_⟩
  intro κ ι _ _ g d hg
  filter_upwards [h hg,shift_event (split_sequence E s hw he hne hg) 10] with m hm hm'
  rw [hm,show 11+m = (10+m)+1 by omega]
  exact hm'

#print axioms compare
end Kap15.Moving.Cone
end

