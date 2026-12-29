import ConeDrop

/-! Iterate the linear cuts, keeping the same choice of motion. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial Submodule Filter Kap15.Hilbert
variable {F σ τ ι κ : Type} [Field F] [Fintype σ] [DecidableEq σ] {a : σ → F} {n : ℕ}

theorem extend_one {w : Fin n → σ → F} (hw : LinearIndependent F w)
    (hc : n < Fintype.card σ) :
    ∃ v : σ → F, LinearIndependent F (Fin.cons v w) := by
  have he : span F (Set.range w) ≠ ⊤ := by
    intro he
    have hdim := finrank_span_eq_card hw
    rw [he,finrank_top,Module.finrank_pi,Fintype.card_fin] at hdim
    omega
  obtain ⟨v,hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr he)
  exact ⟨v,hw.finCons hv.2⟩

theorem extend_equation (v : σ → F) (w : Fin n → σ → F) :
    omitX F 0 (equation (Fin.cons v w) a) = equation w a := by
  rw [omit_eq]
  congr 1

theorem delta_further {f g h : Seq} (r : ℕ)
    (hfg : ∀ᶠ m in atTop, f (m+1) - f m = g (m+1))
    (hgh : ∀ᶠ m in atTop, delta r g m = h (r+m)) :
    ∀ᶠ m in atTop, delta (r+1) f m = h ((r+1)+m) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfg
  filter_upwards [eventually_ge_atTop N,shift_event hgh 1] with m hm h'
  have hd : delta r (diff f) m = delta r (fun k => g (1+k)) m :=
    delta_tail (fun k hk => by rw [diff_apply,hN _ (hm.trans hk),Nat.add_comm])
  rw [delta_succ,hd,delta_shift,h',Nat.add_assoc]

variable [Fintype τ] [DecidableEq τ]
    (E : Type) [Field E] [Algebra F E] [Algebra (Params τ σ F) E]
    [IsScalarTower F (Params τ σ F) E] [IsFractionRing (Params τ σ F) E]
    (s : Sweep a τ)

def sequence (w : Fin n → σ → F) (g : κ → ι → MvPolynomial σ F) : Seq :=
  s.sectionDim E (point w a) g

variable [Fintype ι] [Fintype κ] {g : κ → ι → MvPolynomial σ F} {d : κ → ℕ}

theorem cut (w : Fin (n+1) → σ → F) (i : Fin (n+1)) (hw : LinearIndependent F w)
    (hne : equation (w ∘ i.succAbove) a ≠ 0) (hg : ∀ j k, (g j k).IsHomogeneous (d j)) :
    ∀ᶠ m in atTop, sequence E s w g (m+1) - sequence E s w g m =
      sequence E s (w ∘ i.succAbove) g (m+1) := by
  have D : Dilation F (project w a i ∘ point w a) := by
    rw [project_point]
    exact pointDilation _ a (hw.comp _ Fin.succAbove_right_injective)
  have hc := s.difference E (point_null w a) (pointDilation w a hw) (project w a i) D
    (project_surj w a i) (var_linear w a hw i) (project_regular w a i hne)
    (project_kernel w a i) hg
  rw [project_point] at hc
  exact hc

theorem grow_flag {w : Fin n → σ → F} (hw : LinearIndependent F w)
    (hne : equation w a ≠ 0) (r : ℕ) (hc : n+r ≤ Fintype.card σ) :
    ∃ W : Fin (n+r) → σ → F, LinearIndependent F W ∧ equation W a ≠ 0 ∧
      ∀ {κ ι : Type} [Fintype κ] [Fintype ι] {g : κ → ι → MvPolynomial σ F} {d : κ → ℕ},
      (∀ j i, (g j i).IsHomogeneous (d j)) →
      ∀ᶠ m in atTop, delta r (sequence E s W g) m = sequence E s w g (r+m) := by
  induction r with
  | zero =>
    refine ⟨w,hw,hne,?_⟩
    intros
    simp
  | succ r ih =>
    obtain ⟨u,hu,hnu,he⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := extend_one hu (by omega)
    have hd : equation (Fin.cons v u) a ≠ 0 := fun h0 =>
      hnu ((extend_equation v u).symm.trans (by rw [h0,map_zero]))
    refine ⟨Fin.cons v u,hv,hd,?_⟩
    intro κ ι _ _ g d hg
    have htail : Fin.cons v u ∘ (0 : Fin (n+r+1)).succAbove = u := by
      ext i
      simp
    have hc' := cut E s (Fin.cons v u) 0 hv (by rw [htail]; exact hnu) hg
    rw [htail] at hc'
    exact delta_further r hc' (he hg)

#print axioms grow_flag
end Kap15.Moving.Cone
end

