import CutLower

/-! A growth bound for the last curve cut over the base. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F K T : Type} [Field F] [Field K] [Field T] [CharZero F]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    {X : Submodule F K} {V W U : Submodule F T} {k d : ℕ}

def cutSeq (V W U : Submodule F T) (d i : ℕ) : Seq :=
  fun j => delta d (fun m => dim (V^m * (W^j * U))) i

theorem cut_poly (hv : V.FG) (hw : W.FG) (hu : U.FG) (d i : ℕ) :
    PolyTail (cutSeq V W U d i) := by
  induction d generalizing i with
  | zero =>
    have e : cutSeq V W U 0 i = sectionDim W (V^i * U) := by
      ext j
      simp only [cutSeq,delta_zero,sectionDim,mul_left_comm]
    rw [e]
    exact section_poly hw ((hv.pow i).mul hu)
  | succ d ih =>
    have e : cutSeq V W U (d+1) i = cutSeq V W U d (i+1) - cutSeq V W U d i :=
      funext fun _ => delta_next_value d _ _
    rw [e]
    exact (ih _).sub (ih _)

set_option maxHeartbeats 1100000 in
theorem cut_degree
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead (d+1) (growth X) 2)
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V)
    (hw : W.FG) (hw1 : 1 ≤ W) (hu : U.FG) (h₀ : extend K U ≠ ⊥)
    (hd : TailDeg (k+1) (sectionDim (extend K W) (extend K U))) :
    ∀ᶠ i in atTop, TailDeg (k+2) (cutSeq V W U d i) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hv : V.FG := hV ▸ hX.map _
  have hv1 : 1 ≤ V := by
    rw [←hV,Submodule.one_le]
    exact ⟨1,Submodule.one_le.mp h1,map_one (IsScalarTower.toAlgHom F K T)⟩
  obtain ⟨N,m,hm,hb⟩ := mixed_power_bound hX h1 hg hV hw hw1 hu h₀ hd
  have hs := (section_lead hX h1 hg hx ((hw.pow N).mul hu)).stride hm
  rw [hV] at hs
  have ht := hs.next.times_shift_pow k
  rw [show d+1+1+k=k+2+d by omega] at ht
  have ht' := (tail_iff.mp ht).stride (Nat.succ_pos d)
  rw [mul_zero] at ht'
  obtain ⟨M,hM⟩ := eventually_atTop.mp (all_cuts_nonneg hv hw hu (d+1))
  filter_upwards [eventually_ge_atTop M] with i hi
  apply remove_power (tail_iff.mpr ht') (cut_poly hv hw hu d i)
  · exact Eventually.of_forall (hM i hi d (by omega))
  filter_upwards [eventually_ge_atTop i] with n hn
  have he := growth_from_cuts (f := fun j => dim (V^j * (W^n * U))) (m := i)
    (d := d) (fun j hj m hm => hM m (hi.trans hm) j hj n) n
  refine he.trans (le_trans ?_ (hb ((d+1)*n)))
  rw [mul_left_comm (W^_)]
  refine dim_le (mul_le_mul' (power_grows hv1 ?_) (mul_le_mul' (power_grows hw1 ?_) le_rfl))
    ((hv.pow _).mul ((hw.pow _).mul hu))
  · rw [Nat.succ_mul]
    omega
  · exact Nat.le_mul_of_pos_left n (Nat.succ_pos d)

#print axioms cut_degree
end Kap15.Hilbert
end
