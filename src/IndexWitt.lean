import FourFlagWitt
import OddFamilyAction
import FiberAction
import PerpSpan

/-! The Clifford index bounds the Witt index. An orthogonal frame
passes a bound upward at a cost of its codimension. -/
noncomputable section
namespace Kap15
open Module Index Subform Hilbert.OddSection
variable {F : Type} [Field F] {m n k h : ℕ}

set_option maxHeartbeats 780000 in
theorem IndexBound.witt [CharZero F] {a : Fin (2*m+1) → F}
    (hi : IndexBound F h (OddEven a)) (ha : ∀ i, a i ≠ 0) :
    WittBound (Diag a) (m-h) := by
  intro W _ _ _ f hf hz
  let w := finBasis F W
  let u := fun i => f (w i)
  have li : LinearIndependent F u := w.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hq (x : W) : Q a (f x) = 0 := (diag_Q _ _).symm.trans (hz x)
  have ho (i j : Fin (finrank F W)) : B a (u i) (u j) = 0 := by
    have he : Q a (fun l => 1*f (w i) l - 1*f (w j) l) = 0 := by
      simpa [Pi.sub_def] using (show Q a (f (w i) - f (w j)) = 0 by rw [←map_sub,hq])
    rw [Qline,hq,hq] at he
    change B a (f (w i)) (f (w j)) = 0
    apply mul_left_cancel₀ (NeZero.ne (2:F))
    linear_combination -he
  obtain ⟨V,_,_,_,he,⟨ρ⟩⟩ := family_rep (E:=F) ha u li (fun i => hq (w i)) (fun i j _ => ho i j)
  have hd := hi.action_dvd (cliffordEven_finrank_and_center a ha).2.1 ρ
  have hv : 0 < finrank F V := Nat.pos_of_ne_zero fun hh => by
    rw [hh,mul_zero] at he
    exact (by positivity : (0:ℕ) < 4^m).ne he
  have le : 2^(finrank F W + (h+m)) ≤ 2^(2*m) := by
    rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 from rfl,←he]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hv hd)
  have := (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp le
  omega

set_option maxHeartbeats 620000 in
theorem Subform.Gram.witt_up {a : Fin n → F} {b : Fin m → F}
    {v : Fin m → Fin n → F} {l : F}
    (hg : Gram a v (fun i => l*b i)) (hl : l ≠ 0)
    (hw : WittBound (Diag b) k) (hm : n + k ≤ m + h) :
    WittBound (Diag a) h := by
  intro W _ _ _ f hf hz
  let g := combine v
  let p : W × (Fin m → F) →ₗ[F] (Fin n → F) := f.coprod (-g)
  let r := (LinearMap.snd F W (Fin m → F)).domRestrict p.ker
  have hker (x : p.ker) : f x.val.1 = g x.val.2 := by
    have h0 : f x.val.1 + -(g x.val.2) = 0 := x.property
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg];exact h0)
  have hr : Function.Injective r := by
    intro x y hxy
    change x.val.2 = y.val.2 at hxy
    apply Subtype.ext
    exact Prod.ext (hf (by rw [hker,hker,hxy])) hxy
  have hq (x : p.ker) : Diag b (r x) = 0 := by
    have hh := hz x.val.1
    rw [hker,diag_Q,show g = combine v from rfl,hg.combine_Q,Q_scale] at hh
    rw [diag_Q]
    exact (mul_eq_zero.mp hh).resolve_left hl
  have ht := hw _ r hr hq
  have hv := (LinearMap.range p).finrank_le
  have he := p.finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_pi,Fintype.card_fin] at he
  rw [finrank_pi,Fintype.card_fin] at hv
  omega

end Kap15
end
#print axioms Kap15.IndexBound.witt
#print axioms Kap15.Subform.Gram.witt_up
