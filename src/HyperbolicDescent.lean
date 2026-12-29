import IndexWitt
import SubformChart

/-! Hyperbolicity descends along a quadric whose dimension and Witt
index prevent its occurrence in a small anisotropic kernel. -/
noncomputable section
namespace Kap15
open Module Subform QuadraticMap
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n m k d : ℕ}

theorem WittBound.zero_aniso {a : Fin n → F} (h : WittBound (Diag a) 0) : Aniso a := by
  intro x hx
  by_contra hne
  let f := LinearMap.toSpanSingleton F (Fin n → F) x
  have hi : Function.Injective f := by
    intro r s hrs
    exact smul_left_injective F hne hrs
  have hz : Diag a x = 0 := by rw [diag_Q]; exact hx
  have hu := h F f hi (fun r => by
    change Diag a (r • x) = 0
    rw [QuadraticMap.map_smul,hz,smul_zero])
  simp at hu

theorem WittBound.remove_plane {q : QuadraticForm F V}
    (h : WittBound (addPlane q) (k+1)) : WittBound q k := by
  intro W _ _ _ f hi hz
  let g : W × F →ₗ[F] V × F × F := (f.comp (LinearMap.fst F W F)).prod
    ((LinearMap.snd F W F).prod 0)
  have hg : Function.Injective g :=
    fun x y he => Prod.ext (hi (congrArg Prod.fst he))
      (congrArg (fun p => p.2.1) he)
  have ht (v : W × F) : addPlane q (g v) = 0 := by
    change q (f v.1) + v.2*0 = 0
    rw [hz,mul_zero,add_zero]
  have he := h _ g hg ht
  simpa using he

variable [CharZero F] {a : Fin n → F} {b : Fin (m+3) → F}
  [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand b + 0*t)]

set_option maxHeartbeats 740000 in
theorem aniso_witt_map (ha : Aniso a)
    (hb : ∀ i, b i ≠ 0) (hw : WittBound (Diag (algebraMap F (Chart b) ∘ b)) d)
    (hn : n = 2*(k+1)) (hs : n + d ≤ (m+3) + k) :
    WittBound (Diag (algebraMap F (Chart b) ∘ a)) k := by
  by_contra hh
  let j : Fin n := ⟨0,by omega⟩
  let x : Fin n → F := Pi.single j 1
  have hx : Q a x ≠ 0 := fun h => one_ne_zero (α:=F)
    (by simpa [x] using congrFun (ha x h) j)
  let l := Q a x * (b (Fin.castSucc (Fin.last (m+1))))⁻¹
  have hl : l ≠ 0 := mul_ne_zero hx (inv_ne_zero (hb _))
  obtain ⟨w,hg⟩ := chart_subform ha hb hn.le hh x
  let p := algebraMap F (Chart b)
  have hg' : Gram (p ∘ a) (fun i => p ∘ w i) (fun i => p l * (p ∘ b) i) := by
    simpa only [Function.comp_def,map_mul,l] using hg.map p
  exact hh (hg'.witt_up ((map_ne_zero p).mpr hl) hw hs)

set_option maxHeartbeats 780000 in
theorem WittBound.chart_half (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (hw : WittBound (Diag (algebraMap F (Chart b) ∘ b)) d)
    (hn : n = 2*(k+1)) (hs : n + d ≤ (m+3) + k)
    (h : WittBound (Diag a) k) :
    WittBound (Diag (algebraMap F (Chart b) ∘ a)) k := by
  induction k generalizing n with
  | zero => exact aniso_witt_map h.zero_aniso hb hw hn hs
  | succ k ih =>
    by_cases ht : Aniso a
    · exact aniso_witt_map ht hb hw hn hs
    obtain ⟨r,rfl⟩ : ∃ r, n = r+3 := ⟨n-3,by omega⟩
    letI : Invertible (2:F) := invertibleOfNonzero (NeZero.ne _)
    unfold Aniso at ht
    push Not at ht
    obtain ⟨x,hx,hx'⟩ := ht
    obtain ⟨c,hc,⟨e⟩⟩ := split_diagonal (m:=r) ha ⟨x,hx',hx⟩
    have h' : WittBound (Diag c) k := (h.of_isometry e.symm).remove_plane
    have hc' := ih hc (by omega) (by omega) h'
    obtain ⟨e'⟩ := (show SplitsOne a c from ⟨e⟩).map (algebraMap F (Chart b))
    exact hc'.plane.of_isometry e'

end Kap15
end
#print axioms Kap15.WittBound.chart_half
