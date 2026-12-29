import PerpThree
import RootAfterTwo
import OddBaseChange

/-! The scalar under the required square root lies in the initial field.
Adjoin it before the two chart extensions, then lift the odd extension. -/
namespace Kap15.Hilbert.OddSection
open Module QuadraticMap

variable {F K L E : Type} [Field F] [Field K] [Field L] [Field E]
    {m n : ℕ} {a : Fin 15 → F}

theorem map_row_li [NeZero (2:L)] {u : Fin m → Fin n → L} (h : LinearIndependent L u)
    (j : L →+* E) : LinearIndependent E (fun i => j ∘ u i) := by
  obtain ⟨v,hv⟩ := Subform.dual_B (a:=fun _ => (1:L)) (fun _ => one_ne_zero) h
  apply Fintype.linearIndependent_iff.mpr
  intro r hr i
  let w := j ∘ v i
  have h' (l : Fin m) : (j ∘ u l) ⬝ᵥ w = if l = i then 1 else 0 := by
    simpa [dotProduct,Subform.B,w,map_sum,apply_ite j] using congrArg j (hv i l)
  have he := congrArg (fun x => x ⬝ᵥ w) hr
  simpa [sum_dotProduct,smul_dotProduct,h'] using he

theorem diag_map_eq (j : L →+* E) (a x : Fin n → L) :
    Diag (j ∘ a) (j ∘ x) = j (Diag a x) := by
  simp only [Diag,weightedSumSquares_apply,Function.comp_apply,map_sum,map_mul,smul_eq_mul]

theorem polar_map_eq (j : L →+* E) (a x y : Fin n → L) :
    polar (Diag (j ∘ a)) (j ∘ x) (j ∘ y) = j (polar (Diag a) x y) := by
  have h : j ∘ x + j ∘ y = j ∘ (x+y) := funext fun i => (map_add j (x i) (y i)).symm
  rw [polar,polar,h,diag_map_eq,diag_map_eq,diag_map_eq,map_sub,map_sub]

variable [CharZero F] {p : F →+* K} {ds : List ℕ}

theorem chart_root_four (path : ChartPath F K p ds) (hlen : ds.foldl nextExponent 5 = 4)
    (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) (d : F) :
    ∃ (T : Type) (_ : Field T) (j : K →+* T),
      IsSquare (j (p d)) ∧ IndexBound T 4 (EvenAlg (j ∘ p ∘ a)) := by
  obtain ⟨M,_,f,hs,hM⟩ := root_of_bound ha (hi.bound ha) (by decide : 5 < 6) d
  let : NeZero (2:M) := NeZero.nat_of_injective (n:=2) f.injective
  obtain ⟨T,iT,j,g,hp,hc⟩ := path.base_change f
  refine ⟨T,iT,j,by rw [hc];exact hs.map g,?_⟩
  have h := hp.bound (n:=7) (f ∘ a) (fun i => (map_ne_zero f).mpr (ha i)) hM
  rw [hlen] at h
  rw [show j ∘ p ∘ a = fun i => g (f (a i)) from funext (fun i => hc _)]
  exact h

variable [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 1300000 in
theorem chart_perp_three (path : ChartPath F K p ds)
    (hlen : ds.foldl nextExponent 5 = 4) (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    (w : Fin 15 → F) (hw : Diag a w ≠ 0)
    (u : Fin 3 → Fin 15 → L) (li : LinearIndependent L u) :
    let g := (algebraMap K L).comp p
    let q := Diag (g ∘ a)
    (∀ i, q (u i) = 0) → (∀ i j, polar q (u i) (u j) = 0) →
    (∀ i, polar q (u i) (g ∘ w) = 0) → 2 ∣ finrank K L := by
  intro g q hu hp hw'
  by_contra h
  have ho := Nat.not_even_iff_odd.mp (mt Even.two_dvd h)
  obtain ⟨T,iT,j,hs,hj⟩ := chart_root_four path hlen ha hi (scale (m:=7) a * Diag a w)
  have : NeZero (2:L) := NeZero.nat_of_injective (n:=2) g.injective
  have : NeZero (2:T) := NeZero.nat_of_injective (n:=2) (j.comp p).injective
  obtain ⟨E,_,_,_,f,hf,hc⟩ := odd_over_map j ho
  have hb (i) : (j ∘ p ∘ a) i ≠ 0 := (map_ne_zero j).mpr ((map_ne_zero p).mpr (ha i))
  let l := (algebraMap T E).comp (j.comp p)
  have eq : l = f.comp g := RingHom.ext fun x => (hc (p x)).symm
  apply (Nat.not_even_iff_odd.mpr hf)
  apply even_iff_two_dvd.mpr
  apply normal_three hb hj _ (map_row_li li f) (l ∘ w)
  · intro i
    change Diag (l ∘ a) (f ∘ u i) = 0
    rw [eq]; exact (diag_map_eq f (g ∘ a) _).trans (by change f (q (u i)) = _;rw [hu i,map_zero])
  · intro i k
    change polar (Diag (l ∘ a)) (f ∘ u i) (f ∘ u k) = 0
    rw [eq]; exact (polar_map_eq f (g ∘ a) _ _).trans (by change f (polar q (u i) (u k)) = _;rw [hp i k,map_zero])
  · change Diag (l ∘ a) (l ∘ w) ≠ 0
    rw [diag_map_eq];exact (map_ne_zero l).mpr hw
  · change IsSquare (scale (m:=7) (l ∘ a) * Diag (l ∘ a) (l ∘ w))
    have hscale : scale (m:=7) (l ∘ a) = l (scale (m:=7) a) := by
      simp only [scale,map_mul,map_pow,map_neg,map_one,map_prod,Function.comp_apply]
    rw [diag_map_eq,hscale,← map_mul]
    exact hs.map (algebraMap T E)
  · intro i
    change polar (Diag (l ∘ a)) (f ∘ u i) (l ∘ w) = 0
    rw [eq]; exact (polar_map_eq f (g ∘ a) _ (g ∘ w)).trans (by change f (polar q (u i) (g ∘ w)) = _;rw [hw' i,map_zero])

end Kap15.Hilbert.OddSection
#print axioms Kap15.Hilbert.OddSection.chart_perp_three
