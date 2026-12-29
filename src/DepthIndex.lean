import PlaneEverywhere
import OldRoot

/-!
# Minimize the number of quadric steps from a division algebra

The initial form and the initial field are allowed to vary. This makes
minimality available even after a division-preserving base change.
-/
namespace Kap15

def BadDepth (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (a : Fin 15 → F)
      (K : Type) (_ : Field K) (p : F →+* K),
    (∀ i, a i ≠ 0) ∧ NoZeroDivisors (EvenAlg a) ∧
    ChartPath F K p (List.replicate n 16) ∧ ¬ PlaneDiv 4 (fun i => p (a i))

variable {F K : Type} [Field F] [Field K] {a : Fin 15 → F}
    {p : F →+* K} {n : ℕ}

theorem Reached.chart_length {f : K₀ →+* F} (h : Reached F f) :
    ∃ n, ChartPath K₀ F f (List.replicate n 16) := by
  induction h with
  | base => exact ⟨0,.nil _⟩
  | @extend G _ g prior b hb hn ih =>
    obtain ⟨m,hp⟩ := ih
    have : Fact (∀ r : ChartFrac G 13, r^2 ≠ radicand (m := 13) b + 0*r) := hn
    have step : ChartPath G (Quad b) (algebraMap G (Quad b)) [16] :=
      ChartPath.cons (m := 13) b (anisotropic_coeff_ne_zero b hb) (.nil _)
    exact ⟨m+1,by rw [List.replicate_add]; exact hp.trans step⟩

theorem FirstLoss.bad_depth (h : FirstLoss) : ∃ n, BadDepth n := by
  obtain ⟨F,_,_,f,b,_,hr,_,_,_,hb,_,_,hp,_⟩ := h.matrix_plane
  let g := (algebraMap F (Quad b)).comp f
  have hr' : Reached (Quad b) g := Reached.extend hr b hb
  obtain ⟨n,hp'⟩ := hr'.chart_length
  exact ⟨n,K₀,inferInstance,inferInstance,coeff₀,Quad b,inferInstance,g,
    coeff₀_ne,Seed.generic_even_division 15,hp',fun h4 => h4.excludes hp⟩

theorem PlaneDiv.at_division [CharZero F] (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) : PlaneDiv 4 a :=
  PlaneDiv.four (anisotropic_of_even_domain a ha hd) (no_plane_at_division ha hd)

theorem no_depth_zero : ¬ BadDepth 0 := by
  rintro ⟨F,_,_,a,K,_,p,ha,hd,path,h⟩
  change ChartPath F K p [] at path
  cases path
  exact h (PlaneDiv.at_division ha hd)

theorem no_depth_one : ¬ BadDepth 1 := by
  rintro ⟨F,_,_,a,K,_,p,ha,hd,path,h⟩
  change ChartPath F K p [16] at path
  cases path with
  | cons b hb rest =>
    cases rest
    have : Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r) :=
      inferInstanceAs (Fact (∀ r : ChartFrac F 13, r^2 ≠ radicand (m := 13) b + 0*r))
    exact h (PlaneDiv.four (Hilbert.division_step ha hb hd)
      (Hilbert.no_plane_step ha hb hd))

theorem BadDepth.lower (h : BadDepth n) : 2 ≤ n := by
  match n with
  | 0 => exact (no_depth_zero h).elim
  | 1 => exact (no_depth_one h).elim
  | k+2 => omega

theorem depth_regular (h : ¬BadDepth n) [CharZero F] (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (path : ChartPath F K p (List.replicate n 16)) :
    PlaneDiv 4 (fun i => p (a i)) := by
  by_contra h4
  exact h ⟨F,inferInstance,inferInstance,a,K,inferInstance,p,ha,hd,path,h4⟩

end Kap15
