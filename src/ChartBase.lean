import ThreeFlags

/-!
# Base change of quadric charts and compatibility of the two orders of flags
-/

namespace Kap15

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1.H2.R1.H2.R1.lean#L1271-L1313 (via LTS Wiki)
-- Credit: @bigdegenenergy
theorem chart_embedding {F G : Type} [Field F] [Field G] (j : F →+* G)
    {m : ℕ} (b : Fin (m+3) → F) :
    ∃ p : Chart b →+* Chart (fun i => j (b i)), Function.Injective p ∧
      ∀ c, p (algebraMap F (Chart b) c) =
        algebraMap G (Chart (fun i => j (b i))) (j c) := by
  let RF := ChartPoly F m
  let LF := ChartFrac F m
  let RG := ChartPoly G m
  let LG := ChartFrac G m
  let δF := radicand b
  let δG := radicand (fun i => j (b i))
  have hmap_inj : Function.Injective (MvPolynomial.map (σ := Fin (m+1)) j) :=
    MvPolynomial.map_injective _ j.injective
  let r : LF →+* LG := IsFractionRing.map (j := MvPolynomial.map (σ := Fin (m+1)) j) hmap_inj
  have hr_map : ∀ p : RF, r (algebraMap RF LF p) = algebraMap RG LG (MvPolynomial.map j p) :=
    fun p => IsLocalization.map_eq (M := nonZeroDivisors RF) (T := nonZeroDivisors RG)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hmap_inj) p
  have hr_F : ∀ c : F, r (algebraMap F LF c) = algebraMap G LG (j c) := fun c => by
    have h1 : algebraMap F LF c = algebraMap RF LF (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply F RF LF]; rfl
    rw [h1, hr_map, MvPolynomial.map_C]
    rw [IsScalarTower.algebraMap_apply G RG LG]; rfl
  have hr_δ : r δF = δG := by
    dsimp only [δF, δG, radicand]
    rw [map_mul, map_neg, map_inv₀, map_add, map_sum, hr_F, hr_F]
    congr 2
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, hr_F, hr_map, MvPolynomial.map_X]
  let f : QuadraticAlgebra LF δF 0 →+* QuadraticAlgebra LG δG 0 :=
    { toFun := fun q => ⟨r q.re, r q.im⟩
      map_one' := by
        apply QuadraticAlgebra.ext
        · change r 1 = 1; exact map_one r
        · change r 0 = 0; exact map_zero r
      map_mul' := fun q1 q2 => by
        apply QuadraticAlgebra.ext
        · change r (q1 * q2).re = (⟨r q1.re, r q1.im⟩ * ⟨r q2.re, r q2.im⟩ : QuadraticAlgebra LG δG 0).re
          simp [QuadraticAlgebra.re_mul, hr_δ]
        · change r (q1 * q2).im = (⟨r q1.re, r q1.im⟩ * ⟨r q2.re, r q2.im⟩ : QuadraticAlgebra LG δG 0).im
          simp [QuadraticAlgebra.im_mul]
      map_zero' := by
        apply QuadraticAlgebra.ext
        · change r 0 = 0; exact map_zero r
        · change r 0 = 0; exact map_zero r
      map_add' := fun q1 q2 => by apply QuadraticAlgebra.ext <;> simp }
  refine ⟨f, ?_, fun c => ?_⟩
  · intro q1 q2 h
    apply QuadraticAlgebra.ext
    · exact r.injective (congrArg QuadraticAlgebra.re h)
    · exact r.injective (congrArg QuadraticAlgebra.im h)
  · apply QuadraticAlgebra.ext
    · change r (algebraMap F LF c) = algebraMap G LG (j c)
      exact hr_F c
    · change r 0 = 0
      simp

variable {K L E : Type} [Field K] [Field L] [Field E]

theorem ChartPath.base_change {p : K →+* L} {ds : List ℕ} (path : ChartPath K L p ds)
    [hn : NeZero (2 : E)] (i : K →+* E) :
    ∃ (T : Type) (_ : Field T) (j : L →+* T) (p' : E →+* T), ChartPath E T p' ds ∧
      ∀ k, j (p k) = p' (i k) := by
  induction path generalizing E with
  | nil => exact ⟨E, inferInstance, i, RingHom.id E, .nil _, fun _ => rfl⟩
  | @cons K L _ _ m b hb hs p ds rest ih =>
    let b' : Fin (m+3) → E := fun k => i (b k)
    have hb' : ∀ k, b' k ≠ 0 := fun k => (map_ne_zero i).mpr (hb k)
    have := chart_field b' hb'
    haveI : NeZero (2 : Chart b') :=
      NeZero.nat_of_injective (n := 2) (algebraMap E (Chart b')).injective
    obtain ⟨r, _, hr⟩ := chart_embedding i b
    obtain ⟨T, instT, j, p', hpath, hsq⟩ := ih (E := Chart b') r
    refine ⟨T, instT, j, p'.comp (algebraMap E (Chart b')), .cons b' hb' hpath, ?_⟩
    intro x
    exact (hsq _).trans (congrArg p' (hr x))

theorem ChartPath.split {p : K →+* L} {ds es : List ℕ} (path : ChartPath K L p (ds ++ es)) :
    ∃ (E : Type) (_ : Field E) (r : K →+* E) (s : E →+* L),
      ChartPath K E r ds ∧ ChartPath E L s es ∧ p = s.comp r := by
  induction ds generalizing K with
  | nil => exact ⟨K, inferInstance, RingHom.id K, p, .nil _, path, rfl⟩
  | cons d ds ih =>
    cases path with
    | @cons K' L' _ _ m b hb hs p' t tail =>
      obtain ⟨E, instE, r, s, hr, ht, eq⟩ := ih tail
      subst p'
      exact ⟨E, instE, r.comp (algebraMap K (Chart b)), s, .cons b hb hr, ht, rfl⟩

end Kap15
