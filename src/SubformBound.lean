import BaseMoves

/-!
# A rank bound for a rational representation of a diagonal polynomial

Extract one constant norm at each step by applying weighted descent over
the rational function field of the other variables. Move that vector
to the ground field without disturbing the orthogonals already chosen.
-/

namespace Kap15.Subform
open MvPolynomial
variable {F : Type} [Field F] {n r m : ℕ}

noncomputable def gen (b : Fin m → F) (c : F) : Poly F m :=
  C c + ∑ i, C (b i) * X i ^ 2

noncomputable def view (F : Type) [Field F] (m : ℕ) :
    Poly F (m+1) →+* Polynomial (Rat F m) :=
  (Polynomial.mapRingHom (algebraMap (Poly F m) (Rat F m))).comp
    (finSuccEquiv F m).toRingHom

theorem view_inj : Function.Injective (view F m) :=
  (Polynomial.map_injective _ (IsFractionRing.injective (Poly F m) (Rat F m))).comp
    (finSuccEquiv F m).injective

theorem view_C (x : F) :
    view F m (C x) = Polynomial.C (algebraMap F (Rat F m) x) := by
  change Polynomial.map (algebraMap (Poly F m) (Rat F m)) (finSuccEquiv F m (C x)) = _
  rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C]
  rfl

theorem view_zero : view F m (X 0) = Polynomial.X := by
  change Polynomial.map (algebraMap (Poly F m) (Rat F m)) (finSuccEquiv F m (X 0)) = _
  rw [finSuccEquiv_X_zero, Polynomial.map_X]

theorem view_succ (i : Fin m) : view F m (X i.succ) =
    Polynomial.C (algebraMap (Poly F m) (Rat F m) (X i)) := by
  change Polynomial.map (algebraMap (Poly F m) (Rat F m)) (finSuccEquiv F m (X i.succ)) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]

theorem view_gen (b : Fin (m+1) → F) (c : F) :
    view F m (gen b c) =
    Polynomial.C (algebraMap F (Rat F m) (b 0)) * Polynomial.X ^ 2 +
      Polynomial.C (algebraMap (Poly F m) (Rat F m) (gen (fun i : Fin m => b i.succ) c)) := by
  have hmap (x : F) :
      algebraMap (Poly F m) (Rat F m) (C x) = algebraMap F (Rat F m) x := rfl
  unfold gen
  rw [Fin.sum_univ_succ]
  simp only [map_add, map_mul, map_pow, map_sum, view_C, hmap, view_zero, view_succ]
  abel

/-- One variable, and one additional constant vector. -/
theorem take_one [Infinite F] [NeZero (2 : F)]
    {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    {w : Fin r → Fin n → F} {b : Fin (m+1) → F} {c : F}
    (rep : Rep a w (gen b c)) :
    ∃ v, Q a v = b 0 ∧ (∀ t, B a (w t) v = 0) ∧
      Rep a (Fin.cons v w) (gen (fun i : Fin m => b i.succ) c) := by
  let A := fun i => algebraMap F (Rat F m) (a i)
  let W := fun t i => algebraMap F (Rat F m) (w t i)
  have : NeZero (2 : Rat F m) :=
    NeZero.nat_of_injective (n := 2) (algebraMap F (Rat F m)).injective
  have hA : ∀ x, Q A x = 0 → x = 0 := anisotropic_fractionRing_mvPolynomial m a ha
  obtain ⟨d,p,hd,hp,ho⟩ := rep
  have hne := (map_ne_zero_iff _ (view_inj (F := F) (m := m))).mpr hd
  have he := congrArg (view F m) hp
  rw [Qmap, map_mul, view_gen, map_pow] at he
  simp only [view_C] at he
  have hor (t : Fin r) := congrArg (view F m) (ho t)
  simp only [Bmap, view_C, map_zero] at hor
  obtain ⟨y,z,hy,hz,hyz,hwy,hwz⟩ :=
    split_two hA W _ _ _ (fun i => view F m (p i)) hne he hor
  have rep0 : Rep a w (C (b 0) : Poly F m) := of_rat y hy hwy
  obtain ⟨v,hv,hvo⟩ := specialize rep0
  let V := fun i => algebraMap F (Rat F m) (v i)
  have hv' : Q A y = Q A V := by
    rw [hy, ← hv, Qmap]
  have hvo' (t : Fin r) : B A (W t) V = 0 := by
    simpa only [A,W,V,Bmap,map_zero] using congrArg (algebraMap F (Rat F m)) (hvo t)
  obtain ⟨z',hz',hvz',hwz'⟩ := move_ortho hA W y z V hv' hyz hwy hwz hvo'
  refine ⟨v, hv, hvo, of_rat z' (hz'.trans hz) ?_⟩
  intro t
  cases t using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hvz'
  | succ j => simpa only [Fin.cons_succ] using hwz' j

/-- The variable count plus the constant term costs that many dimensions
in the orthogonal complement of any fixed frame. -/
theorem rep_bound [Infinite F] [NeZero (2 : F)]
    {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    {w : Fin r → Fin n → F} (hw : Frame a w) {b : Fin m → F} {c : F}
    (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) (hrep : Rep a w (gen b c)) :
    r + (m + 1) ≤ n := by
  induction m generalizing r with
  | zero =>
    have h : Rep a w (C c : Poly F 0) := by simpa [gen] using hrep
    obtain ⟨v, hv, hvo⟩ := specialize h
    exact (hw.insert v (by rw [hv]; exact hc) hvo).bound
  | succ m ih =>
    obtain ⟨v,hv,hvo,hrep'⟩ := take_one ha hrep
    have h' := ih (b := fun i : Fin m => b i.succ) (hw.insert v (by rw [hv]; exact hb 0) hvo)
      (fun i : Fin m => hb i.succ) hrep'
    omega

theorem generic_bound [Infinite F] [NeZero (2 : F)]
    {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    {b : Fin m → F} {c : F} (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (d : Poly F m) (p : Fin n → Poly F m) (hd : d ≠ 0)
    (hp : Q (fun i => C (a i)) p = gen b c * d^2) : m+1 ≤ n := by
  let w : Fin 0 → Fin n → F := Fin.elim0
  have hw : Frame a w := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have rep : Rep a w (gen b c) := ⟨d,p,hd,hp, fun i => Fin.elim0 i⟩
  simpa using rep_bound ha hw hb hc rep

end Kap15.Subform
