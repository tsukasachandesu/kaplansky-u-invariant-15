import DoubleFlag
import DivisionStep9
import CurveSpringer

/-!
# Isotropic subspaces over the four-step flag

There are three hyperbolic planes over an auxiliary field. The remaining
nine-dimensional form starts the last ten-variable chart with division
even Clifford algebra. Base change of a totally isotropic subspace and
the nine-dimensional division step give the desired bound.
-/

namespace Kap15
open QuadraticMap Module PfTenKNWittBaseChange
open scoped TensorProduct
variable {F K L V V' : Type} [Field F] [Field K] [Field L]
  [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] {k n : ℕ}

def WittBound (q : QuadraticForm F V) (k : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W] (f : W →ₗ[F] V),
    Function.Injective f → (∀ w, q (f w) = 0) → finrank F W ≤ k

namespace WittBound
variable {q : QuadraticForm F V} {r : QuadraticForm F V'}

theorem of_aniso {a : Fin n → F} (ha : Aniso a) : WittBound (Diag a) 0 := by
  intro W _ _ _ f hf hz
  have hw : ∀ w, f w = 0 := by
    intro w
    apply ha
    simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,_root_.sq] using hz w
  let : Subsingleton W := ⟨fun x y => hf ((hw x).trans (hw y).symm)⟩
  exact le_of_eq (finrank_eq_zero_of_subsingleton _ _)

theorem of_isometry (h : WittBound r k) (e : q.IsometryEquiv r) : WittBound q k := by
  intro W _ _ _ f hf hz
  exact h W (e.toLinearEquiv.toLinearMap.comp f) (e.injective.comp hf) fun w =>
    (e.map_app (f w)).trans (hz w)

theorem plane (h : WittBound q k) : WittBound (addPlane q) (k+1) := by
  intro W _ _ _ f hf hz
  let v := (LinearMap.fst F V (F × F)).comp f
  let x := (LinearMap.fst F F F).comp ((LinearMap.snd F V (F × F)).comp f)
  let y := (LinearMap.snd F F F).comp ((LinearMap.snd F V (F × F)).comp f)
  have eq (w) : q (v w) + x w * y w = 0 := hz w
  have aux (t : W →ₗ[F] F) (ht : ∀ w, t w = 0 → q (v w) = 0)
      (hi : ∀ w, t w = 0 → v w = 0 → w = 0) : finrank F W ≤ k+1 := by
    have inj : Function.Injective (v.domRestrict t.ker) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      exact Subtype.ext (hi w w.property hw)
    have hk := h _ _ inj (fun w => ht w w.property)
    have hr : finrank F (LinearMap.range t) ≤ 1 := by
      simpa using (LinearMap.range t).finrank_le
    have hs := t.finrank_range_add_finrank_ker
    omega
  by_cases ex : ∃ u, x u ≠ 0
  · obtain ⟨u,hu⟩ := ex
    refine aux x (fun w hw => by simpa [hw] using eq w) ?_
    intro w hw hv
    have he := eq (u+w)
    rw [map_add v,map_add x,map_add y,hv,hw,add_zero,add_zero,mul_add,← add_assoc,eq,zero_add] at he
    exact hf ((show f w = 0 from Prod.ext hv (Prod.ext hw ((mul_eq_zero.mp he).resolve_left hu))).trans
      (map_zero f).symm)
  · push Not at ex
    refine aux y (fun w hw => by simpa [hw] using eq w) ?_
    intro w hw hv
    exact hf ((show f w = 0 from Prod.ext hv (Prod.ext (ex w) hw)).trans (map_zero f).symm)

/-- A bound over any extension suffices over the ground field. -/
theorem of_map [NeZero (2 : F)] {a : Fin n → F} (j : F →+* K)
    (h : WittBound (Diag (fun i => j (a i))) k) : WittBound (Diag a) k := by
  let : Algebra F K := j.toAlgebra
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  have h' : WittBound (QuadraticForm.baseChange K (Diag a)) k := h.of_isometry (baseChangeDiagonal (E := K) a)
  intro W _ _ _ f hf hz
  have hb : Function.Injective (f.baseChange K) := by
    obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    have he : (g.baseChange K).comp (f.baseChange K) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (g := g.baseChange K) (fun x => DFunLike.congr_fun he x)
  have he : (QuadraticForm.baseChange K (Diag a)).comp (f.baseChange K) = 0 := by
    apply baseChange_ext
    intro w
    simp [hz]
  have hr := h' _ (f.baseChange K) hb (fun x =>
    congrArg (fun g : QuadraticForm K (K ⊗[F] W) => g x) he)
  rwa [Module.finrank_baseChange] at hr

end WittBound

theorem SplitsThree.witt {a : Fin (n+7) → F} {c : Fin (n+1) → F}
    (h : SplitsThree (m := n) a c) (hc : Aniso c) : WittBound (Diag a) 3 := by
  obtain ⟨e⟩ := h
  exact (WittBound.of_aniso hc).plane.plane.plane.of_isometry e

theorem ChartPath.nine [CharZero F] {p : F →+* K} {c : Fin 9 → F}
    (path : ChartPath F K p [10]) (hc : ∀ i, c i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 4) c)) :
    Aniso (fun i => p (c i)) := by
  cases path with
  | cons b hb rest =>
    cases rest with
    | nil => exact Hilbert.Nine.division_step hc hb hd

theorem RestrictionNine.witt [CharZero F] {a : Fin 15 → F} {p : F →+* K}
    (h : RestrictionNine a p) : WittBound (Diag (fun i => p (a i))) 3 := by
  obtain ⟨E,T,_,_,u,v,j,c,path,last,_,hc,hd,_,hs⟩ := h
  let : CharZero E := ⟨fun i l he => Nat.cast_injective (R := F) (u.injective
    ((map_natCast u i).trans (he.trans (map_natCast u l).symm)))⟩
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) p.injective
  exact WittBound.of_map j (hs.witt (last.nine hc hd))

theorem four_flag_witt [CharZero F] {a : Fin 15 → F} {p : F →+* K}
    (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) (path : ChartPath F K p [16,14,12,10]) :
    WittBound (Diag (fun i => p (a i))) 3 :=
  (restriction_nine ha hi path).witt

#print axioms Hilbert.Nine.division_step
#print axioms four_flag_witt
end Kap15

