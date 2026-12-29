import H4TowerEightResidual

/-! # 最終のアフィン二次曲面の例外集合では七本の枠が取れる
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Kap15 Kap15.Subform H4.Work.T09.IndexDegree
open H4.Tower.Cayley
variable [CharZero F]

theorem extra {b : Fin 3 → F} {c : F} (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hd : IsSquare (c * ∏ i, b i)) (x : Fin 3 → F)
    (hx : c + (∑ i, b i * x i ^ 2) = 0) : ¬ Aniso b := by
  let a : Fin 4 → F := Fin.cons c b
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [a] using hc
    | succ i => simpa [a] using hb i
  have sq : IsSquare ((-1:F)^2 * ∏ i, a i) := by
    rw [Fin.prod_univ_succ]
    simpa [a] using hd
  have gr : Gram a (fun i : Fin 3 => Pi.single i.succ 1) (fun i => 1 * b i) := by
    intro i j
    by_cases h : i = j
    · subst j; simp [Subform.B,Pi.single_apply,a]
    · simp [Subform.B,Pi.single_apply,a,h,Ne.symm h]
  intro h
  have w : WittBound (Diag a) 1 := gr.witt_up one_ne_zero (WittBound.of_aniso h) (by decide)
  have h0 : Aniso a := (Cayley.skip (n:=1) ha sq w).2.zero_aniso
  let z : Fin 4 → F := Fin.cons 1 x
  have hz : (∑ i, a i * z i ^ 2) = 0 := by
    rw [Fin.sum_univ_succ]
    simpa [z,a] using hx
  exact one_ne_zero (α:=F) (by simpa [z] using congrFun (h0 z hz) 0)

theorem seven {q : Fin 15 → F} {a : Fin 9 → F} {b : Fin 3 → F}
    (s : SplitsThree (m:=8) q a) (t : SplitsThree (m:=2) a b) (hn : ¬ Aniso b) :
    ∃ u : Fin 7 → Fin 15 → F, LinearIndependent F u ∧ ∀ i j, Subform.B q (u i) (u j) = 0 := by
  obtain ⟨e⟩ := s
  obtain ⟨f⟩ := t
  apply Cayley.get_frame (n:=6)
  intro w
  have h : WittBound (Diag a) 3 := (w.of_isometry e.symm).remove_plane.remove_plane.remove_plane
  have g : WittBound (Diag b) 0 := (h.of_isometry f.symm).remove_plane.remove_plane.remove_plane
  exact hn g.zero_aniso

def HasSeven (q : Fin 15 → F) : Witness F :=
  fun _ _ p => HasFrame (m:=7) q p 7

theorem fiber_support {q : Fin 15 → F} {a : Fin 9 → F} {c : F}
    {u : Fin 6 → Fin 15 → F} (hi : LinearIndependent F u)
    (ho : ∀ i j, Subform.B q (u i) (u j) = 0)
    (s : SplitsThree (m:=8) q a) (ha : ∀ i, a i ≠ 0) (hc : c ≠ 0)
    (hd : IsSquare (-(c * ∏ i, a i))) :
    On (HasSeven q) c a := by
  obtain ⟨b,hb,t⟩ := split_three hi ho s ha
  have sq := signed_three t hd
  refine nine hb t c ?_
  intro E _ p x hx
  let := p.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hsq : IsSquare (p c * ∏ i, p (b i)) := by
    simpa only [map_mul,map_prod] using IsSquare.map p sq
  have hn := extra (b:=fun i => p (b i)) (fun i => (map_ne_zero p).mpr (hb i))
    ((map_ne_zero p).mpr hc) hsq x hx
  exact seven (s.map p) (t.map p) hn

#print axioms extra
#print axioms seven
#print axioms fiber_support
end H4.Tower.Eight
end
