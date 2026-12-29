import H4TowerCayleyDegree
import H4TowerEightThree

/-! # 六本の枠から九変数の残り三変数へ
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

theorem split_if {m k : ℕ} {a : Fin (m+3) → F} (ha : ∀ i, a i ≠ 0)
    (h : ¬ WittBound (Diag a) (k+1)) :
    ∃ b : Fin (m+1) → F, (∀ i, b i ≠ 0) ∧ SplitsOne a b ∧ ¬ WittBound (Diag b) k := by
  let := invertibleOfNonzero (two_ne_zero (α:=F))
  have hn : ¬ Aniso a := by
    intro an
    exact h (fun W _ _ _ g hi hz =>
      (WittBound.of_aniso an W g hi hz).trans (Nat.zero_le _))
  unfold Aniso at hn
  push Not at hn
  obtain ⟨x,hx,ne⟩ := hn
  obtain ⟨b,hb,⟨e⟩⟩ := split_diagonal ha ⟨x,ne,hx⟩
  exact ⟨b,hb,⟨e⟩,fun w => h (w.plane.of_isometry e)⟩

theorem split_three {q : Fin 15 → F} {a : Fin 9 → F}
    {u : Fin 6 → Fin 15 → F} (hi : LinearIndependent F u)
    (ho : ∀ i j, Subform.B q (u i) (u j) = 0)
    (s : SplitsThree (m:=8) q a) (ha : ∀ i, a i ≠ 0) :
    ∃ b : Fin 3 → F, (∀ i, b i ≠ 0) ∧ SplitsThree (m:=2) a b := by
  obtain ⟨e⟩ := s
  have bad : ¬ WittBound (Diag a) 2 := fun w => by
    have := witt_ge hi ho (w.plane.plane.plane.of_isometry e)
    omega
  obtain ⟨a',ha',s',h'⟩ := split_if ha bad
  obtain ⟨a'',ha'',s'',h''⟩ := split_if ha' h'
  have hn : ¬ Aniso a'' := fun an => h'' (WittBound.of_aniso an)
  unfold Aniso at hn
  push Not at hn
  obtain ⟨x,hx,ne⟩ := hn
  let := invertibleOfNonzero (two_ne_zero (α:=F))
  obtain ⟨b,hb,e⟩ := split_diagonal ha'' ⟨x,ne,hx⟩
  exact ⟨b,hb,SplitsThree.of_steps (m:=2) s' s'' e⟩

theorem signed_three {a : Fin 9 → F} {b : Fin 3 → F} {c : F}
    (s : SplitsThree (m:=2) a b) (hd : IsSquare (-(c * ∏ i, a i))) :
    IsSquare (c * ∏ i, b i) := by
  let := invertibleOfNonzero (two_ne_zero (α:=F))
  obtain ⟨e⟩ := s
  let H := QuadraticMap.IsometryEquiv.refl (Kap15.PfTenKNWittSplitting.hyperbolicPlane F)
  let v := (pairIso (prefixPlane (prefixPlane b))).trans
    (((pairIso (prefixPlane b)).prod H).trans (((pairIso b).prod H).prod H))
  obtain ⟨z,hz⟩ := product_isometry (v.trans e.symm)
  rw [pair_product,pair_product,pair_product,neg_neg] at hz
  have hh : (∏ i, b i) = -(z * z * ∏ i, a i) := neg_eq_iff_eq_neg.mp hz
  rw [hh,show c * -(z * z * ∏ i, a i) = z*z * -(c * ∏ i, a i) by ring]
  exact (IsSquare.mul_self _).mul hd

#print axioms split_three
#print axioms signed_three
end H4.Tower.Eight
end
