import H4TowerCayleyDegree
import H4TowerOddCompare

/-! # 三つの双曲平面を戻して元の十五変数と十六変数を扱う
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Kap15 Kap15.Nine QuadraticMap PfTenKNWittSplitting PfTenKNEvenCliffordBaseChange
open H4.Generic.Cycles
variable {a : Fin 9 → F} {b : Fin 10 → F} {q : Fin 15 → F} {s : Fin 16 → F}

def extend_plane {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (f : q.Isometry r) :
    (addPlane q).Isometry (addPlane r) := by
  refine ⟨f.toLinearMap.prodMap LinearMap.id, ?_⟩
  intro x
  exact congrArg (· + Kap15.PfTenKNWittSplitting.hyperbolicPlane F x.2) (f.map_app x.1)

theorem embed16 (sq : SplitsThree (m := 8) q a) (ss : SplitsThree (m := 9) s b)
    (e : (Diag a).Isometry (Diag b)) : Nonempty ((Diag q).Isometry (Diag s)) := by
  obtain ⟨u⟩ := sq
  obtain ⟨v⟩ := ss
  let w := extend_plane (extend_plane (extend_plane e))
  refine ⟨v.symm.toLinearEquiv.toLinearMap.comp (w.toLinearMap.comp u.toLinearEquiv.toLinearMap), ?_⟩
  intro x
  exact (v.symm.map_app _).trans ((w.map_app _).trans (u.map_app x))

theorem signed16 [NeZero (2 : F)] (ss : SplitsThree (m := 9) s b)
    (hd : IsSquare (-(∏ i, b i))) : IsSquare ((-1:F)^8 * ∏ i, s i) := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨u⟩ := ss
  let H := QuadraticMap.IsometryEquiv.refl (Kap15.PfTenKNWittSplitting.hyperbolicPlane F)
  let v := (pairIso (prefixPlane (prefixPlane b))).trans
    (((pairIso (prefixPlane b)).prod H).trans (((pairIso b).prod H).prod H))
  obtain ⟨z,hz⟩ := product_isometry (u.trans v.symm)
  rw [hz,pair_product,pair_product,pair_product,neg_neg,show (-1:F)^8 = 1 by norm_num,one_mul]
  exact (IsSquare.mul_self _).mul hd

theorem index_nine [NeZero (2 : F)] (ha : ∀ i, a i ≠ 0) (h : NoZeroDivisors (NineAlg a)) :
    IndexBound F 4 (NineAlg a) := by
  obtain ⟨hf,hr,_⟩ := Index.cliffordEven_finrank_and_center (n := 4) a ha
  have : Nontrivial (NineAlg a) := Module.nontrivial_of_finrank_pos (R := F) (by rw [hr]; decide)
  exact .division (le_refl 4) hr

theorem index_fifteen [NeZero (2 : F)] (sq : SplitsThree (m := 8) q a)
    (ha : ∀ i, a i ≠ 0) (h : NoZeroDivisors (NineAlg a)) :
    IndexBound F 4 (EvenAlg q) := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := sq
  exact .equiv ((evenEquivOfIsometry e).trans (diagonalThreePlanes (m := 8) _ (ha 0)))
    (.matrix (.matrix (.matrix (index_nine ha h))))

theorem sixteen [CharZero F] [Algebra F E] [Algebra F L]
    (hq : ∀ i, q i ≠ 0) (hs : ∀ i, s i ≠ 0) (ha : ∀ i, a i ≠ 0)
    (sq : SplitsThree (m := 8) q a) (ss : SplitsThree (m := 9) s b)
    (hd : IsSquare (-(∏ i, b i))) (h : NoZeroDivisors (NineAlg a))
    (e : (Diag a).Isometry (Diag b))
    (p : FieldOf F 16 →ₐ[F] L) (j : E →ₐ[F] L) (htr : Algebra.trdeg F E ≤ 6)
    {u : Fin 6 → Fin 16 → E} (hi : LinearIndependent E u)
    (ho : ∀ i k, Subform.B (algebraMap F E ∘ s) (u i) (u k) = 0)
    {x : Fin 16 → E} (hx : x ≠ 0) (hz : Diag (algebraMap F E ∘ s) x = 0)
    (hp : ∀ i, Subform.B (algebraMap F L ∘ s)
       (move (algebraMap F L ∘ s) (p ∘ parameter F 16) (j ∘ x)) (j ∘ u i) = 0) :
    16 ∣ fieldDegree p.toRingHom := by
  let t := algebraMap F (FieldOf F 16)
  obtain ⟨w⟩ := embed16 sq ss e
  have bound := index_fifteen (sq.map t) (fun i => (map_ne_zero t).mpr (ha i)) (keep 16 ha h)
  exact generic_degree (n := 6) hq bound hs (signed16 ss hd) w p j (by simpa) hi ho hx hz hp

#print axioms embed16
#print axioms signed16
#print axioms index_fifteen
#print axioms sixteen
end H4.Tower.Cayley
end
