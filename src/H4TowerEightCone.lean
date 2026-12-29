import H4AffineIsometry
import ConeChart
import CutRows

/-! # 標準チャートの斉次関係を等長写像で移す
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

open Kap15 Kap15.Moving Kap15.Moving.Cone MvPolynomial Kap15.Hilbert
variable [CharZero F] {n : ℕ} {a b : Fin n → F}

theorem cone_substitute (e : (Diag a).IsometryEquiv (Diag b)) :
    Pencil.variableEquiv e.toLinearEquiv (Cone.quad b) = Cone.quad a := by
  change Pencil.substitute _ (Cone.quad b) = _
  apply MvPolynomial.funext
  intro x
  rw [Pencil.substitute_eval,← aeval_eq_eval,← aeval_eq_eval,Cone.quad_eval,Cone.quad_eval]
  exact e.map_app x

/-- 斉次式の一つの次数での消滅は、標準チャートで忠実に検出できる。
    逆の座標変換で円錐の関係式だけを戻す。 -/
theorem cone_change {m : ℕ} {a b : Fin (m+3) → F}
    [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand a + 0*r)]
    [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand b + 0*r)]
    (ha : Aniso a) (hb : Aniso b) (e : (Diag a).IsometryEquiv (Diag b)) :
    ∃ y : Fin (m+3) → Chart a, diagonal b (Chart a) y = 0 ∧
      ∀ {d : ℕ} {p : MvPolynomial (Fin (m+3)) F}, p.IsHomogeneous d →
        aeval (standard b) p ≠ 0 → aeval y p ≠ 0 := by
  let σ := Pencil.variableEquiv e.toLinearEquiv
  let u := fun i => e (Pi.single i 1)
  let y := vec u (standard a)
  have rel (p : MvPolynomial (Fin (m+3)) F) :
      aeval (standard a) (σ p) = aeval y p := by
    change aeval (standard a) (aeval (vec u X) p) = _
    rw [comp_aeval_apply]
    congr 2
    change (aeval (R:=F) (standard a)) ∘ vec u X = _
    rw [vec_map,show aeval (R:=F) (standard a) ∘ (X : Fin (m+3) → MvPolynomial _ F)
        = standard a by funext i; exact aeval_X _ i]
  have he : σ (Cone.quad b) = Cone.quad a := cone_substitute e
  refine ⟨y,?_,?_⟩
  · rw [← Cone.quad_eval,← rel,he,Cone.quad_eval]
    exact standard_null ha
  intro d p hp hn hz
  let q := quot (Cone.quad a)
  have mem : q (σ p) ∈ Dilation.layer F (root a) d := by
    refine layer_map (f:=q.comp σ.toAlgHom) ?_ (homogeneous_layer hp)
    intro i
    change q (aeval (vec u X) (X i)) ∈ _
    rw [aeval_X]
    have h : q (vec u X i) = vec u (root a) i := congrFun (vec_map u q X) i
    rw [h]
    exact vec_mem u (root a) i
  have z : chartEval ha (q (σ p)) = 0 := by
    change Cone.desc _ _ (quot _ _) = _
    rw [desc_quot,rel,hz]
  have dvd := (Cone.eq_zero _ _).mp (chart_faithful ha mem z)
  rw [← he] at dvd
  have k := map_dvd σ.symm dvd
  rw [AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply] at k
  apply hn
  exact (zero_dvd_iff.mp (by
    have h := map_dvd (aeval (R:=F) (standard b)) k
    rw [Cone.quad_eval,standard_null hb] at h
    exact h))

#print axioms cone_substitute
#print axioms cone_change
end H4.Tower.Eight
end
