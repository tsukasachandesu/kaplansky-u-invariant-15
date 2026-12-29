import H4TowerDeltaAim
import H4TowerDeltaMoving

/-! # 指定点を反対側の軸に送る四双曲面の座標 -/
noncomputable section
open Kap15 H4.Stacks433.TowerDelta
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
open QuadraticMap

abbrev Axis := Fin 4 ⊕ Fin 4 ⊕ Fin 8
abbrev ax (i : Fin 4) : Axis := .inl i
abbrev ay (i : Fin 4) : Axis := .inr (.inl i)
abbrev az (i : Fin 8) : Axis := .inr (.inr i)

def put {A : Type} (x y : Fin 4 → A) (z : Fin 8 → A) : Axis → A :=
  Sum.elim x (Sum.elim y z)

def quad (d : Fin 8 → R) (a : Axis → R) :=
  (∑ j, a (ax j) * a (ay j)) + ∑ j, d j * a (az j) ^ 2

theorem quad_map (u : R →+* S) (d : Fin 8 → R) (a : Axis → R) :
    u (quad d a) = quad (u ∘ d) (u ∘ a) := by simp [quad]

def pack (k : Type) [Field k] : (Axis → k) ≃ₗ[k] Graph.Space k where
  toFun v := Graph.pack (v ∘ ax) (v ∘ ay) (v ∘ az)
  invFun v := put ![v.1.1.1.2.1,v.1.1.2.1,v.1.2.1,v.2.1]
    ![v.1.1.1.2.2,v.1.1.2.2,v.1.2.2,v.2.2] v.1.1.1.1
  left_inv v := by
    funext j
    rcases j with i|i|l
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev four (d : Fin 8 → k) := addPlane (addPlane (addPlane (addPlane (Diag d))))

theorem pack_quad (d : Fin 8 → k) (v : Axis → k) : four d (pack k v) = quad d v := by
  change ((((Diag d (v ∘ az) + v (ax 0) * v (ay 0)) + v (ax 1) * v (ay 1)) +
    v (ax 2) * v (ay 2)) + v (ax 3) * v (ay 3)) = _
  simp only [quad,Diag,weightedSumSquares_apply,smul_eq_mul,Function.comp_apply,
    Fin.sum_univ_four,pow_two]
  ring

def pole (k : Type) [Field k] : Axis → k := Pi.single (ay 0) 1

theorem aim [CharZero k] (s : Fin 16 → k) (hs : ∀ j, s j ≠ 0) (d : Fin 8 → k)
    (e : (Diag s).IsometryEquiv (four d)) (v : Fin 16 → k) (hv : v ≠ 0)
    (h : Diag s v = 0) :
    ∃ A : (Fin 16 → k) ≃ₗ[k] (Axis → k), A v = pole k ∧ ∀ x, quad d (A x) = Diag s x := by
  let : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  let U := e.toLinearEquiv.trans (pack k).symm
  have q (w) : quad d (U w) = Diag s w := by
    rw [← pack_quad,show pack k (U w) = e w from (pack k).apply_symm_apply _]
    exact e.map_app w
  have ne : U.symm (pole k) ≠ 0 := by
    rw [map_ne_zero_iff _ U.symm.injective]
    intro he
    simpa [pole] using congrFun he (ay 0)
  have hz : Diag s (U.symm (pole k)) = 0 := by
    rw [← q,U.apply_symm_apply]
    simp [quad,pole,ax,ay,az,Pi.single_apply]
  obtain ⟨T,hT,et⟩ := aim_isotropic (diagonal_nondegenerate s hs) hv ne h hz
  exact ⟨T.trans U,by rw [LinearEquiv.trans_apply,et,U.apply_symm_apply],
    fun x => (q (T x)).trans (hT x)⟩

#print axioms aim
end H4.Stacks433.Eq10
end
