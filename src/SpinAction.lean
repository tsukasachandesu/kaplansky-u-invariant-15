import TangentPair
import CliffordPolar

/-! The two images have degree one operators indexed by pairs of
constant vectors. They switch the images and anticommute on orthogonal pairs. -/

namespace Kap15.Hilbert
open Module Spin
open scoped Pointwise TensorProduct
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] {b : Fin 16 → F} {c : F}
    {P Q : Fin 16 → End F W}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem spin_action (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hp : ∀ i, P i * Q i = algebraMap F (End F W) (c*b i))
    (hq : ∀ i, Q i * P i = algebraMap F (End F W) (c*b i))
    (hp' : ∀ i j, i ≠ j → P i * Q j + P j * Q i = 0)
    (hq' : ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0)
    (x : Fin 16 → L) (U : Submodule F L) :
    ∃ (B : (Fin 16 → F) →ₗ[F] (Fin 16 → F) →ₗ[F] F) (g : (Fin 16 → F) →ₗ[F] L)
      (C : (Fin 16 → F) → (Fin 16 → F) → Bool → End L (L ⊗[F] W)),
    (∀ v w, B v w = B w v) ∧ (∀ v, (∀ w, B v w = 0) → v = 0) ∧
    g.range = Submodule.span F (Set.range x) ∧ PairAction B g C (imageLayer P Q x U) := by
  let a := fun i => c*b i
  let V := Submodule.span F (Set.range x)
  let B := form a
  let g := evalAt a x
  let A (s : Bool) := if s then P else Q
  let C v w s := differential (A (!s)) (tangent g v w)
  have ha (i) : a i ≠ 0 := mul_ne_zero hc (hb i)
  have hg : g.range = V := evalAt_range ha x
  have diag (s : Bool) : ∀ i, A s i * A (!s) i = algebraMap F (End F W) (c*b i) := by
    cases s
    · exact hq
    · exact hp
  have anti (s : Bool) : ∀ i j, i ≠ j → A s i * A (!s) j + A s j * A (!s) i = 0 := by
    cases s
    · exact hq'
    · exact hp'
  refine ⟨B,g,C,form_symm _,form_nd ha,hg,?_⟩
  constructor
  · intro v w s n z hz
    have hy (i) : tangent g v w i ∈ V := hg ▸ tangent_mem g v w i
    have hvw : (∑ i, algebraMap F L (b i) * x i * tangent g v w i) = 0 :=
      tangent_x hc b x v w
    have h := diff_orth (diag (!s)) (anti (!s)) hvw
    rw [Bool.not_not] at h
    change differential (A (!s)) (tangent g v w) z ∈
      (layer W (V^(n+1)*U)).map ((differential (A (!s)) x).restrictScalars F)
    rw [pow_succ',mul_assoc]
    change z ∈ (layer W (V^n*U)).map ((differential (A s) x).restrictScalars F) at hz
    exact diff_moves_image (V := V) (U := V^n*U) (p := A (!s)) (q := A s)
      (x := x) (y := tangent g v w) (w := z) hy h hz
  · intro v w s z
    unfold C
    rw [Bool.not_not]
    have h := diff_norm (diag s) (anti s) (tangent g v w)
    rw [tangent_self] at h
    exact DFunLike.congr_fun h z
  · intro v w r t hvr hvt hwr hwt s z
    unfold C
    rw [Bool.not_not]
    have h := diff_orth (diag s) (anti s)
      (tangent_orth hc b g v w r t hvr hvt hwr hwt)
    exact DFunLike.congr_fun h z

end Kap15.Hilbert
