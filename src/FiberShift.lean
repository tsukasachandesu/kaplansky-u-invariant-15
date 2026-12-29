import DoubleTau
import MixedEstimate
import SurfaceData

/-!
# Leading differences on a diagonal of three filtrations

For fixed offsets, the two other powers are powers of their product times
a fixed space. The uniform two-variable estimate therefore suffices.
-/
noncomputable section
namespace Kap15.Hilbert.Fiber
open Filter Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise

theorem delta_eventually {P Q : ℕ → Seq}
    (h : ∀ j, ∀ᶠ n in atTop, P n (n+j) = Q n (n+j)) (d : ℕ) :
    ∀ᶠ n in atTop, delta d (P n) n = delta d (Q n) n := by
  induction d generalizing P Q with
  | zero => simpa using h 0
  | succ d ih =>
    simp only [delta_succ]
    apply ih
    intro j
    filter_upwards [h j, h (j+1)] with n hn hn'
    simp only [diff_apply, Nat.add_assoc, hn, hn']

theorem delta_swap (d e : ℕ) (P : ℕ → Seq) (i j : ℕ) :
    delta d (fun r => delta e (P r) j) i =
      delta e (fun t => delta d (fun r => P r t) i) j := by
  let b : Seq →ₗ[ℤ] ℤ := (LinearMap.proj j).comp (delta e)
  exact delta_commute d b P i

variable {F L E : Type} [Field F] [Field L] [Field E]
  [Algebra F L] [Algebra F E] [Algebra E L] [IsScalarTower F E L]
  {X Y Z U : Submodule F L} {d : ℕ} {A : Submodule F E}

def triple (X Y Z U : Submodule F L) (i j k : ℕ) : ℤ :=
  dim (X^i * (Y^j * (Z^k * U)))

theorem lead_diag (hx : X.FG) (hy : Y.FG) (hu : U.FG) (a : Seq)
    (h : ∀ n : ℕ, Lead d (sectionDim X (Y^n * U)) (a n)) :
    ∀ᶠ n in atTop, delta d (sectionDim X (Y^n * U)) n = a n := by
  obtain ⟨r,hr⟩ := uniform_exists hx hy hu
  obtain ⟨N,hN⟩ := hr.higher (le_max_right (d+1) r)
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  exact (h n).at_range (le_max_left (d+1) r) (fun i hi => hN i hi n hn) n hn

theorem lead_three (hx : X.FG) (hy : Y.FG) (hz : Z.FG) (hu : U.FG)
    (b : Submodule F L → ℤ)
    (h : ∀ V : Submodule F L, V.FG → Lead d (sectionDim X V) (b V)) (j k : ℕ) :
    ∀ᶠ n in atTop, delta d (fun i => triple X Y Z U i (n+j) (n+k)) n =
      b (Y^(n+j) * (Z^(n+k) * U)) := by
  have hw := ((hy.pow j).mul ((hz.pow k).mul hu))
  obtain he := lead_diag hx (hy.mul hz) hw
    (fun n => b ((Y*Z)^n * (Y^j * (Z^k * U))))
    (fun n => h _ (((hy.mul hz).pow n).mul hw))
  filter_upwards [he] with n hn
  have e : Y^(n+j) * (Z^(n+k)*U) = (Y*Z)^n * (Y^j * (Z^k*U)) := by
    rw [_root_.pow_add,_root_.pow_add,mul_pow]
    rw [mul_assoc (Y^n), mul_assoc (Z^n), mul_left_comm (Y^j) (Z^n), mul_assoc]
  unfold triple
  simp only [e]
  exact hn

theorem fiber_deg (hA : A.FG) (h1 : 1 ≤ A) (hg : Generates A)
    (hd : Lead d (growth A) 2)
    (hX : A.map (IsScalarTower.toAlgHom F E L).toLinearMap = X)
    (hy : Y.FG) (hu : U.FG) {e : ℕ} (ht : TailDeg (d+e) (sectionDim (X*Y) U)) :
    TailDeg e (sectionDim (extend E Y) (extend E U)) := by
  apply fiber_degree hd ht (section_poly hy.span hu.span)
    (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
  refine Eventually.of_forall fun n => ?_
  have h := section_lower hA h1 hg ((hy.pow n).mul hu) n
  rw [hX,extend_product,extend_pow] at h
  unfold sectionDim
  rw [mul_pow,mul_assoc]
  exact h

end Kap15.Hilbert.Fiber
end
#print axioms Kap15.Hilbert.Fiber.lead_three
#print axioms Kap15.Hilbert.Fiber.fiber_deg
