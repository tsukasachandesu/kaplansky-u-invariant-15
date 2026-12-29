import TriAction
import StableGamma
import FiberShift

/-! Convert the joint image rank into a mixed Hilbert congruence. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter
open Kap15.Hilbert.Graded (dim)
open scoped TensorProduct Pointwise

variable {F L W : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {X Y Z U : Submodule F L} {a b c : ℕ}
    {f g h : End L (L ⊗[F] W)}

def biValue (a b : ℕ) (p : ℕ → Seq) (n : ℕ) : ℤ :=
  tau b (fun j => tau a (fun i => p (n+i) (n+j)))

theorem layer_rank (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (hx : X.FG) (hy : Y.FG) (hu : U.FG) (i j : ℕ) :
    dim (X^i • Y^j • layer W U) = (finrank F W : ℤ) * dim (X^i * (Y^j * U)) := by
  rw [←layer_action,←layer_action]
  unfold dim
  rw [layer_dim W _ ((hx.pow _).mul ((hy.pow _).mul hu)),Nat.cast_mul]

theorem Contracting.double_rank
    (hf : Contracting X f (layer W U))
    (hg : Contracting Y g ((layer W U).map (f.restrictScalars F)))
    (x : X.FG) (xd : TailDeg (a+1) (growth X))
    (y : Y.FG) (yd : TailDeg (b+1) (growth Y)) (u : U.FG) :
    ∀ᶠ n in atTop, (finrank F W : ℤ) *
      biValue a b (fun i j => dim (X^i * (Y^j * U))) (n+1) =
      2^(a+b+2)*dim (((layer W (X^n * (Y^n * U))).map (f.restrictScalars F)).map
        (g.restrictScalars F)) := by
  have h1 : (1 : Submodule F L).FG := by simpa only [pow_zero] using x.pow 0
  filter_upwards [hf.pair_remaining hg h1 x xd y yd (layer_fg W _ u)] with n hn
  simp only [one_pow,Submodule.one_smul,layer_rank W x y u,tau_scale_left] at hn
  unfold biValue
  rw [hn,show a+b+2=a+1+(b+1) by omega,pow_add (2:ℤ) (a+1) (b+1)]
  simp only [map_action,layer_action,mul_assoc]

theorem Contracting.triple_rank
    (hf : Contracting X f (layer W U))
    (hg : Contracting Y g ((layer W U).map (f.restrictScalars F)))
    (hh : Contracting Z h (((layer W U).map (f.restrictScalars F)).map (g.restrictScalars F)))
    (x : X.FG) (xd : TailDeg (a+1) (growth X))
    (y : Y.FG) (yd : TailDeg (b+1) (growth Y))
    (z : Z.FG) (zd : TailDeg (c+1) (growth Z)) (u : U.FG) :
    ∀ᶠ n in atTop, (finrank F W : ℤ) * triValue a b c (Fiber.triple X Y Z U) (n+1) =
      2^(a+b+c+3)*dim ((((layer W (X^n * (Y^n * (Z^n * U)))).map (f.restrictScalars F)).map
        (g.restrictScalars F)).map (h.restrictScalars F)) := by
  have eq (i j k : ℕ) : dim (X^i • Y^j • Z^k • layer W U) =
      (finrank F W : ℤ) * Fiber.triple X Y Z U i j k := by
    rw [←layer_action W (Z^k)]
    exact layer_rank W x y ((z.pow k).mul u) i j
  filter_upwards [hf.joint hg hh x xd y yd z zd (layer_fg W _ u)] with n hn
  simpa only [triValue,eq,tau_scale_left,layer_action] using hn

#print axioms Contracting.double_rank
#print axioms Contracting.triple_rank
end Kap15.Hilbert
end
