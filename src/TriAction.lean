import ActionExact

/-! Joint ranks for three commuting differential systems. -/
noncomputable section
namespace Kap15.Hilbert
open Kap15.Hilbert.Graded Filter
open scoped Pointwise

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M] {X Y Z : Submodule F L} {U : Submodule F M}
    {a b c : ℕ} {f g h : M →ₗ[L] M}

theorem Contracting.tri (hx : Contracting X f U)
    (x : X.FG) (xd : TailDeg (a+1) (growth X)) (y : Y.FG) (z : Z.FG) (u : U.FG)
    (j k : ℕ) :
    ∀ᶠ n in atTop, tau a (fun i => dim (X^(n+1+i) • Y^(n+j) • Z^(n+k) • U)) =
      2^(a+1)*dim (X^n • Y^(n+j) • Z^(n+k) • U.map (f.restrictScalars F)) := by
  have he := (hx.stretch (Y^j * Z^k)).diagonal x xd (y.mul z)
    (finite_action ((y.pow j).mul (z.pow k)) u)
  have eq (n : ℕ) (T : Submodule F M) :
      (Y*Z)^n • (Y^j * Z^k) • T = Y^(n+j) • Z^(n+k) • T := by
    rw [mul_pow,pow_add,pow_add,mul_action,mul_action,mul_action,mul_action,act_comm (Z^n) (Y^j)]
  filter_upwards [he] with n hn
  simpa only [map_action,eq] using hn

def triValue (a b c : ℕ) (p : ℕ → ℕ → Seq) (n : ℕ) : ℤ :=
  tau c (fun k => tau b (fun j => tau a (fun i => p (n+i) (n+j) (n+k))))

theorem Contracting.pair_remaining (hy : Contracting Y g U)
    (hz : Contracting Z h (U.map (g.restrictScalars F)))
    (x : X.FG) (y : Y.FG) (yd : TailDeg (b+1) (growth Y)) (z : Z.FG)
    (zd : TailDeg (c+1) (growth Z)) (u : U.FG) :
    ∀ᶠ n in atTop,
      tau c (fun k => tau b (fun j => dim (X^n • Y^(n+1+j) • Z^(n+1+k) • U))) =
        2^(b+1)*(2^(c+1)*dim (X^n • Y^n • Z^n •
          (U.map (g.restrictScalars F)).map (h.restrictScalars F))) := by
  have he (k : ℕ) : ∀ᶠ n in atTop,
      tau b (fun j => dim (X^n • Y^(n+1+j) • Z^(n+1+k) • U)) =
        2^(b+1)*dim (Z^(n+1+k) • X^n • Y^n • U.map (g.restrictScalars F)) := by
    filter_upwards [hy.tri y yd x z u 0 (1+k)] with n hn
    simp only [Nat.add_zero,←Nat.add_assoc n 1 k] at hn
    conv_rhs at hn =>
      rw [act_comm (Y^n) (X^n),act_comm (Y^n) (Z^(n+1+k)),act_comm (X^n) (Z^(n+1+k))]
    refine Eq.trans ?_ hn
    congr 1
    exact funext fun j => congrArg dim (act_comm _ _ _)
  have he' := tau_lift (d := c)
    (p := fun n k => tau b (fun j => dim (X^n • Y^(n+1+j) • Z^(n+1+k) • U)))
    (r := fun n k => dim (Z^(n+1+k) • X^n • Y^n • U.map (g.restrictScalars F)))
    (c := 2^(b+1)) he
  filter_upwards [he',hz.tri z zd x y (u.map _) 0 0] with n hn hm
  simp only [Nat.add_zero] at hm
  rw [act_comm (Z^n) (X^n),act_comm (Z^n) (Y^n)] at hm
  exact hn.trans (congrArg (fun t => (2:ℤ)^(b+1)*t) hm)

theorem Contracting.joint (hx : Contracting X f U)
    (hy : Contracting Y g (U.map (f.restrictScalars F)))
    (hz : Contracting Z h ((U.map (f.restrictScalars F)).map (g.restrictScalars F)))
    (x : X.FG) (xd : TailDeg (a+1) (growth X))
    (y : Y.FG) (yd : TailDeg (b+1) (growth Y))
    (z : Z.FG) (zd : TailDeg (c+1) (growth Z)) (u : U.FG) :
    ∀ᶠ n in atTop, triValue a b c (fun i j k => dim (X^i • Y^j • Z^k • U)) (n+1) =
      2^(a+b+c+3)*dim ((((X^n • Y^n • Z^n • U).map (f.restrictScalars F)).map
        (g.restrictScalars F)).map (h.restrictScalars F)) := by
  have he (k : ℕ) : ∀ᶠ n in atTop,
      tau b (fun j => tau a (fun i => dim (X^(n+1+i) • Y^(n+1+j) • Z^(n+1+k) • U))) =
        2^(a+1)*tau b (fun j => dim (X^n • Y^(n+1+j) • Z^(n+1+k) • U.map (f.restrictScalars F))) := by
    apply tau_lift (p := fun n j => tau a (fun i => dim (X^(n+1+i) • Y^(n+1+j) • Z^(n+1+k) • U)))
      (r := fun n j => dim (X^n • Y^(n+1+j) • Z^(n+1+k) • U.map (f.restrictScalars F)))
    intro j
    simpa only [←Nat.add_assoc] using hx.tri x xd y z u (1+j) (1+k)
  have hh := tau_lift (d := c)
    (p := fun n k => tau b (fun j => tau a (fun i =>
      dim (X^(n+1+i) • Y^(n+1+j) • Z^(n+1+k) • U))))
    (r := fun n k => tau b (fun j =>
      dim (X^n • Y^(n+1+j) • Z^(n+1+k) • U.map (f.restrictScalars F))))
    (c := 2^(a+1)) he
  filter_upwards [hh,hy.pair_remaining hz x y yd z zd (u.map _)] with n hn hm
  unfold triValue
  rw [hn,hm,show a+b+c+3=a+1+(b+1+(c+1)) by omega,pow_add (2:ℤ) (a+1) (b+1+(c+1)),pow_add (2:ℤ) (b+1) (c+1)]
  simp only [map_action,mul_assoc]

#print axioms Contracting.joint
end Kap15.Hilbert
end
