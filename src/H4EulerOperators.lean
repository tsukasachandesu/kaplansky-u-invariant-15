import H4EulerTransfer
import H4A6Intersection

/-!
# A7　全ての相対次元で射影束の補正付き Segre 作用を作る

相対次元 r の射影束を r+i 回切る。一次・二次成分は切断と仮想接束の
補正を含む。補正群での閉性と通常の作用への還元を同時に示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Cotangent
/-- 射影束が源であれば、幾何的整な各ファイバーに点があり、
底の準コンパクト性を全空間から降ろせる。 -/
theorem base_compact {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) [GeometricallyIntegral V.f] : QuasiCompact p := by
  have : CompactSpace V.Y := QuasiCompact.compactSpace_of_compactSpace (V.f ≫ₘ p)
  have : CompactSpace P := Function.Surjective.compactSpace V.f.continuous
    (fun x => ⟨_,Flag.projection V.f x⟩)
  exact quasiCompact_of_compactSpace p

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]
section
variable [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r)

omit [IsIntegral P] [QuasiCompact p] in
theorem H_head {X : Scheme.{0}} (b : AddMonoid.End (CH X 8)) (n : ℕ) (z : Carrier X) :
    ((H b ^ n) z).1 = (b^n) z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact congrArg b ih

def cuts (D : ChernData p) (n : ℕ) : AddMonoid.End (Carrier P) :=
  (Work.T06.send D B).comp ((H (c₁ B 8 l) ^ n).comp
    ((tau (D.cap B)).comp (Work.T06.lift (pullB B 8))))

omit [IsIntegral P] [Smooth p] [QuasiCompact p] in
theorem cuts_shift (D : ChernData p) (n : ℕ) (z : Carrier P) :
    cuts B l D n (timesT z) = timesT (cuts B l D n z) := by
  change Work.T06.lift (properPush B.f (D.descend B) 8)
    ((H (c₁ B 8 l)^n) (tau (D.cap B) (Work.T06.lift (pullB B 8) (timesT z)))) = _
  rw [lift_t,tau_t,H_pow_t,lift_t]
  rfl

omit [IsIntegral P] in
theorem cuts_head (D : ChernData p) (n : ℕ) (x : CH P 8) :
    (cuts B l D n (constTerm P x)).1 = mom B l n x := by
  let z := tau (D.cap B) (Work.T06.lift (pullB B 8) (constTerm P x))
  change send B (((H (c₁ B 8 l))^n) z).1 = _
  rw [H_head]
  rfl

omit [QuasiCompact p] in
include c in
theorem cuts_generator (M : Models p) (W : Source p) (n : ℕ) :
    let D := chernData M
    cuts B l D n ((corrected D.terms).gen W) =
      Work.T06.send D (totalSpace B W) (Work.T06.act (totalSpace B W)
        (List.replicate n (l.pull (Work.T06.square B W).f)) (fundamental D (totalSpace B W))) := by
  have rel := projective_relative M B W l c
  dsimp only
  rw [← basic (chernData M) W]
  unfold cuts
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    transfer_tau B (chernData M) W _ rel,transfer_H,transfer_send,Work.T06.act,
    List.map_replicate,List.prod_replicate]

include c in
theorem cuts_closed (W : Source p) (n : ℕ) :
    let D := chernData (models p)
    cuts B l D n ((corrected D.terms).gen W) ∈
      (corrected D.terms).M (Corrected.codim W + n - r) := by
  dsimp only
  rw [cuts_generator B l c (models p)]
  have g : Corrected.codim W + n - r = Corrected.codim (totalSpace B W) +
      ((List.replicate n (l.pull (Work.T06.square B W).f)).length : ℤ) := by
    rw [Corrected.codim,Corrected.codim,A7.total_dim_of_height B r
      (A4.lift_height B (Fiber.relative_dim B l c)) W,List.length_replicate]
    omega
  rw [g]
  exact A5.smooth_closed _ _

include c in
theorem moment_mod8 (i : ℕ) :
    mod8End (A3.act p 0 (A4.segreSeries B l r) i) = series B l r i := by
  apply DFunLike.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 8 z
  rw [mod8End_reduce,A3.act_reduce,A4.segre_act B l (Fiber.relative_dim B l c),
    A4.moments,A3.hyper_eq]
  rfl

variable (Q : ℕ → AddMonoid.End (CH P 0))

/-- 他の記述の整数作用への移送には、定数成分の同定だけを使う。 -/
def operatorsFor (c : Fiber.Charts p B.f (frames l) r)
    (eq : ∀ i, mod8End (Q i) = series B l r i) :
    Operators (chernData (models p)).terms Q where
  linear i := Work.T06.linear (cuts B l (chernData (models p)) (r+i))
  quadratic i := Work.T06.quadratic (cuts B l (chernData (models p)) (r+i))
  on_gen i _ _ W _ _ := by
    let D := chernData (models p)
    have e := coefficients _ (Q i) (cuts_shift B l D (r+i)) (fun x =>
      (cuts_head B l D (r+i) x).trans (DFunLike.congr_fun (eq i).symm x))
    rw [e]
    have h := cuts_closed B l c W (r+i)
    rw [show Corrected.codim W + ↑(r+i : ℕ) - r = Corrected.codim W + i by omega] at h
    exact h

end

/-- 任意の相対次元で射影束の座標だけから補正付き作用を得る。 -/
def projective_operators (V : Source p) (L : Line V.Y) {n : ℕ}
    (chart : Fiber.Charts p V.f (frames L) n) :
    letI := chart.smooth
    letI := chart.integral
    letI := base_compact V
    letI := H4.Generic.Cycles.Diagonal.noeth p
    Operators (chernData (models p)).terms (A3.act p 0 (A4.segreSeries V L n)) := by
  have := chart.smooth
  have := chart.integral
  have := base_compact V
  have := H4.Generic.Cycles.Diagonal.noeth p
  exact operatorsFor V L _ chart (moment_mod8 V L chart)

#print axioms cuts_generator
#print axioms cuts_closed
#check projective_operators
#print axioms projective_operators
end H4.Stacks433.EulerGeometry
