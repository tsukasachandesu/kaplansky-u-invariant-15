import H4EulerGraded
import H4EulerDegree
import H4TwoUnit

/-! # B6 の代表元を同じ射影束の切断だけから構成する

超平面を j 回切った後の相対次元を m = r-j とする。
m = 1 では二重の切断と重み 5 の三つの積を使う。
m = 2 は第二 Segre 作用の二乗の v 倍、3 は単位元の二倍、
4 以上は零である。中間の底の任意のサイクルの解消は使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000
local infixr:80 " ≫ₘ " => CategoryStruct.comp


open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]

theorem unit_mem [QuasiCompact p] (qp : QuasiProjective p) (M : Models p) :
    constTerm P (prime 8 (genericPoint P)) ∈ (corrected (chernData M).terms).M 0 := by
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : Etale (baseSource qp).f := inferInstanceAs (Etale (𝟙 P))
  obtain ⟨m,e⟩ := baseSource_unit qp (chernData M).terms
  have h : (corrected (chernData M).terms).gen (baseSource qp) =
      constTerm P (prime 8 (genericPoint P)) := Prod.ext e (Two.terms_etale M _)
  exact h ▸ m

variable (W : Source p) (V : Source (W.f ≫ₘ p)) (l : Line V.Y)
    {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)
    (M : Models p) (N : Models (W.f ≫ₘ p))

def explicitLocalAt (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) (M : Models p)
    (N : Models (W.f ≫ₘ p)) (j : ℕ) : Carrier W.Y := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  exact tau (cap M projections W) (divided (r-j) (fun i => cuts V l (chernData N) (r+i))
    (constTerm W.Y (prime 8 (genericPoint W.Y))))

abbrev explicitLocal (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) (M : Models p)
    (N : Models (W.f ≫ₘ p)) := explicitLocalAt W V l c M N 0

include c

theorem explicit_local_mem_at {j : ℕ} (hj : j ≤ r) :
    explicitLocalAt W V l c M N j ∈ localM W (Corrected.codim V + j + 3) := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have h := divided_mem_at V l c N (r-j) (unit_mem W.qp N)
  rw [fiber_codim W V l c,show -(r : ℤ) + j + 3 = 0 - ↑(r-j : ℕ) + 3 by omega]
  exact tau_local W M N h

theorem explicit_local_mem :
    explicitLocal W V l c M N ∈ localM W (Corrected.codim V + 3) := by
  simpa only [Nat.cast_zero,add_zero] using explicit_local_mem_at W V l c M N (Nat.zero_le r)

theorem explicit_local_at {j : ℕ} (hj : j < r) :
    Work.T06.lift (send V) (Work.T06.act (composite W V) (List.replicate j l)
      (fundamental (chernData M) (composite W V))) =
        timesV W.Y (explicitLocalAt W V l c M N j) := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  rw [← composite_lines W V M N,← cut_unit V l N,
    below_divided V l c N (show r = r-j+j by omega) (by omega),
    commutes_v _ (tau_t _)]
  rfl

theorem explicit_local (hr : 0 < r) :
    Work.T06.lift (send V) (fundamental (chernData M) (composite W V)) =
      timesV W.Y (explicitLocal W V l c M N) :=
  explicit_local_at W V l c M N hr

def explicitLiftAt (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) (M : Models p)
    (N : Models (W.f ≫ₘ p)) (ls : List (Line W.Y)) (j : ℕ) :=
  Work.T06.send (chernData M) W (Work.T06.act W ls (explicitLocalAt W V l c M N j))

abbrev explicitLift (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) (M : Models p)
    (N : Models (W.f ≫ₘ p)) (ls : List (Line W.Y)) := explicitLiftAt W V l c M N ls 0

omit c in
private theorem send_local (ls : List (Line W.Y)) {t : ℤ} {a : Carrier W.Y}
    (h : a ∈ localM W t) :
    Work.T06.send (chernData M) W (Work.T06.act W ls a) ∈
      (corrected (chernData M).terms).M (Corrected.codim W + t + ls.length) := by
  rw [model_data M (models p)]
  exact h ls

theorem explicit_mem_at (ls : List (Line W.Y)) {j : ℕ} (hj : j ≤ r) :
    explicitLiftAt W V l c M N ls j ∈
      (corrected (chernData M).terms).M (Corrected.codim (composite W V) + ↑(ls.length+j : ℕ) + 3) := by
  have e (x y : ℤ) (i j : ℕ) :
      x + y + ↑(i+j : ℕ) + 3 = x + (y + j + 3) + ↑i := by
    rw [Nat.cast_add]
    abel
  rw [codim_comp,e]
  exact send_local W M ls (explicit_local_mem_at W V l c M N hj)

theorem explicit_mem (ls : List (Line W.Y)) : explicitLift W V l c M N ls ∈
    (corrected (chernData M).terms).M (Corrected.codim (composite W V) + ls.length + 3) :=
  by simpa only [Nat.add_zero] using explicit_mem_at W V l c M N ls (Nat.zero_le r)

omit c [IsIntegral P] [Smooth p] in
theorem act_append (ls ts : List (Line W.Y)) (z : Carrier W.Y) :
    Work.T06.act W (ls ++ ts) z = Work.T06.act W ls (Work.T06.act W ts z) := by
  rw [Work.T06.act,List.map_append,List.prod_append]
  rfl

/-- B6 の実際の代表元。底からの線束と相対次元未満の超平面を同時に扱う。 -/
theorem explicit_factor_at {j : ℕ} (hj : j < r) (ls : List (Line W.Y)) :
    let d := Corrected.codim (composite W V) + ↑(ls.length+j : ℕ)
    let y := explicitLiftAt W V l c M N ls j
    y ∈ (corrected (chernData M).terms).M (d+3) ∧
      (raw (chernData M) (composite W V)).act d
        (ls.map (Line.pull V.f) ++ List.replicate j l) = timesV P y := by
  refine ⟨explicit_mem_at W V l c M N ls hj.le,?_⟩
  rw [act_eq,List.length_append,List.length_map,List.length_replicate,if_pos rfl,act_append,
    B.send_pulled_lines (W:=W) (Y:=composite W V) V.f rfl (chernData M) (Work.T03.descend _ V)]
  change Work.T06.send (chernData M) W (Work.T06.act W ls
    (Work.T06.lift (send V) (Work.T06.act (composite W V) (List.replicate j l)
      (fundamental (chernData M) (composite W V))))) = _
  rw [explicit_local_at W V l c M N hj,act_times]
  exact lift_v _ _

theorem explicit_factor (hr : 0 < r) (ls : List (Line W.Y)) :
    let d := Corrected.codim (composite W V) + ls.length
    let y := explicitLift W V l c M N ls
    y ∈ (corrected (chernData M).terms).M (d+3) ∧
      (raw (chernData M) (composite W V)).act d (ls.map (Line.pull V.f)) = timesV P y := by
  simpa only [List.replicate_zero,List.append_nil,Nat.add_zero] using
    explicit_factor_at W V l c M N hr ls

#print axioms unit_mem
#print axioms explicit_local
#check explicit_factor_at
#print axioms explicit_factor_at
#check explicit_factor
#print axioms explicit_factor

end H4.Stacks433.EulerGeometry
end
