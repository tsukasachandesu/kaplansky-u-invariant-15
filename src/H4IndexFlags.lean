import H4LastIndex
import H4Refined

/-! Construct the numerical data and the final Clifford comparison of Geometry.Flags.
The Chow and Steenrod inputs are kept separate from both index calculations. -/
noncomputable section
namespace Kap15.H4Index.Indices
open H4 H4.Geometry H4.IndexReduction CategoryTheory

variable {F : Type} [Field F] {f : K₀ →+* F} {b : Fin 16 → F}
  [Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)] (d : Indices f b)

theorem qInitial (hist : Reached F f) : 6 ≤ d.q 0 := by
  rw [← d.Kstart,d.start hist]
  exact H4Index.initial f

namespace LastChart
open AlgebraicGeometry CategoryTheory QuadricCycle.Chart
variable {d} (l : d.LastChart) {V : Scheme.{0}} (W : Scheme.{0})
  (v : V ⟶ Spec (CommRingCat.of l.M))

/-- Use the last projective quadric and its structure map for the generic fiber.
The scheme over the same base for OGr(3,9) and its split model are geometric inputs. -/
def pair : Geometry.Pair where
  base := Spec (CommRingCat.of l.M)
  X := projective l.ten
  V := V
  splitV := W
  integral := l.integral
  p := projectBase l.ten
  v := v

/-- The remaining cycle data for the fixed pair. Support may use the actual
auxiliary towers. There is no abstract Clifford proposition or comparison input. -/
structure Cycles where
  a : Geometry.Intersection (pair l W v)
  lift : (pair l W v).G → a.S
  res : (pair l W v).U →+ a.S
  sq : ℕ → a.S → a.S
  compat : ∀ k x, a.red (sq k x) = a.I.sq k (a.red x)
  coeff : (pair l W v).P → ℕ → a.S
  constantTerm : ∀ t, coeff t 0 = lift ((pair l W v).generic t)
  b : (pair l W v).P → ZMod 2
  beta : (pair l W v).P → ZMod 2
  support : Nine.TenData l.nine l.ten → Nine.Auxiliary l.nine l.ten →
    ∀ t, ∃ T : Steenrod.Support, T.b = b t ∧ T.beta = beta t
  formulas : ∀ t, b t = 0 → beta t = 0 →
    ∃ D : Steenrod.SectionData (pair l W v).U a.S, D.res = res ∧ D.sq = sq ∧ D.a = coeff t
  maximal : Submaximal.Test 4 4
  pullback : ∀ t, ∃ T : Finset Steenrod.Index, (∀ p ∈ T, Submaximal.valid 4 p) ∧
    (∀ p ∈ T, p.1 + ∑ j ∈ p.2, j = 6) ∧ maximal.rationalPull T ∧
    a.red (res t) = ∑ p ∈ T, a.I.c ^ p.1 * ∏ j ∈ p.2, a.I.e j

variable {l W v}

def Cycles.last (c : Cycles l W v) : Geometry.Last where
  d := (pair l W v)
  a := c.a
  lift := c.lift
  res := c.res
  sq := c.sq
  compat := c.compat
  coeff := c.coeff
  constantTerm := c.constantTerm
  b := c.b
  beta := c.beta
  cliffordPartner := l.Partner
  support h := by
    obtain ⟨aux⟩ := l.auxiliary h
    exact c.support (l.tenData (by rw [l.partner_iff.mp h]; decide)) aux
  formulas := c.formulas
  maximal := c.maximal
  pullback := c.pullback

theorem Cycles.comparison (c : Cycles l W v) (_ : d.s 3 = 4) (h : d.s 4 < 4) :
    c.last.cliffordPartner := l.comparison h

theorem Cycles.exclude (c : Cycles l W v) (h : d.s 4 < 4) :
    ¬ ∃ x : c.last.d.G, c.last.lift x = c.last.a.e :=
  c.last.exclude (c.comparison d.sThird h)

/-- The classes on the two flags still needed from intersection theory. -/
structure Classes (l : d.LastChart) where
  V : Scheme.{0}
  splitV : Scheme.{0}
  v : V ⟶ Spec (CommRingCat.of l.M)
  cycles : Cycles l splitV v
  rationalE5 : Prop
  special : ℕ → ℕ → Prop
  baseChange : rationalE5 → special 0 5
  restrictLine : ∀ r j, r < 3 → 2 ≤ j → j ≤ 7-r → special r j → special (r+1) j
  maximal : Submaximal.Test 4 (d.s 4)
  rationalPull : ∀ j, 2 ≤ j → j ≤ 5 → special 3 j → maximal.rationalPull {(0,{j})}
  realize : special 3 5 → ∃ x : cycles.last.d.G, cycles.last.lift x = cycles.last.a.e
end LastChart

/-- Every index field and the final comparison are derived from the same two runs. -/
def toFlags (hist : Reached F f) {l : d.LastChart} (a : l.Classes) : Geometry.Flags where
  rationalE5 := a.rationalE5
  K := d.K
  q := d.q
  s := d.s
  initial := d.qInitial hist
  Kstart := d.Kstart
  Kstep := d.Kstep
  qStep := d.qStep
  qDegree := d.qEnd.le
  sStart := d.sStart
  sStep r hr := d.sStep r (by omega)
  special := a.special
  baseChange := a.baseChange
  restrictLine := a.restrictLine
  maximal := a.maximal
  rationalPull := a.rationalPull
  last := a.cycles.last
  comparison := a.cycles.comparison
  realize := a.realize

namespace LastChart
variable {d} (l : d.LastChart) (hist : Reached F f) {s : H4.Split}

/-- Only the geometric part of an extension. The flags, their comparison and
the first two heights are supplied by the integration theorem. -/
structure StepData (A B : Stage s) where
  K : Stage s
  generic : Lazard.base.Graded B
  flag : Lazard.base.Graded K
  integralL : Geometry.IntegralData generic
  integralK : Geometry.IntegralData flag
  classes : A.I → l.Classes
  fourth : d.K 4 = K.height
  coordinates : ∀ h, Geometry.BasisData K (d.toFlags hist (classes h))
  product : Geometry.Product A B K generic

variable {l hist} {A B : Stage s}

def StepData.extension (e : StepData l hist A B) (ha : A.height = d.K 0)
    (hb : B.height = d.K 1) : Geometry.Extension A B where
  K := e.K
  generic := e.generic
  flag := e.flag
  integralL := e.integralL
  integralK := e.integralK
  indices h := d.toFlags hist (e.classes h)
  start _ := ha.symm
  first _ := hb.symm
  fourth _ := e.fourth
  coordinates := e.coordinates
  product := e.product
end LastChart

/-- The 16-variable step agrees with the two heights of Reached.extend. -/
theorem step16 (hist : Reached F f) (hb : Aniso b) :
    Reduction 16 (height f) (height ((algebraMap F (Quad b)).comp f)) := by
  obtain ⟨p⟩ := indices hist hb
  rw [← p.start hist,← p.first hist hb]
  exact p.Kstep 0 (by decide)

#print axioms step16
#print axioms LastChart.Cycles.comparison
#print axioms LastChart.Cycles.exclude
#print axioms toFlags
#print axioms LastChart.StepData.extension
#print axioms brauerFlags
#print axioms sLast
end Kap15.H4Index.Indices
end
