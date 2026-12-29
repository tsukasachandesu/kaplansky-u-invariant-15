import H4Work05SpanLevels

/-!
# 6 段の局所化から通常の Gr 上の生成へ

入力は構成済みの各段における零切断・最高 Chern 公式と作用の斉次性。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Product Low H4.LM.Corrected
set_option maxHeartbeats 2000000

variable (c : Op scheme) (i : I) (hi : i.val < 6) (a : Level i.val)

def ZeroSection (i : I) (hi : i.val < 6) (a : Level i.val) : Prop :=
  ∃ back : CH (ambient a.s) 0 →+ CH a.X 0,
    ∀ x, back ((ambient_rank a.s i hi).pull (prime 0 x)) = prime 0 x

def Euler (c : Op scheme) (i : I) (hi : i.val < 6) (a : Level i.val) : Prop :=
  let r := standardChoice (i:=i) a.good
  letI : AlgebraicGeometry.IsNoetherian (Small i a.X) := noeth (𝔸(Fin i.val; a.X) ↘ a.X)
  letI := flat_small (Fin i.val) (a.s.π ≫ structureMap)
  ∀ z : scheme, closedPush r.b 0 ((VectorSpaceStep.small_rank i a.X).pull (a.ρ (prime 0 z))) =
    (ambient_rank a.s i hi).pull (a.ρ (rankSix c (codim i) (prime 0 z)))

def GradedAt (c : Op scheme) (i : I) : Prop :=
  ∀ n v, v ∈ degree scheme 0 n → rankSix c (codim i) v ∈ degree scheme 0 (n + codim i)

/-- 余次元 6,5,…,1 の閉補集合を使う。 -/
def cut (zero : ZeroSection i hi a) (hc : GradedAt c i) (top : Euler c i hi a) :
    Cut a.ρ (step i hi a).X (codim i) (rankSix c (codim i)) := by
  let r := standardChoice (i:=i) a.good
  have : AlgebraicGeometry.IsNoetherian (Small i a.X) := noeth (𝔸(Fin i.val; a.X) ↘ a.X)
  let x := a.s.π ≫ structureMap
  have := flat_small (Fin i.val) x
  have outside (y : ambient a.s) (hy : y ∉ Set.range r.complement.ι) : y ∈ Set.range r.b := by
    rw [Scheme.Opens.range_ι] at hy
    exact not_not.mp hy
  exact bundleCut x (ambient_rank a.s i hi) (VectorSpaceStep.small_rank i a.X)
    r.b r.complement.ι outside zero.choose zero.choose_spec hc top

theorem cut_next (zero : ZeroSection i hi a) (hc : GradedAt c i) (top : Euler c i hi a) :
    (cut c i hi a zero hc top).next = (step i hi a).ρ := rfl

/-- 三つの式は、実際の六段でのみ要求する。 -/
def Formulas (c : Op scheme) : Prop :=
  ∀ (i : I) (hi : i.val < 6),
    ZeroSection i hi (level i.val hi.le) ∧ GradedAt c i ∧ Euler c i hi (level i.val hi.le)

variable {c}

theorem tower (h : Formulas c) (n : ℕ) (hn : n ≤ 6) :
    Frame.Tower (rankSix c) (rankSix c) (level n hn).ρ := by
  induction n with
  | zero =>
    let p : Pull scheme scheme := {
      hom := AddMonoidHom.id _
      inj := fun _ _ e => e
      graded := fun x => x
      onto := fun {d y} hy => ⟨y,hy,rfl⟩ }
    exact Frame.Tower.start p
  | succ n ih =>
    let j : I := ⟨n,by omega⟩
    obtain ⟨zero,hc,top⟩ := h j hn
    have eq := cut_next c j hn (level n (by omega)) zero hc top
    rw [level,← eq]
    exact Frame.Tower.step (ih (by omega)) (codim_pos j) (.inl rfl) (cut c j hn _ zero hc top)

theorem generated (h : Formulas c) (d : ℕ) :
    degree scheme 0 d ≤ words (quotientChern c) d := by
  obtain ⟨e,_,_⟩ := terminal
  exact frame_generation (tower h 6 le_rfl) (e.hom ≫ embed90) d

#print axioms cut
#print axioms generated
end H4.Work.T05
end
