import H4TowerMiddleTwo

/-! # 最終チャートでの第 2 行の閉点試験

射影二次曲面の関数体を含む共通の拡大体上で、旗からの制限と三双曲対の分裂を同じ射に沿って比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

private theorem choose_point (k : K₀ →+* E) (y : CH (model k) 0)
    (bad : ¬ (8:ℤ) ∣ degreeOn k y) :
    ∃ u : model k, IsClosed ({u} : Set _) ∧ ¬ (8:ℤ) ∣ (residueDegree (Family.proj k) u : ℤ) := by
  by_contra! h
  apply bad
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [degreeOn,cycleDegree_sum]
  apply Finset.dvd_sum
  intro u _
  apply dvd_mul_of_dvd_left
  by_cases hu : 0 < residueDegree (Family.proj k) u
  · exact h u ((residueDegree_pos_iff_closed _ _).mp hu)
  rw [Nat.eq_zero_of_not_pos hu,Nat.cast_zero]
  exact dvd_zero _

private theorem extract_along {k : K₀ →+* E} (g : F →+* E) (eq : g.comp f = k)
    {a : Fin 9 → E} (h : SplitsThree (m:=8) (Kap15.coeff k) a) (x : CH (model f) 0) :
    ∃ y : CH (model k) 0, 4 * Rational.measure f 2 x = degreeOn k y := by
  subst k
  rw [← measure_map f g 2 x]
  exact extract_two _ h _

open H4Index
variable {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] (d : Indices f t)
  (j : d.E →+* E) (g : d.L →+* E)
  (square : ∀ a : F, g (d.g (algebraMap F (Quad t) a)) = j (d.u a))

private theorem halve {a b : ℤ} (e : 4 * a = b) (h : (8:ℤ) ∣ b) : (2:ℤ) ∣ a := by omega

private theorem mod_four {n : ℕ} (h : (4:ℤ) ∣ (n:ℤ)) (hn : ¬ (8:ℤ) ∣ (n:ℤ)) :
    n % 8 = 4 := by omega

include g square

theorem last_extract (x : CH (model (onFlag d)) 0) :
    ∃ y : CH (model (j.comp (d.u.comp f))) 0,
      4 * Rational.measure (onFlag d) 2 x = degreeOn (j.comp (d.u.comp f)) y := by
  have eq : g.comp (onFlag d) = j.comp (d.u.comp f) := by
    ext z
    exact square (f z)
  have := charZero_stage f
  have := d.qRun.path.neTwo
  exact extract_along (onFlag d) g eq (d.split.map j) x

theorem last_even (hist : Reached F f)
    (eight : ∀ z : CH (model (j.comp (d.u.comp f))) 0, (8:ℤ) ∣ degreeOn (j.comp (d.u.comp f)) z)
    (x : CH (model (onFlag d)) 0) :
    (2:ℤ) ∣ (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x) := by
  rw [flag_row_two f hist d.kRun.path x]
  obtain ⟨y,hy⟩ := last_extract d j g square x
  exact halve hy (eight y)

theorem last_bad_point (hist : Reached F f) (x : CH (model (onFlag d)) 0)
    (bad : ¬ (2:ℤ) ∣ (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x)) :
    d.s 4 = 3 ∧ ∃ u : model (j.comp (d.u.comp f)), IsClosed ({u} : Set _) ∧
      ¬ (8:ℤ) ∣ (residueDegree (Family.proj (j.comp (d.u.comp f))) u : ℤ) := by
  refine ⟨(last_obstruction d hist x bad).1, ?_⟩
  obtain ⟨y,hy⟩ := last_extract d j g square x
  apply choose_point (j.comp (d.u.comp f)) y
  intro he
  apply bad
  exact (flag_row_two f hist d.kRun.path x).mpr (halve hy he)

/- 共通体そのものに反例を移すと、剰余次数は 8 を法としてちょうど 4。 -/
omit g square in
theorem last_four_mod_eight (hist : Reached F f) (x : CH (model (onFlag d)) 0)
    (bad : ¬ (2:ℤ) ∣ (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x)) :
    d.s 4 = 3 ∧ ∃ u : model (d.v.comp (d.u.comp f)), IsClosed ({u} : Set _) ∧
      residueDegree (Family.proj (d.v.comp (d.u.comp f))) u % 8 = 4 := by
  obtain ⟨hs,u,hu,h8⟩ := last_bad_point d d.v d.j d.square hist x bad
  refine ⟨hs,u,hu,?_⟩
  have idx := d.sRun.finish.bound
  rw [show [16,14,12,10].length = 4 by rfl,hs] at idx
  let k := d.v.comp (d.u.comp f)
  have h4 : (4:ℤ) ∣ degreeOn k (prime 0 u) := IndexDegree.model_degree k _ idx _
  rw [prime_degree] at h4
  exact mod_four h4 h8

#check last_four_mod_eight
#print axioms last_four_mod_eight

#check last_extract
#check last_even
#check last_bad_point
#print axioms last_extract
#print axioms last_even
#print axioms last_bad_point
end H4.Stacks433.EightNine
end
