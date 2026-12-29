import H4A5Normal
import H4A5Inverse

/-! # A5　法束の比較を射影束上の超平面の冪の等式に帰着する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

/-- 源の射影束で、相対次元に j を加えた回数だけ超平面を作用させて戻す。 -/
def sourceMoment (W : Source p) : ℕ → AddMonoid.End (CH W.Y 8) :=
  letI := source_noetherian p W
  segreT (M W).1 ((projections W).source _)

omit [IsIntegral P] in
theorem source_zero (W : Source p) : sourceMoment M W 0 = 1 := by
  have := source_noetherian p W
  let A := (M W).1
  have := source_noetherian _ A.space
  have c := (covered (W.f ≫ₘ p)).charts A
  apply AddMonoidHom.ext
  intro z
  exact (c.projection A.space.qp 8 _ le_rfl z).trans (if_pos rfl)

/-- 法直線による一回の切断に対応する等式。Chern 作用も逆級数も仮定に含めない。 -/
def MomentSection : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := c.closed
    ∀ j : ℕ, j < 6 → ∀ y : c.D.Y,
      closedPush c.i 8 (sourceMoment M c.D (j+1) (prime 8 y)) =
        sourceMoment M W (j+1) (prime 8 (c.i y)) +
        sourceMoment M W j (c₁ W 8 l (prime 8 (c.i y)))

private theorem cut_inverse {R : Type} [Ring R] (a : ℕ → R) :
    Todd.virtual (fun _ => 0) (cutSix a) = Todd.virtual (fun _ => 0) a := by
  have e : Todd.totalSix (cutSix a) = Todd.totalSix a := by
    ext i
    simp only [Todd.totalSix,PowerSeries.coeff_mk,cutSix]
    split_ifs <;> first | rfl | omega
  funext i
  rw [Todd.virtual,Todd.virtual,Todd.virtualSeries,Todd.virtualSeries,e]

theorem source_of_moments (h : MomentSection M) : SourceWhitney M := by
  intro W l c hc a n hn ht y
  have := c.closed
  let r := closedPush c.i 8
  let x := c₁ W 8 l
  let u := sourceMoment M c.D
  let v := rightLine (sourceMoment M W) x
  have inter (j : ℕ) (z : CH c.D.Y 8) : r (cutSix u j z) = cutSix v j (r z) := by
    by_cases hj : 1 ≤ j ∧ j ≤ 6
    · rw [cutSix,cutSix,if_pos hj,if_pos hj]
      have eq : r.comp (u j) = (v j).comp r := by
        apply ext_prime
        intro t
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        change r (u (i+1) (prime 8 t)) =
          sourceMoment M W (i+1) (r (prime 8 t)) + sourceMoment M W i (x (r (prime 8 t)))
        rw [show r (prime 8 t) = prime 8 (c.i t) from closedPush_single c.i 8 t 1]
        exact h c hc i hj.2 t
      exact DFunLike.congr_fun eq z
    · rw [cutSix,cutSix,if_neg hj,if_neg hj]
      exact map_zero _
  have inv (j : ℕ) (z : CH c.D.Y 8) :
      r (Todd.virtual (fun _ => 0) u j z) = Todd.virtual (fun _ => 0) v j (r z) := by
    rw [← cut_inverse u,← cut_inverse v]
    exact Todd.virtual_natural r _ _ _ _ (fun _ _ => map_zero _) inter j z
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let z := prime 8 y
  have e := DFunLike.congr_fun (remove_line (sourceMoment M W) x (source_zero M W) i ht) (r z)
  change r (Todd.virtual (fun _ => 0) u (i+1) z +
      c₁ c.D 8 (l.pull c.i) (Todd.virtual (fun _ => 0) u i z)) = _
  rw [map_add,inv,show ∀ t, r (c₁ c.D 8 (l.pull c.i) t) = x (r t) from project 8 c l,inv]
  exact e

theorem closed_of_moments [QuasiCompact p] [CompactSpace P]
    (h : MomentSection (models p)) (W : Source p) (ls : List (Line W.Y)) :
    let D := chernData (models p)
    send D W (Work.T06.act W ls (fundamental D W)) ∈ (corrected D.terms).M
      (Corrected.codim W + ls.length) :=
  closed_of_source (source_of_moments _ h) W ls

#print axioms source_zero
#print axioms closed_of_moments
end H4.Stacks433.A5
end
