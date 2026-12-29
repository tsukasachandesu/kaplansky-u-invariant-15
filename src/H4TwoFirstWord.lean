import H4EighthParity

/-! # 試験束を用いた低次数語の重複因子の処理

添字は各 Chern 次数から 1 を引いたもの。c Q₂² などの 20 列にない積も扱う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T05.Weight H4.Work.FlagProbe.Plane
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {U : ℕ → AddMonoid.End G}

def listWord (U : ℕ → AddMonoid.End G) (l : List ℕ) : G :=
  applyList (shift grGrading U) l (prime 0 (genericPoint Gr.scheme))

private theorem list_degree {T : Scheme.{0}} (g : UniformCovers T)
    (V : ℕ → AddMonoid.End (CH T 0)) (l : List ℕ) (n : ℕ) (x : CH T 0) (hx : x ∈ degree T 0 n) :
    applyList (shift g V) l x ∈ degree T 0 (n+l.sum+l.length) := by
  induction l generalizing x n with
  | nil => simpa [applyList] using hx
  | cons p l ih =>
    rw [List.sum_cons,List.length_cons,
      show n+(p+l.sum)+(l.length+1) = n+(p+1)+l.sum+l.length by omega]
    exact ih _ _ (shift_mem g V (p+1) n x hx)

private theorem unit_degree (T : Scheme.{0}) [IsIntegral T] :
    prime 0 (genericPoint T) ∈ degree T 0 0 :=
  ⟨_,Low.single_hom (k:=0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩

theorem listWord_degree (U : ℕ → AddMonoid.End G) (l : List ℕ) :
    listWord U l ∈ degree Gr.scheme 0 (l.sum+l.length) := by
  simpa only [listWord,Nat.zero_add] using list_degree grGrading U l 0 _ (unit_degree Gr.scheme)

theorem move_list (s : Sweeps.Step U S) (a b : ℕ) (h : Shape a b)
    (l : List ℕ) (bound : l.sum+l.length ≤ 8) :
    let B := S.row a b h
    B.move (specializeGr τ (listWord U l)) =
      applyList (fiberC B.qp B.π B.line) l (start B.π) := by
  let B := S.row a b h
  let t := B.move.comp (specializeGr τ)
  let c := fiberC B.qp B.π B.line
  have one (n p : ℕ) (hp : n+(p+1) ≤ 8) (x : G) (hx : x ∈ degree Gr.scheme 0 n) :
      t (shift grGrading U (p+1) x) = c (p+1) (t x) := by
    obtain ⟨z,hz,rfl⟩ := hx
    apply sub_eq_zero.mp
    change cl 0 z ∈ (t.comp (shift grGrading U (p+1)) - (c (p+1)).comp t).ker
    apply Low.of_primes
    intro y hy
    exact sub_eq_zero.mpr (s a b h n p hp y (hz y hy))
  have all (w : List ℕ) (n : ℕ) (hw : n+w.sum+w.length ≤ 8)
      (x : G) (hx : x ∈ degree Gr.scheme 0 n) :
      t (applyList (shift grGrading U) w x) = applyList c w (t x) := by
    induction w generalizing n x with
    | nil => rfl
    | cons p w ih =>
      rw [List.sum_cons,List.length_cons] at hw
      change t (applyList (shift grGrading U) w (shift grGrading U (p+1) x)) =
        applyList c w (c (p+1) (t x))
      rw [ih (n+(p+1)) (by omega) _ (shift_mem _ _ _ _ _ hx),one n p (by omega) x hx]
  have eq := all l 0 (by omega) _ (unit_degree Gr.scheme)
  have e : t (prime 0 (genericPoint Gr.scheme)) = start B.π :=
    (congrArg B.move (specialize_unit τ)).trans B.unit
  rw [e] at eq
  exact eq

theorem sample_list (s : Sweeps.Step U S) (l : List ℕ) (ok : ∀ u ∈ l, u < 7)
    (bound : l.sum+l.length ≤ 8) (i : Fin 20) :
    ∃ z : ZMod 8, (sample S.moments.tests i (listWord U l) : ZMod 8) = scale l • z := by
  let v := applyList (shift (grading τ) E) l (prime 0 (genericPoint (Target τ)))
  refine ⟨Direct.read S.moments.tests i (reduce 8 v),?_⟩
  rw [← sample_cast,specialize_reduce,← map_zsmul,← map_zsmul]
  apply S.read_equal
  intro j r hr
  have u : Used (index j).1 (index j).2.1 r := ⟨j,rfl,rfl,hr⟩
  rw [Sweeps.R,dif_pos u]
  let h := shape_used _ _ _ u
  let B := S.row _ _ h
  have hx := specialize_degree τ _ (listWord_degree U l)
  have hv : v ∈ degree (Target τ) 0 (l.sum+l.length) := by
    simpa only [v,Nat.zero_add] using list_degree (grading τ) E l 0 _ (unit_degree (Target τ))
  have hy := (degree (Target τ) 0 _).zsmul_mem hv (scale l)
  have same : B.move (specializeGr τ (listWord U l)) = B.move (scale l • v) := by
    have e := B.transferBelow l ok 0 (by omega) _ (unit_degree (Target τ))
    rw [B.unit] at e
    exact (move_list s _ _ h l bound).trans e.symm
  unfold Trial.measure
  simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ hx,project_on_degree _ _ _ hy]
  split
  · rw [same]
  · rfl

#print axioms sample_list
end H4.Stacks433.Two
end
