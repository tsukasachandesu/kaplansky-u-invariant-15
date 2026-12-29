import H4Incidence

/-! 分裂二次曲面の線形切断、入射で得られる特殊類、H4 の終端。 -/
noncomputable section
namespace H4

/-- k 次元平面を超平面で切る。周囲で計算した後、セル分解の単射性を使う。 -/
theorem CellQuadric.cut_plane {D : ℕ} (d : CellQuadric D) (k : ℕ)
    (hk : 2 * (k+1) < D) : d.H * d.plane (k+1) = d.plane k := by
  apply d.plane_independence k (by omega)
  · have h := d.mul _ _ _ _ d.degH (d.degP (k+1) (by omega))
    rwa [show (1 : ℤ) + (D - ((k+1 : ℕ) : ℤ)) = (D : ℤ) - k by omega] at h
  · rw [← d.pullH,d.projection,d.compose (k+1) (by omega),← d.cut k (by omega)]

theorem CellQuadric.cut_planes {D : ℕ} (d : CellQuadric D) (k t : ℕ)
    (hk : 2*k < D) (ht : t ≤ k) : d.H ^ t * d.plane k = d.plane (k-t) := by
  induction t with
  | zero => rw [pow_zero,one_mul,Nat.sub_zero]
  | succ t ih =>
    rw [pow_succ',mul_assoc,ih (by omega),show k-t = k-(t+1)+1 by omega,
      d.cut_plane _ (by omega)]

/-- §8.2 の Cᵢ の式を全範囲でまとめる。範囲外の添字を 0 とする。 -/
theorem Split.C_formula (s : Split) (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 8) :
    s.C i = 2 * s.E i + if i+3 ≤ 8 then s.A.v * s.E (i+3) else 0 := by
  unfold Split.C Split.E
  rw [show 5+i = 13-(8-i) by omega,two_mul]
  split
  · rw [s.Q.section_formula (8-i) (by omega) (by omega),map_add,map_add,s.corr_v,
      show 8-i-3 = 8-(i+3) by omega]
  · rw [s.Q.section_short (8-i) (by omega) (by omega),map_add,add_zero]

/-- 分裂後の二つの射。基底に関する条件は Split と共通。 -/
structure SplitFlag where
  X : CellQuadric 13
  F : Theory
  V : Theory
  pull : X.Q →+* F
  push : F →+ V
  pull_v : pull X.Q.v = F.v
  push_v : ∀ t, push (F.v * t) = V.v * push t
  single : V →+ R
  single_v : ∀ t, single (V.v * t) = R.v * single t
  basis : ∀ i, i ≤ 6 → single (push (pull (X.plane i))) = 1
  square : single (push (pull (X.H ^ 6)) ^ 2) = 0

namespace SplitFlag
variable (s : SplitFlag)

def split : Split where
  A := s.V
  Q := s.X.toQuadric
  corr := s.push.comp s.pull.toAddMonoidHom
  corr_v t := by
    change s.X.Q at t
    change s.push (s.pull (s.X.Q.v * t)) = s.V.v * s.push (s.pull t)
    rw [map_mul,s.pull_v,s.push_v]
  C₁ := s.push (s.pull (s.X.H ^ 6))
  single := s.single
  single_v := s.single_v
  plane_coord := s.basis
  square_coord := s.square

theorem special_intersection (i t : ℕ) (lo : 2 ≤ i) (hi : i+t ≤ 8) :
    s.push (s.pull (s.X.H ^ t * s.X.plane (8-i))) = s.split.E (i+t) := by
  rw [s.X.cut_planes _ _ (by omega) (by omega),show 8-i-t = 8-(i+t) by omega]
  rfl

/-- 入射対応の構成。p* と r* の個別の基底変換から合成の基底変換を導く。
点の分裂後の類は周囲の射影空間への押し出しだけで決める。 -/
def incidence {k : Type} [Field k] {q : Form15 k} (L : Stage s.split)
    (Q F : Theory) (dq : ℕ → AddSubgroup Q) (df : ℕ → AddSubgroup F)
    (pt : QuadricPoint q → Q) (hpt : ∀ x, pt x ∈ dq 13)
    (p : Q →+* F) (r : F →+ L.A)
    (hp : ∀ i x, x ∈ dq i → p x ∈ df i)
    (hr : ∀ i x, x ∈ df (i+5) → r x ∈ L.degree i)
    (resQ : Q →+* s.X.Q) (resF : F →+* s.F)
    (graded : ∀ i x, x ∈ dq i → resQ x ∈ s.X.degree i)
    (ambient : ∀ x, s.X.push (resQ (pt x)) = s.X.L 0)
    (pb : ∀ x, resF (p x) = s.pull (resQ x))
    (rb : ∀ x, L.res (r x) = s.push (resF x)) : Incidence L q where
  Q := Q
  degree := dq
  pt := pt
  ptDeg := hpt
  res := resQ
  resPt x := s.X.plane_independence 0 (by decide) _ (graded 13 _ (hpt x)) (ambient x)
  incidence := r.comp p.toAddMonoidHom
  graded i x h := hr i _ (hp _ _ h)
  baseChange x := (rb (p x)).trans (congrArg s.push (pb x))

end SplitFlag

theorem Incidence.point_E8 {k : Type} [Field k] {q : Form15 k} {s : Split} {L : Stage s}
    (D : Incidence L q) (x : QuadricPoint q) :
    D.incidence (D.pt x) ∈ L.degree 8 ∧ L.res (D.incidence (D.pt x)) = s.E 8 ∧
      s.single (L.res (D.incidence (D.pt x))) = 1 := by
  refine ⟨D.graded 8 _ (D.ptDeg x),?_⟩
  rw [D.baseChange,D.resPt]
  exact ⟨rfl,s.plane_coord 0 (by decide)⟩

end H4
#print axioms H4.Split.C_formula
#print axioms H4.SplitFlag.special_intersection
#print axioms H4.SplitFlag.incidence
#print axioms H4.Incidence.point_E8
end
