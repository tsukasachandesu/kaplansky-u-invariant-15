import H4SeedSpec
import H4SeedBundle
import H4SeedGeneration

/-!
# 適合基底を一列ずつ選ぶ

先頭六列は普遍部分束から、残る九列は自明束から取る。
既に選んだ列が張る部分束の補集合に入る条件を剰余体で調べる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 H4.LM.Segre Matrix
namespace H4.Generic.Cycles.Diagonal
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {P X Y E Z : Scheme.{0}} {p : P ⟶ Spec (.of K₀)}

/-- OGr の点に属するベクトル。可逆行列の先頭六列を含む平面が
    存在するための必要十分条件と、存在する場合の一意性。 -/
structure Planes (p : P ⟶ Spec (.of K₀)) where
  contains : ∀ {Z : Scheme.{0}}, (Z ⟶ P) → (I → Γ(Z, ⊤)) → Prop
  isotropic : ∀ {Z : Scheme.{0}} (u : Z ⟶ P) (g : Mat Γ(Z, ⊤)),
    (∀ i : I, i.val < 6 → contains u (g.col i)) →
    ∀ i j : I, i.val < 6 → j.val < 6 →
      gram (read (u ≫ p) ∘ coeff₀) g i j = 0
  span : ∀ {Z : Scheme.{0}} (x : K₀ →+* Γ(Z, ⊤)) (g : Mat Γ(Z, ⊤)), IsUnit g.det →
    (∀ i j : I, i.val < 6 → j.val < 6 → gram (x ∘ coeff₀) g i j = 0) →
    ∃! u : Z ⟶ P, read (u ≫ p) = x ∧ ∀ i : I, i.val < 6 → contains u (g.col i)

def before (i : I) := {j : I | j.val < i.val}

/-- 剰余体上の先行列への非従属性。 -/
def Fresh (g : Mat Γ(Z, ⊤)) (i : I) (v : I → Γ(Z, ⊤)) (z : Z) : Prop :=
  let e := (Z.Γevaluation z).hom
  e ∘ v ∉ Submodule.span (Z.residueField z) ((e.mapMatrix g).col '' before i)

theorem fresh_unit {g : Mat Γ(Z, ⊤)} (h : IsUnit g.det) (i : I) (z : Z) :
    Fresh g i (g.col i) z := by
  let e := (Z.Γevaluation z).hom
  have u : IsUnit (e.mapMatrix g).det := by rw [← e.map_det]; exact h.map e
  have a := Matrix.linearIndependent_cols_iff_isUnit.mpr ((e.mapMatrix g).isUnit_iff_isUnit_det.mpr u)
  exact a.notMem_span_image (show i ∉ before i from lt_irrefl i.val)

theorem unit_of_fresh {g : Mat Γ(Z, ⊤)} (h : ∀ i z, Fresh g i (g.col i) z) :
    IsUnit g.det := by
  apply Z.toRingedSpace.isUnit_of_isUnit_germ
  intro z hz
  let e := (Z.Γevaluation z).hom
  let v := (e.mapMatrix g).col
  have lin (n : ℕ) (hn : n ≤ 15) : LinearIndepOn (Z.residueField z) v {j : I | j.val < n} := by
    induction n with
    | zero => simp
    | succ n ih =>
      let i : I := ⟨n,hn⟩
      have eq : {j : I | j.val < n+1} = insert i (before i) := by
        ext j; simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,before,Fin.ext_iff,i]; omega
      rw [eq]
      exact (ih (by omega)).insert (h i z)
  have hh := lin 15 le_rfl
  rw [show {j : I | j.val < 15} = Set.univ from Set.eq_univ_of_forall fun j => j.isLt,
    linearIndepOn_univ_iff] at hh
  have u := (e.mapMatrix g).isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_cols_iff_isUnit.mp hh)
  rw [← e.map_det] at u
  exact (Z.mem_basicOpen g.det z hz).mp
    ((Z.evaluation_ne_zero_iff_mem_basicOpen z hz g.det).mp u.ne_zero)

theorem fresh_congr {g g' : Mat Γ(Z, ⊤)} {i : I}
    (eq : ∀ j : I, j.val < i.val → g.col j = g'.col j) (v : I → Γ(Z, ⊤)) (z : Z) :
    Fresh g i v z ↔ Fresh g' i v z := by
  let e := (Z.Γevaluation z).hom
  have en : (e.mapMatrix g).col '' before i = (e.mapMatrix g').col '' before i :=
    Set.EqOn.image_eq fun j hj => congrArg (fun a => e ∘ a) (eq j hj)
  unfold Fresh
  dsimp only
  rw [en]

/-- 各段で記録する座標。まだ選んでいない列の値は使わない。 -/
structure Stage (X P : Scheme.{0}) where
  π : X ⟶ P
  G : Mat Γ(X, ⊤)
  T : Mat Γ(X, ⊤)

variable {D : Planes p} {s : Stage X P} {n : ℕ}

def Stage.cols (s : Stage X P) (f : Z ⟶ X) := f.appTop.hom.mapMatrix s.G
def Stage.upper (s : Stage X P) (f : Z ⟶ X) := f.appTop.hom.mapMatrix s.T

def Match (s : Stage X P) (n : ℕ) (u : Z ⟶ P) (g t : Mat Γ(Z, ⊤)) (f : Z ⟶ X) : Prop :=
  (f ≫ s.π) = u ∧ s.upper f = t ∧ ∀ i : I, i.val < n → (s.cols f).col i = g.col i

structure Good (D : Planes p) (s : Stage X P) (n : ℕ) : Prop where
  upper : ∀ {Z : Scheme.{0}} (f : Z ⟶ X), Upper (s.upper f)
  mem : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (i : I), i.val < n → i.val < 6 →
    D.contains (f ≫ s.π) ((s.cols f).col i)
  fresh : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (i : I), i.val < n →
    ∀ z : Z, Fresh (s.cols f) i ((s.cols f).col i) z
  lift : ∀ {Z : Scheme.{0}} (u : Z ⟶ P) (g t : Mat Γ(Z, ⊤)), IsUnit g.det → Upper t →
    (∀ i : I, i.val < 6 → D.contains u (g.col i)) → ∃! f : Z ⟶ X, Match s n u g t f

theorem Good.zero (D : Planes p) (s : Stage X P)
    (upper : ∀ {Z : Scheme.{0}} (f : Z ⟶ X), Upper (s.upper f))
    (free : ∀ {Z : Scheme.{0}} (u : Z ⟶ P) (t : Mat Γ(Z, ⊤)), Upper t →
      ∃! f : Z ⟶ X, (f ≫ s.π) = u ∧ s.upper f = t) : Good D s 0 := by
  refine ⟨upper,by intros; omega,by intros; omega,?_⟩
  intro Z u g t _ ht _
  simpa only [Match,Nat.not_lt_zero,false_implies,implies_true,and_true] using free u t ht

theorem Good.terminal (h : Good D s 15) : Low.PositiveZero X := by
  let a : Triple X := {
    x := read (s.π ≫ p)
    g := s.G
    t := s.T
    valid := by
      have m (i : I) (hi : i.val < 6) := h.mem (𝟙 X) i i.isLt hi
      have f (i : I) := h.fresh (𝟙 X) i i.isLt
      have r := h.upper (𝟙 X)
      simp only [Category.id_comp,Stage.cols,Stage.upper,Scheme.Hom.id_appTop] at m f r
      exact ⟨unit_of_fresh f,r,D.isotropic s.π s.G m⟩ }
  apply Universal.acyclic (a:=a)
  intro Z b
  obtain ⟨u,⟨hu,hm⟩,unique⟩ := D.span b.x b.g b.valid.basis b.valid.zero
  obtain ⟨f,⟨hf,ht,hg⟩,un⟩ := h.lift u b.g b.t b.valid.basis b.valid.upper hm
  have base (k : Z ⟶ X) : (a.eval k).x = read ((k ≫ s.π) ≫ p) := by
    rw [Category.assoc]; exact RingHom.ext fun x => (read_comp k (s.π ≫ p) x).symm
  refine ⟨f,Triple.ext ((base f).trans (by rw [hf,hu])) ?_ ht,?_⟩
  · exact Matrix.ext fun i j => congrFun (hg j j.isLt) i
  · intro k hk
    have eq : s.cols k = b.g := congrArg Triple.g hk
    refine un k ⟨unique (k ≫ s.π) ⟨(base k).symm.trans (congrArg Triple.x hk),?_⟩,
      congrArg Triple.t hk,fun i _ => by rw [eq]⟩
    intro i hi
    rw [← eq]
    exact h.mem k i i.isLt hi

#print axioms Good.terminal
end H4.Generic.Cycles.Diagonal
end
