import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# 原稿 §8.1 の入射多様体の標準座標

Gr(6,15) の標準開集合で部分束を (1, X) のグラフとする。
対称形式がこのグラフ上で零という条件は左上の 6 × 6 ブロックを一意に決める。
残りの 99 座標による線形同型は任意の可換環上で成り立ち、係数の変更と可換。
-/
noncomputable section
open Matrix
namespace H4.Generic.IncidenceChart

abbrev U := Fin 6
abbrev W := Fin 9
abbrev E := U ⊕ W
abbrev Coord := (U × W) ⊕ {p : W × W // p.1 ≤ p.2}

theorem coord_card : Fintype.card Coord = 99 := by decide

variable {R : Type*} [CommRing R]

def symm (I : Type) (R : Type*) [CommRing R] : Submodule R (Matrix I I R) where
  carrier := {A | A.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := fun ha hb => IsSymm.add ha hb
  smul_mem' := fun a _ h => IsSymm.smul h a

def graph (X : Matrix W U R) : Matrix E U R := fromRows 1 X

def pull (X : Matrix W U R) (A : Matrix E E R) : Matrix U U R :=
  (graph X)ᵀ * A * graph X

theorem pull_symm (X : Matrix W U R) {A : Matrix E E R} (h : A.IsSymm) :
    (pull X A).IsSymm := by
  simp only [IsSymm, pull, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]

def restrict (X : Matrix W U R) : symm E R →ₗ[R] symm U R where
  toFun A := ⟨pull X A.val, pull_symm X A.property⟩
  map_add' A B := by
    apply Subtype.ext
    change pull X (A.val + B.val) = pull X A.val + pull X B.val
    rw [pull, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' a A := by
    apply Subtype.ext
    change pull X (a • A.val) = a • pull X A.val
    rw [pull, Matrix.mul_smul, Matrix.smul_mul]
    rfl

def corner (P : Matrix U U R) : Matrix E E R := fromBlocks P 0 0 0

theorem pull_corner (X : Matrix W U R) (P : Matrix U U R) : pull X (corner P) = P := by
  simp [pull, graph, corner, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem restrict_surjective (X : Matrix W U R) : Function.Surjective (restrict X) := by
  intro P
  exact ⟨⟨corner P.val, IsSymm.fromBlocks P.property transpose_zero isSymm_zero⟩,
    Subtype.ext (pull_corner X P.val)⟩

/-- 商束の標準座標 (-X, 1) の核は部分束 (1, X) である。 -/
def quotient (X : Matrix W U R) : Matrix W E R := fromCols (-X) 1

theorem mem_plane (X : Matrix W U R) (v : E → R) :
    quotient X *ᵥ v = 0 ↔ ∃ y : U → R, graph X *ᵥ y = v := by
  constructor
  · intro h
    rw [quotient, fromCols_mulVec, neg_mulVec, one_mulVec, neg_add_eq_zero] at h
    refine ⟨v ∘ Sum.inl, ?_⟩
    rw [graph, fromRows_mulVec, one_mulVec, h]
    funext i
    cases i <;> rfl
  · rintro ⟨y, rfl⟩
    rw [quotient, graph, Matrix.mulVec_mulVec, fromCols_mul_fromRows]
    simp

private theorem symm_zero (h₂ : IsUnit (2 : R)) {B : Matrix U U R} (hs : B.IsSymm)
    (h : ∀ y, y ⬝ᵥ B *ᵥ y = 0) : B = 0 := by
  have cross (x y : U → R) : x ⬝ᵥ B *ᵥ y + y ⬝ᵥ B *ᵥ x = 0 := by
    simpa only [mulVec_add, add_dotProduct, dotProduct_add, h, zero_add, add_zero]
      using h (y + x)
  ext i j
  have e := cross (Pi.single i 1) (Pi.single j 1)
  simp only [single_one_dotProduct, mulVec_single_one, col_apply, hs.apply i j] at e
  apply h₂.mul_left_cancel
  rw [Matrix.zero_apply, mul_zero, two_mul, e]

theorem pull_zero_iff (h₂ : IsUnit (2 : R)) (X : Matrix W U R)
    {A : Matrix E E R} (hs : A.IsSymm) :
    pull X A = 0 ↔ ∀ v, quotient X *ᵥ v = 0 → v ⬝ᵥ A *ᵥ v = 0 := by
  have eval (y : U → R) :
      y ⬝ᵥ pull X A *ᵥ y = (graph X *ᵥ y) ⬝ᵥ A *ᵥ (graph X *ᵥ y) := by
    rw [pull, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  constructor
  · intro h v hv
    obtain ⟨y, rfl⟩ := (mem_plane X v).mp hv
    rw [← eval, h, zero_mulVec, dotProduct_zero]
  · intro h
    apply symm_zero h₂ (pull_symm X hs)
    intro y
    rw [eval]
    exact h _ ((mem_plane X _).mpr ⟨y, rfl⟩)

/-- 右上のブロックと右下の上三角部分を記録する。 -/
def read (A : Matrix E E R) : Coord → R
  | .inl (i,j) => A (.inl i) (.inr j)
  | .inr ⟨(i,j),_⟩ => A (.inr i) (.inr j)

def rest (z : Coord → R) : Matrix E E R :=
  let B : Matrix U W R := Matrix.of fun i j => z (.inl (i,j))
  let D : Matrix W W R := Matrix.of fun i j =>
    z (.inr ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩)
  fromBlocks 0 B Bᵀ D

theorem rest_symm (z : Coord → R) : (rest z).IsSymm := by
  refine IsSymm.fromBlocks isSymm_zero rfl (IsSymm.ext_iff.mpr ?_)
  intro i j
  simp only [of_apply, min_comm j i, max_comm j i]

theorem decompose {A : Matrix E E R} (h : A.IsSymm) :
    A = corner A.toBlocks₁₁ + rest (read A) := by
  ext (i | i) (j | j) <;> simp [corner, rest, read, toBlocks₁₁]
  · exact h.apply _ _
  · rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji]
      exact h.apply _ _

/-- 左上ブロックを補い、制限を零にする。 -/
def complete (X : Matrix W U R) (z : Coord → R) : Matrix E E R :=
  corner (-(pull X (rest z))) + rest z

theorem read_complete (X : Matrix W U R) (z : Coord → R) : read (complete X z) = z := by
  funext i
  rcases i with ⟨i,j⟩ | ⟨⟨i,j⟩,h⟩
  · simp [read, complete, corner, rest]
  · simp [read, complete, corner, rest, min_eq_left h, max_eq_right h]

theorem pull_add (X : Matrix W U R) (A B : Matrix E E R) :
    pull X (A + B) = pull X A + pull X B := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul]

def kernelLift (X : Matrix W U R) (z : Coord → R) : LinearMap.ker (restrict X) := by
  refine ⟨⟨complete X z, IsSymm.add (IsSymm.fromBlocks
    (pull_symm X (rest_symm z)).neg transpose_zero isSymm_zero) (rest_symm z)⟩, ?_⟩
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change pull X (complete X z) = 0
  rw [complete, pull_add, pull_corner, neg_add_cancel]

def kernelEquiv (X : Matrix W U R) : LinearMap.ker (restrict X) ≃ₗ[R] (Coord → R) where
  toFun A := read A.val.val
  invFun := kernelLift X
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    let B := A.val.val
    change complete X (read B) = B
    have h : pull X B = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp A.property)
    have e := decompose (A := B) A.val.property
    rw [e, pull_add, pull_corner] at h
    rw [complete, ← eq_neg_of_add_eq_zero_left h]
    exact e.symm
  right_inv := read_complete X
  map_add' A B := by funext i; cases i <;> rfl
  map_smul' a A := by funext i; cases i <;> rfl

theorem complete_map {S : Type*} [CommRing S] (f : R →+* S) (X : Matrix W U R)
    (z : Coord → R) : (complete X z).map f = complete (X.map f) (f ∘ z) := by
  have hr : (rest z).map f = rest (f ∘ z) := by
    ext (i | i) (j | j) <;> simp [rest]
  have hg : (graph X).map f = graph (X.map f) := by
    simp [graph, fromRows_map]
  have hp : (pull X (rest z)).map f = pull (X.map f) (rest (f ∘ z)) := by
    rw [pull, Matrix.map_mul, Matrix.map_mul, transpose_map, hg, hr]
    rfl
  unfold complete
  rw [← hp, ← hr]
  ext (i | i) (j | j) <;> simp [corner]

open AlgebraicGeometry CategoryTheory
variable {S T : Scheme.{0}}

/-- グラフ座標 X を持つ標準開集合 S 上の普遍対称行列。 -/
def universal (X : Matrix W U Γ(S, ⊤)) : Matrix E E Γ(𝔸(Coord; S), ⊤) :=
  complete (X.map (𝔸(Coord; S) ↘ S).appTop.hom) (AffineSpace.coord S)

theorem universal_pull (X : Matrix W U Γ(S, ⊤)) (u : T ⟶ S)
    (f : T ⟶ 𝔸(Coord; S)) (hf : f ≫ 𝔸(Coord; S) ↘ S = u) :
    (universal X).map f.appTop.hom =
      complete (X.map u.appTop.hom) (fun i => f.appTop (AffineSpace.coord S i)) := by
  rw [universal, complete_map, ← hf, Scheme.Hom.comp_appTop]
  rfl

/-- 相対アフィン空間が標準開集合上の入射条件を表現する。
    T は任意の試験スキームであり、被約性も仮定しない。 -/
theorem represents (X : Matrix W U Γ(S, ⊤)) (u : T ⟶ S) (A : Matrix E E Γ(T, ⊤)) :
    A.IsSymm ∧ pull (X.map u.appTop.hom) A = 0 ↔
    ∃! f : T ⟶ 𝔸(Coord; S), f ≫ 𝔸(Coord; S) ↘ S = u ∧ (universal X).map f.appTop.hom = A := by
  let Y := X.map u.appTop.hom
  constructor
  · rintro ⟨hs, hz⟩
    let B : LinearMap.ker (restrict Y) :=
      ⟨⟨A, hs⟩, LinearMap.mem_ker.mpr (Subtype.ext hz)⟩
    refine ⟨AffineSpace.homOfVector u (read A), ⟨AffineSpace.homOfVector_over _ _, ?_⟩, ?_⟩
    · rw [universal_pull X u _ (AffineSpace.homOfVector_over _ _)]
      simp only [AffineSpace.homOfVector_appTop_coord]
      exact congrArg (fun b : LinearMap.ker (restrict Y) => b.val.val)
        ((kernelEquiv Y).symm_apply_apply B)
    · rintro f ⟨hf, ha⟩
      refine AffineSpace.hom_ext (hf.trans (AffineSpace.homOfVector_over _ _).symm) ?_
      rw [universal_pull X u f hf] at ha
      intro i
      rw [AffineSpace.homOfVector_appTop_coord, ← ha, read_complete]
  · rintro ⟨f, ⟨hf, ha⟩, _⟩
    rw [universal_pull X u f hf] at ha
    rw [← ha]
    let B := kernelLift Y (fun i => f.appTop (AffineSpace.coord S i))
    exact ⟨B.val.property, congrArg Subtype.val (LinearMap.mem_ker.mp B.property)⟩

/-- 二次形式が普遍商の核で消えるという §8.1 の条件を直接使った表示。 -/
theorem represents_quadratic (X : Matrix W U Γ(S, ⊤)) (u : T ⟶ S)
    (h₂ : IsUnit (2 : Γ(T, ⊤))) {A : Matrix E E Γ(T, ⊤)} (hs : A.IsSymm) :
    (∀ v, quotient (X.map u.appTop.hom) *ᵥ v = 0 → v ⬝ᵥ A *ᵥ v = 0) ↔
    ∃! f : T ⟶ 𝔸(Coord; S), f ≫ 𝔸(Coord; S) ↘ S = u ∧ (universal X).map f.appTop.hom = A := by
  rw [← represents, ← pull_zero_iff h₂ _ hs, and_iff_right hs]

#print axioms restrict_surjective
#print axioms kernelEquiv
#print axioms represents_quadratic
end H4.Generic.IncidenceChart
end
