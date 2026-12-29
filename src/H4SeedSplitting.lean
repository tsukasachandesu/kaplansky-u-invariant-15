import MatrixSplitting
import H4SeedIncidence

/-!
# §8.1 の入射条件を任意の局所基底で表す

openai/math の 2026-12-25 版 Matrix.Splitting を使う。周囲の 15 座標を
固定し、部分束と商束の基底および分裂の選択を変えてよい。
-/
noncomputable section
open Matrix OAI.NumberTheory.BirchSwinnertonDyer.Matrix
namespace H4.Generic.IncidenceChart

abbrev V := Fin 15
variable {R S : Type*} [CommRing R] [CommRing S]
  {i j k : Matrix V U R} {p q l : Matrix W V R}

def restrictAlong (i : Matrix V U R) : symm V R →ₗ[R] symm U R where
  toFun A := ⟨iᵀ * A.val * i, by
    change (iᵀ * A.val * i).IsSymm
    have ha : A.valᵀ = A.val := A.property
    simp only [IsSymm, transpose_mul, transpose_transpose, ha, Matrix.mul_assoc]⟩
  map_add' _ _ := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' _ _ := Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])

abbrev Fiber (i : Matrix V U R) := LinearMap.ker (restrictAlong i)

variable (e : Splitting i p)

include e in
theorem onto : Function.Surjective (restrictAlong i) := by
  intro B
  have h : B.valᵀ = B.val := B.property
  refine ⟨⟨e.rᵀ * B.val * e.r, ?_⟩, Subtype.ext ?_⟩
  · change (e.rᵀ * B.val * e.r).IsSymm
    simp only [IsSymm, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
  · change iᵀ * (e.rᵀ * B.val * e.r) * i = B.val
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      e.ri, transpose_one, Matrix.one_mul, Matrix.mul_assoc, e.ri, Matrix.mul_one]

private theorem change_zero (A : Matrix V V R) :
    pull 0 ((fromCols i e.s)ᵀ * A * fromCols i e.s) = iᵀ * A * i := by
  have h : fromCols i e.s * graph 0 = i := by simp [graph, fromCols_mul_fromRows]
  rw [pull, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    h, Matrix.mul_assoc, h]

/-- 順序を固定したブロック表示から、実際の 15 座標へ戻す。 -/
def writeForm (z : Coord → R) : Matrix V V R :=
  (fromRows e.r p)ᵀ * complete 0 z * fromRows e.r p

theorem writeForm_map (f : R →+* S) (z : Coord → R) :
    (writeForm e z).map f = writeForm (e.map f) (f ∘ z) := by
  simp only [writeForm, Matrix.map_mul, transpose_map, fromRows_map, complete_map,
    Matrix.map_zero f (map_zero f), Splitting.map_r]

private theorem from_block (z : Coord → R) :
    (fromCols i e.s)ᵀ * writeForm e z * fromCols i e.s = complete 0 z := by
  rw [writeForm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, e.block_left, transpose_one, Matrix.one_mul, Matrix.mul_assoc,
    e.block_left, Matrix.mul_one]

theorem writeForm_mem (z : Coord → R) :
    (writeForm e z).IsSymm ∧ iᵀ * writeForm e z * i = 0 := by
  have h : (complete (0 : Matrix W U R) z)ᵀ = complete 0 z := (kernelLift 0 z).val.property
  refine ⟨?_, ?_⟩
  · simp only [writeForm, IsSymm, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
  · rw [← change_zero e, from_block]
    exact congrArg Subtype.val (LinearMap.mem_ker.mp (kernelLift 0 z).property)

theorem recover {A : Matrix V V R} (hs : A.IsSymm) (hz : iᵀ * A * i = 0) :
    writeForm e (read ((fromCols i e.s)ᵀ * A * fromCols i e.s)) = A := by
  let B := (fromCols i e.s)ᵀ * A * fromCols i e.s
  have hb : B.IsSymm := by
    simp only [B, IsSymm, transpose_mul, transpose_transpose, hs.eq, Matrix.mul_assoc]
  let b : LinearMap.ker (restrict (0 : Matrix W U R)) :=
    ⟨⟨B,hb⟩,LinearMap.mem_ker.mpr (Subtype.ext ((change_zero e A).trans hz))⟩
  have h : complete 0 (read B) = B :=
    congrArg (fun a => a.val.val) ((kernelEquiv 0).symm_apply_apply b)
  change (fromRows e.r p)ᵀ * complete 0 (read B) * fromRows e.r p = A
  unfold B at h ⊢
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, e.block_right, transpose_one, Matrix.one_mul, Matrix.mul_assoc,
    e.block_right, Matrix.mul_one]

/-- 制限の核は任意の分裂上で階数 99 の自由加群。 -/
def trivialize : Fiber i ≃ₗ[R] (Coord → R) where
  toFun A := read ((fromCols i e.s)ᵀ * A.val.val * fromCols i e.s)
  invFun z := ⟨⟨writeForm e z,(writeForm_mem e z).1⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (writeForm_mem e z).2)⟩
  left_inv A := Subtype.ext (Subtype.ext (recover e A.val.property
    (congrArg Subtype.val (LinearMap.mem_ker.mp A.property))))
  right_inv z := by
    change read ((fromCols i e.s)ᵀ * writeForm e z * fromCols i e.s) = z
    rw [from_block, read_complete]
  map_add' A B := by
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
    funext a; cases a <;> rfl
  map_smul' a A := by
    simp only [Submodule.coe_smul_of_tower, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    funext b; cases b <;> rfl

/-- 完全性から分裂を構成するので、分裂そのものは仮定しなくてよい。 -/
theorem local_free (hi : Function.Injective i.mulVec)
    (hex : ∀ y, p *ᵥ y = 0 ↔ y ∈ Set.range i.mulVec)
    (hp : Function.Surjective p.mulVec) :
    Function.Surjective (restrictAlong i) ∧ Nonempty (Fiber i ≃ₗ[R] (Coord → R)) := by
  obtain ⟨a⟩ := Splitting.exists_of_exact hi hex hp
  exact ⟨onto a, ⟨trivialize a⟩⟩

include e in
private theorem vanishes {A : Matrix V V R} (h : iᵀ * A * i = 0) (hj : p * j = 0) :
    jᵀ * A * j = 0 := by
  have eq : i * (e.r * j) = j := by
    simpa only [Matrix.add_mul, Matrix.mul_assoc, hj, Matrix.mul_zero, add_zero,
      Matrix.one_mul] using congrArg (fun a => a * j) e.id
  calc
    _ = (i * (e.r * j))ᵀ * A * (i * (e.r * j)) := by rw [eq]
    _ = 0 := by
      rw [transpose_mul, Matrix.mul_assoc (e.r * j)ᵀ, Matrix.mul_assoc (e.r * j)ᵀ,
        ← Matrix.mul_assoc (iᵀ * A), h,
        Matrix.zero_mul, Matrix.mul_zero]

variable (d : Splitting j q) (b : Splitting k l)

include e d in
/-- 重なりでは両方の部分束が相手の商で零になる。 -/
theorem fiber_eq (hj : p * j = 0) (hi : q * i = 0) : Fiber i = Fiber j := by
  ext A
  have iff (u : Matrix V U R) : A ∈ Fiber u ↔ uᵀ * A.val * u = 0 :=
    LinearMap.mem_ker.trans Subtype.ext_iff
  rw [iff, iff]
  exact ⟨fun h => vanishes e h hj, fun h => vanishes d h hi⟩

def transition (h : Fiber i = Fiber j) : (Coord → R) ≃ₗ[R] (Coord → R) :=
  ((trivialize e).symm.trans (LinearEquiv.ofEq _ _ h)).trans (trivialize d)

theorem transition_form (h : Fiber i = Fiber j) (z : Coord → R) :
    writeForm d (transition e d h z) = writeForm e z := by
  let a := LinearEquiv.ofEq _ _ h ((trivialize e).symm z)
  exact congrArg (fun x : Fiber j => x.val.val) ((trivialize d).symm_apply_apply a)

theorem cocycle (h : Fiber i = Fiber j) (g : Fiber j = Fiber k) (z : Coord → R) :
    transition d b g (transition e d h z) = transition e b (h.trans g) z := by
  apply (trivialize b).symm.injective
  apply Subtype.ext
  apply Subtype.ext
  change writeForm b _ = writeForm b _
  rw [transition_form, transition_form, transition_form]

theorem transition_map (f : R →+* S) (hj : p * j = 0) (hi : q * i = 0) (z : Coord → R) :
    f ∘ transition e d (fiber_eq e d hj hi) z =
      transition (e.map f) (d.map f) (fiber_eq (e.map f) (d.map f)
        (by rw [← Matrix.map_mul, hj, Matrix.map_zero f (map_zero f)])
        (by rw [← Matrix.map_mul, hi, Matrix.map_zero f (map_zero f)])) (f ∘ z) := by
  apply (trivialize (d.map f)).symm.injective
  apply Subtype.ext
  apply Subtype.ext
  change writeForm (d.map f) _ = writeForm (d.map f) _
  rw [transition_form, ← writeForm_map, ← writeForm_map, transition_form]

open AlgebraicGeometry CategoryTheory
section
variable {X Y : Scheme.{0}} {a : Matrix V U Γ(X, ⊤)} {c : Matrix W V Γ(X, ⊤)}
  (w : Splitting a c)

def universalForm : Matrix V V Γ(𝔸(Coord; X), ⊤) :=
  writeForm (w.map (𝔸(Coord; X) ↘ X).appTop.hom) (AffineSpace.coord X)

theorem pull_form (u : Y ⟶ X) (f : Y ⟶ 𝔸(Coord; X)) (hf : f ≫ 𝔸(Coord; X) ↘ X = u) :
    (universalForm w).map f.appTop.hom =
      writeForm (w.map u.appTop.hom) (fun a => f.appTop (AffineSpace.coord X a)) := by
  rw [universalForm, writeForm_map, ← hf, Scheme.Hom.comp_appTop]
  rfl

/-- 任意の局所基底で、試験スキーム上の入射条件を相対アフィン空間が表す。 -/
theorem represents_frame (u : Y ⟶ X) (A : Matrix V V Γ(Y, ⊤)) :
    A.IsSymm ∧ (a.map u.appTop.hom)ᵀ * A * a.map u.appTop.hom = 0 ↔
    ∃! f : Y ⟶ 𝔸(Coord; X), f ≫ 𝔸(Coord; X) ↘ X = u ∧
      (universalForm w).map f.appTop.hom = A := by
  let t := w.map u.appTop.hom
  constructor
  · rintro ⟨hs, hz⟩
    let z := read ((fromCols (a.map u.appTop.hom) t.s)ᵀ * A * fromCols (a.map u.appTop.hom) t.s)
    refine ⟨AffineSpace.homOfVector u z, ⟨AffineSpace.homOfVector_over _ _, ?_⟩, ?_⟩
    · rw [pull_form w u _ (AffineSpace.homOfVector_over _ _)]
      simp only [AffineSpace.homOfVector_appTop_coord]
      exact recover t hs hz
    · rintro f ⟨hf, ha⟩
      rw [pull_form w u f hf] at ha
      refine AffineSpace.hom_ext (hf.trans (AffineSpace.homOfVector_over _ _).symm) ?_
      intro a'
      rw [AffineSpace.homOfVector_appTop_coord]
      unfold z t
      rw [← ha, from_block, read_complete]
  · rintro ⟨f, ⟨hf, ha⟩, _⟩
    rw [pull_form w u f hf] at ha
    rw [← ha]
    exact writeForm_mem t _
end

#print axioms represents_frame
#print axioms local_free
#print axioms cocycle
#print axioms transition_map
end H4.Generic.IncidenceChart
end
