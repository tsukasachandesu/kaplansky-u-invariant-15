import H4TowerDerivative

/-! # 各次数の定数項空間に対する五作用

作用は斉次な持ち上げの選択に依存しない。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}

def forms (w : I → ℕ) (N : Submodule (A q) (I → A q)) (n : ℤ) :
    Submodule K (I → A q) where
  carrier := {x | x ∈ N ∧ Form w n x}
  zero_mem' := ⟨N.zero_mem,form_iff.mpr (map_zero _)⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨N.add_mem hx hy,form_iff.mpr (by rw [map_add,form_iff.mp fx,form_iff.mp fy])⟩
  smul_mem' := by
    rintro c x ⟨hx,fx⟩
    refine ⟨N.smul_of_tower_mem c hx,fun j => ?_⟩
    obtain ⟨hr,hi⟩ := hom_iff.mp (fx j)
    unfold Pure at hr hi
    apply hom_iff.mpr
    simp only [Pi.smul_apply,QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,
      Pure,map_smul,hr,hi,and_self]

def level (w : I → ℕ) (N : Submodule (A q) (I → A q)) (n : ℤ) : Submodule K (I → K) :=
  (forms w N n).map (read q I)

theorem level_support (v : level w N n) (j : I) (hj : n ≠ (w j:ℤ) + 1) :
    v.val j = 0 := by
  obtain ⟨x,⟨_,fx⟩,h⟩ := v.property
  rw [←h]
  exact (hom_iff.mp (fx j)).2.constant (by omega)

def rep (v : level w N n) : I → A q := Classical.choose v.property

theorem rep_mem (v : level w N n) : rep v ∈ forms w N n :=
  (Classical.choose_spec v.property).1

theorem rep_read (v : level w N n) : read q I (rep v) = v.val :=
  (Classical.choose_spec v.property).2

structure Ready (w : I → ℕ) (N : Submodule (A q) (I → A q)) : Prop where
  quad : Pure 2 q
  graded : Graded w N
  minimal : MinimalKernel N
  sep : Separated 5 N

variable (h : Ready w N)
include h

theorem Ready.first_eq {x y : I → A q} (hx : x ∈ N) (hy : y ∈ N)
    (e : read q I x = read q I y) (i : Fin 5) : first q I i x = first q I i y := by
  have hh := first_of_zero h.minimal h.sep (N.sub_mem hx hy)
    (by rw [map_sub,e,sub_self]) i
  rwa [map_sub,sub_eq_zero] at hh

theorem Ready.first_mem (i : Fin 5) (x : I → A q) (hx : x ∈ forms w N n) :
    first q I i x ∈ level w N n := by
  obtain ⟨y,hy,fy,eq⟩ := expand_T h.quad h.graded h.minimal h.sep hx.1 hx.2
  exact ⟨_,⟨hy i,fy i⟩,read_coeff eq i⟩

def Ready.action (h : Ready w N) (n : ℤ) (i : Fin 5) : End K (level w N n) where
  toFun v := ⟨_,h.first_mem i _ (rep_mem v)⟩
  map_add' v u := by
    apply Subtype.ext
    change first q I i (rep (v + u)) = first q I i (rep v) + first q I i (rep u)
    rw [← map_add]
    apply h.first_eq (rep_mem _).1 (N.add_mem (rep_mem _).1 (rep_mem _).1)
    rw [rep_read,map_add,rep_read,rep_read]
    rfl
  map_smul' c v := by
    apply Subtype.ext
    change first q I i (rep (c • v)) = c • first q I i (rep v)
    rw [← map_smul]
    apply h.first_eq (rep_mem _).1 (N.smul_of_tower_mem _ (rep_mem _).1)
    rw [rep_read,map_smul,rep_read]
    rfl

theorem Ready.action_read (i : Fin 5) (v : level w N n) (hx : x ∈ N)
    (e : read q I x = v.val) : (h.action n i v).val = first q I i x :=
  h.first_eq (rep_mem v).1 hx ((rep_read v).trans e.symm) i

theorem Ready.action_relation {a : Fin 5 → K} (hq : q = diag a)
    (i j : Fin 5) (v : level w N n) :
    h.action n i (h.action n j v) + h.action n j (h.action n i v) =
      (if i = j then a i • v else 0) + (if j = i then a j • v else 0) := by
  obtain ⟨y,hy,fy,eq⟩ := expand_T h.quad h.graded h.minimal h.sep (rep_mem v).1 (rep_mem v).2
  have e (k) : read q I (y k) = (h.action n k v).val := read_coeff eq k
  apply Subtype.ext
  rw [Submodule.coe_add,h.action_read _ _ (hy j) (e j),h.action_read _ _ (hy i) (e i),
    first_coeff hq eq,rep_read,Submodule.coe_add]
  split_ifs <;> rfl

theorem Ready.action_square [NeZero (2:K)] {a : Fin 5 → K} (hq : q = diag a)
    (n : ℤ) (i : Fin 5) : h.action n i * h.action n i = algebraMap K _ (a i) := by
  ext v : 1
  apply (isUnit_iff_ne_zero.mpr (NeZero.ne (2:K))).smul_left_cancel.mp
  rw [two_smul,two_smul,Module.End.mul_apply,h.action_relation hq,
    if_pos rfl,Module.algebraMap_end_apply]

theorem Ready.action_anti {a : Fin 5 → K} (hq : q = diag a)
    (n : ℤ) (i j : Fin 5) (ne : i ≠ j) :
    h.action n i * h.action n j = -(h.action n j * h.action n i) := by
  ext v : 1
  apply eq_neg_of_add_eq_zero_left
  rw [Module.End.mul_apply,Module.End.mul_apply,h.action_relation hq,if_neg ne,if_neg ne.symm,
    add_zero]

#print axioms Ready.action_square
#print axioms Ready.action_anti
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
