import H4TowerSyzygy

/-! # 最小関係加群の定数項と一次係数

T²=q の基底 1,T を使う。最小性があると定数項は T 側だけに残る。
全変数での分離を使い、T 倍を Xᵢ で展開する。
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

def read (q : P K) (I : Type) : (I → A q) →ₗ[K] (I → K) where
  toFun x j := constantCoeff (x j).im
  map_add' x y := by ext j; simp
  map_smul' a x := by
    ext j
    simp [Pi.smul_apply,QuadraticAlgebra.im_smul,smul_eq_C_mul]

def first (q : P K) (I : Type) (i : Fin 5) : (I → A q) →ₗ[K] (I → K) where
  toFun x j := constantCoeff (pderiv i (x j).re)
  map_add' x y := by ext j; simp
  map_smul' a x := by
    ext j
    simp [Pi.smul_apply,QuadraticAlgebra.re_smul,smul_eq_C_mul,pderiv_mul]

@[simp] theorem read_apply (x : I → A q) (j : I) :
    read q I x j = constantCoeff (x j).im := rfl

@[simp] theorem first_apply (x : I → A q) (i : Fin 5) (j : I) :
    first q I i x j = constantCoeff (pderiv i (x j).re) := rfl

theorem xi_re (x : I → A q) (i : Fin 5) (j : I) :
    ((xi q i • x) j).re = X i * (x j).re := by
  simp [xi,Pi.smul_apply,smul_eq_mul,QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.re_mul]

theorem xi_im (x : I → A q) (i : Fin 5) (j : I) :
    ((xi q i • x) j).im = X i * (x j).im := by
  simp [xi,Pi.smul_apply,smul_eq_mul,QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.im_mul]

theorem T_re (x : I → A q) (j : I) : ((T q • x) j).re = q * (x j).im := by
  simp [T,Pi.smul_apply,smul_eq_mul,QuadraticAlgebra.omega,QuadraticAlgebra.re_mul]

theorem T_im (x : I → A q) (j : I) : ((T q • x) j).im = (x j).re := by
  simp [T,Pi.smul_apply,smul_eq_mul,QuadraticAlgebra.omega,QuadraticAlgebra.im_mul]

theorem min_vanish (h : MinimalKernel N) (hx : x ∈ N) (he : read q I x = 0) :
    x ∈ vanishes q I Finset.univ := by
  intro j
  have hi : constantCoeff (x j).im = 0 := congrFun he j
  simp [omit_all,h x hx j,hi]

theorem minimal_read_T (h : MinimalKernel N) (hx : x ∈ N) :
    read q I (T q • x) = 0 := by
  ext j
  rw [read_apply,T_im,h x hx j]
  rfl

theorem expand_zero (h : MinimalKernel N) (sep : Separated 5 N)
    (hx : x ∈ N) (he : read q I x = 0) :
    ∃ y : Fin 5 → I → A q, (∀ i, y i ∈ N) ∧ ∑ i, xi q i • y i = x :=
  sep Finset.univ (by simp) _ hx (min_vanish h hx he)

theorem expand_forms (hq : Pure 2 q) (gr : Graded w N) (h : MinimalKernel N)
    (sep : Separated 5 N) (hx : x ∈ N) (fx : Form w n x) (he : read q I x = 0) :
    ∃ y : Fin 5 → I → A q, (∀ i, y i ∈ N) ∧ (∀ i, Form w (n-1) (y i)) ∧
      ∑ i, xi q i • y i = x := by
  obtain ⟨y,hy,eq⟩ := expand_zero h sep hx he
  refine ⟨fun i => cut w (n-1) (y i),fun i => gr _ _ (hy i),fun i => form_cut _ _ _,?_⟩
  have ht := congrArg (cut w n) eq
  rw [form_iff.mp fx,map_sum] at ht
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
  ext j : 1
  change xi q i * layer (n-1-w j) _ = layer (n-w j) (xi q i * _)
  rw [mul_comm (xi q i),mul_comm (xi q i),layer_mul hq _ _
    (hom_of_poly (pure_nat (isHomogeneous_X K i))),show n-w j-((1:ℕ):ℤ) = n-1-w j by omega]

theorem expand_T (hq : Pure 2 q) (gr : Graded w N) (h : MinimalKernel N)
    (sep : Separated 5 N) (hx : x ∈ N) (fx : Form w n x) :
    ∃ y : Fin 5 → I → A q, (∀ i, y i ∈ N) ∧ (∀ i, Form w n (y i)) ∧
      ∑ i, xi q i • y i = T q • x := by
  simpa only [add_sub_cancel_left,show 1+n-1=n by omega] using
    expand_forms hq gr h sep (N.smul_mem _ hx) (fx.smul hom_T hq) (minimal_read_T h hx)

#print axioms expand_zero
#print axioms expand_T
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
