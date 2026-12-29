import H4TowerSplit
import H4TowerExact

/-! # 特殊化した生成元の最高次数での読み取り -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}

variable (h : Ready w N)


theorem level_term (fx : Form w n x) (j : I) (e : n = (w j:ℤ)+1) :
    (x j).im = C (read q I x j) := by
  have f := (hom_iff.mp (fx j)).2
  rw [show n-w j-1=0 by omega] at f
  exact f.eq_const

theorem term_below (m : MinimalKernel N) (hx : x ∈ N) (fx : Form w n x)
    (j : I) (e : n < (w j:ℤ)+1) : x j = 0 := by
  obtain ⟨hr,hi⟩ := hom_iff.mp (fx j)
  apply QuadraticAlgebra.ext
  · by_cases eq : n - w j = 0
    · rw [eq] at hr
      rw [hr.eq_const,m _ hx j,map_zero]
      rfl
    exact hr.neg_degree (by omega)
  exact hi.neg_degree (by omega)

def topIm (q : P K) (w : I → ℕ) (n : ℤ) (t : Fin 4 → K) : (I → R q) →+ (I → K) where
  toFun x j := if n = (w j:ℤ)+1 then eval t (x j).im else 0
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp; split <;> simp

def Ready.variablePart (h : Ready w N) (n : ℤ) (t : Fin 4 → K) : End K (level w N n) :=
  ∑ i, t i • h.action n i.succ

def Ready.pencil (h : Ready w N) (n : ℤ) (t : Fin 4 → K) : End K (level w N n) :=
  h.action n 0 + h.variablePart n t

include h

theorem Ready.level_real (t : Fin 4 → K) (v : level w N n) (j : I)
    (e : n = (w j:ℤ)+1) :
    eval t (dehom (rep v j).re) = (h.pencil n t v).val j := by
  obtain ⟨y,hy,fy,eq⟩ := expand_T h.quad h.graded h.minimal h.sep (rep_mem v).1 (rep_mem v).2
  have hy' (i) : (y i j).im = C ((h.action n i v).val j) := by
    rw [level_term (fy i) j e,read_coeff eq i]
    rfl
  have sum : (rep v j).re = ∑ i, X i * (y i j).im := by
    rw [← T_im (rep v) j,←eq,Finset.sum_apply]
    change QuadraticAlgebra.imₗ q 0 (∑ k, (xi q k • y k) j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => xi_im _ _ _)
  rw [sum,Fin.sum_univ_succ]
  simp only [hy',map_add,map_sum,map_mul,dehom_C,dehom_zero,dehom_succ,map_one,one_mul,
    MvPolynomial.eval_X,MvPolynomial.eval_C,pencil,variablePart,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem Ready.top_atom (t : Fin 4 → K) (v : level w N n) (a : R q) :
    topIm q w n t (a • atOne q I (rep v)) =
      (eval t a.re • v + eval t a.im • h.pencil n t v).val := by
  ext j
  change (if n = (w j:ℤ)+1 then eval t (a * specialize q (rep v j)).im else 0) = _
  split
  · rename_i he
    rw [QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
    change eval t (a.re * dehom (rep v j).im + a.im * dehom (rep v j).re) = _
    rw [map_add,map_mul,map_mul,level_term (rep_mem v).2 j he,rep_read,dehom_C,
      MvPolynomial.eval_C,h.level_real t v j he]
    rfl
  · rename_i he
    change 0 = eval t a.re * v.val j + eval t a.im * (h.pencil n t v).val j
    simp [level_support _ _ he]

#print axioms term_below
#print axioms Ready.top_atom
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
