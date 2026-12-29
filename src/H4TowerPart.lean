import H4TowerGrade

/-! # T² = q の次数分解と、生成元の次数をずらした自由加群 -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I : Type} {m n : ℤ}

def layer (n : ℤ) : A q →+ A q where
  toFun x := ⟨part n x.re,part (n-1) x.im⟩
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def Hom (n : ℤ) (x : A q) : Prop := layer n x = x

theorem hom_iff {x : A q} : Hom n x ↔ Pure n x.re ∧ Pure (n-1) x.im :=
  ⟨fun h => ⟨congrArg QuadraticAlgebra.re h,congrArg QuadraticAlgebra.im h⟩,
    fun ⟨hr,hi⟩ => QuadraticAlgebra.ext hr hi⟩

theorem hom_layer (n : ℤ) (x : A q) : Hom n (layer n x) :=
  hom_iff.mpr ⟨pure_part _ _,pure_part _ _⟩

theorem Hom.neg_degree {x : A q} (h : Hom n x) (hn : n < 0) : x = 0 := by
  obtain ⟨hr,hi⟩ := hom_iff.mp h
  exact QuadraticAlgebra.ext (hr.neg_degree hn) (hi.neg_degree (by omega))

theorem layer_mul (hq : Pure 2 q) (n : ℤ) (x : A q) {y : A q} (hy : Hom m y) :
    layer n (x*y) = layer (n-m) x * y := by
  obtain ⟨hr,hi⟩ := hom_iff.mp hy
  apply QuadraticAlgebra.ext
  · change part n (x.re*y.re + q*x.im*y.im) =
      part (n-m) x.re*y.re + q*part (n-m-1) x.im*y.im
    rw [map_add,part_mul _ _ hr,mul_comm q x.im,mul_assoc x.im,
      part_mul _ _ (hq.mul hi),show n-(2+(m-1)) = n-m-1 by omega]
    ring
  · change part (n-1) (x.re*y.im + x.im*y.re + 0*x.im*y.im) =
      part (n-m) x.re*y.im + part (n-m-1) x.im*y.re + 0*part (n-m-1) x.im*y.im
    rw [zero_mul,zero_mul,zero_mul,zero_mul,add_zero,add_zero,map_add,part_mul _ _ hi,
      part_mul _ _ hr,show n-1-(m-1) = n-m by omega,show n-1-m = n-m-1 by omega]

theorem Hom.mul {x y : A q} (hx : Hom n x) (hy : Hom m y) (hq : Pure 2 q) :
    Hom (n+m) (x*y) := by
  unfold Hom
  rw [layer_mul hq _ _ hy,add_sub_cancel_right,hx]

theorem hom_of_poly {p : P K} (h : Pure n p) :
    Hom n (algebraMap (P K) (A q) p) := by
  apply hom_iff.mpr
  rw [QuadraticAlgebra.algebraMap_eq]
  exact ⟨h,show Pure _ 0 from map_zero _⟩

abbrev T (q : P K) : A q := QuadraticAlgebra.omega

theorem hom_T : Hom 1 (T q) := by
  apply hom_iff.mpr
  change Pure 1 (0 : P K) ∧ Pure (1-1) (1 : P K)
  rw [sub_self]
  exact ⟨map_zero _,pure_nat (isHomogeneous_one _ _)⟩

def cut (w : I → ℕ) (n : ℤ) : (I → A q) →+ (I → A q) where
  toFun x i := layer (n-w i) (x i)
  map_zero' := by ext i : 1; exact map_zero _
  map_add' x y := by ext i : 1; exact map_add _ _ _

def Form (w : I → ℕ) (n : ℤ) (x : I → A q) : Prop := ∀ i, Hom (n-w i) (x i)

variable {w : I → ℕ} {x : I → A q}

theorem form_iff : Form w n x ↔ cut w n x = x :=
  ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem form_cut (w : I → ℕ) (n : ℤ) (x : I → A q) :
    Form w n (cut w n x) := fun i => hom_layer _ _

theorem Form.neg_degree (h : Form w n x) (hn : n < 0) : x = 0 :=
  funext fun i => (h i).neg_degree (by omega)

theorem Form.smul {r : A q} (h : Form w m x) (hr : Hom n r) (hq : Pure 2 q) :
    Form w (n+m) (r • x) := by
  intro i
  rw [show n+m-(w i:ℤ) = n+(m-w i) by omega]
  exact hr.mul (h i) hq

theorem cut_smul (hq : Pure 2 q) (h : Form w m x) (n : ℤ) (r : A q) :
    cut w n (r • x) = (layer (n-m) r) • x := by
  ext i : 1
  change layer (n-w i) (r*x i) = layer (n-m) r*x i
  rw [layer_mul hq _ _ (h i),show n-w i-(m-w i) = n-m by omega]

theorem cut_sum [Fintype I] (w : I → ℕ) (x : I → A q) :
    ∃ N : ℕ, ∑ i ∈ Finset.range (N+1), cut w i x = x := by
  let d i := w i + 1 + ((x i).re.totalDegree + (x i).im.totalDegree)
  let N := Finset.univ.sup d
  refine ⟨N,?_⟩
  ext j : 1
  have bd : d j ≤ N := Finset.le_sup (f:=d) (Finset.mem_univ j)
  unfold d at bd
  rw [Finset.sum_apply]
  apply QuadraticAlgebra.ext
  · change QuadraticAlgebra.reₗ q 0 _ = _
    rw [map_sum]
    exact part_sum (w j) N _ (by omega)
  · change QuadraticAlgebra.imₗ q 0 _ = _
    rw [map_sum]
    have he : ∀ i : ℕ, (i:ℤ)-w j-1 = i-((w j+1:ℕ):ℤ) := fun i => by omega
    change ∑ i ∈ Finset.range (N+1), part ((i:ℤ)-w j-1) (x j).im = _
    simp_rw [he]
    exact part_sum _ _ _ (by omega)

#print axioms layer_mul
#print axioms cut_smul
#print axioms cut_sum
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
