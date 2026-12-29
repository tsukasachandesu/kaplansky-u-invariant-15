import H4Refined
import Mathlib.RingTheory.Grassmannian
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! ## Fields -/
section
/-! Field-only versions of the Grassmannian lemmas used by Field.lean.
No assumption on the existence of a universal bundle. -/
noncomputable section
open Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] {r : ℕ}

theorem Module.Grassmannian.finrank_toSubmodule (N : Grassmannian K V r) :
    finrank K N.toSubmodule = finrank K V - r := by
  have h := N.rankAtStalk_eq (⊥ : PrimeSpectrum K)
  rw [rankAtStalk_eq_finrank_of_free] at h
  change finrank K (V ⧸ N.toSubmodule) = r at h
  have e := N.toSubmodule.finrank_quotient_add_finrank
  rw [h] at e
  omega

namespace LinearEquiv
def moveGrass (e : V ≃ₗ[K] W) (N : Grassmannian K V r) : Grassmannian K W r where
  toSubmodule := N.toSubmodule.map e.toLinearMap
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_finrank_of_free]
    have a := N.rankAtStalk_eq (⊥ : PrimeSpectrum K)
    rw [rankAtStalk_eq_finrank_of_free] at a
    change finrank K (W ⧸ N.toSubmodule.map e.toLinearMap) = r
    change finrank K (V ⧸ N.toSubmodule) = r at a
    have b := N.toSubmodule.finrank_quotient_add_finrank
    rw [a] at b
    have c := (N.toSubmodule.map e.toLinearMap).finrank_quotient_add_finrank
    rw [e.finrank_map_eq, ← e.finrank_eq] at c
    omega

def grassmannianCongr (e : V ≃ₗ[K] W) : Grassmannian K V r ≃ Grassmannian K W r where
  toFun := e.moveGrass
  invFun := e.symm.moveGrass
  left_inv N := by
    apply Grassmannian.ext
    change (N.toSubmodule.map e.toLinearMap).map e.symm.toLinearMap = _
    ext x
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
  right_inv N := by
    apply Grassmannian.ext
    change (N.toSubmodule.map e.symm.toLinearMap).map e.toLinearMap = _
    ext x
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

theorem toSubmodule_grassmannianCongr_apply (e : V ≃ₗ[K] W) (N : Grassmannian K V r) :
    (e.grassmannianCongr N).toSubmodule = N.toSubmodule.map e.toLinearMap := rfl

theorem toSubmodule_grassmannianCongr_le_iff {s : ℕ} (e : V ≃ₗ[K] W)
    (N : Grassmannian K V r) (P : Grassmannian K V s) :
    (e.grassmannianCongr N).toSubmodule ≤ (e.grassmannianCongr P).toSubmodule ↔
    N.toSubmodule ≤ P.toSubmodule :=
  Submodule.map_le_map_iff_of_injective e.injective _ _
end LinearEquiv
end
end

/-! ## Polar -/
section
/-!
# 二次形式の係数拡大と全等方条件

標数が 2 でない体上で、任意の可換代数への係数拡大を扱う。
全等方条件の判定は被約性や整域性によらない。
-/

noncomputable section
open QuadraticMap TensorProduct

namespace H4.Orthogonal.OG
universe u v w

variable {K : Type u} [Field K] [NeZero (2 : K)]
  {M : Type v} [AddCommGroup M] [Module K M]

/-- 体上の二次形式を任意の可換代数に拡大する。 -/
def scalarForm (q : QuadraticForm K M) (A : Type w) [CommRing A] [Algebra K A] :
    QuadraticForm A (A ⊗[K] M) :=
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  q.baseChange A

variable {A : Type w} [CommRing A] [Algebra K A]

@[simp]
theorem scalarForm_tmul (q : QuadraticForm K M) (a : A) (x : M) :
    scalarForm q A (a ⊗ₜ[K] x) = algebraMap K A (q x) * a ^ 2 := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  rw [scalarForm, QuadraticForm.baseChange_tmul, Algebra.smul_def, pow_two]

theorem scalarForm_polar (q : QuadraticForm K M) :
    (scalarForm q A).polarBilin = LinearMap.BilinForm.baseChange A q.polarBilin := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let : Invertible (2 : A) :=
    (Invertible.map (algebraMap K A) 2).copy 2 (map_ofNat _ _).symm
  exact QuadraticForm.polarBilin_baseChange q

/-- 可換代数上でも、2 が単元ならば、極形式に関する全等方性は
二次形式の制限が恒等的に零であることと同値。 -/
theorem isotropic_iff (q : QuadraticForm K M) (N : Submodule A (A ⊗[K] M)) :
    N ≤ (LinearMap.BilinForm.baseChange A q.polarBilin).orthogonal N ↔
      ∀ x ∈ N, scalarForm q A x = 0 := by
  rw [← scalarForm_polar]
  constructor
  · intro h x hx
    have hs : (scalarForm q A).polarBilin x x = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp (h hx) x hx
    rw [polarBilin_apply_apply, polar_self, nsmul_eq_mul, Nat.cast_ofNat] at hs
    have h₂ : IsUnit (2 : A) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map (algebraMap K A)
    exact h₂.mul_right_eq_zero.mp hs
  · intro h y hy
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro x hx
    rw [polarBilin_apply_apply, polar, h _ (N.add_mem hx hy), h _ hx, h _ hy]
    simp

end H4.Orthogonal.OG
end
end

/-! ## Field -/
section
/-!
# 体値点と全等方部分空間

前版の `OGr` は部分空間の次元を添字とする。Grassmannian が用いる商の階数
はその余次元になる。ここでは底体上と任意の拡大体上で、この二通りの記述を
同一視し、普遍部分束のファイバーが元の部分空間を復元することを示す。
-/

noncomputable section
open Module TensorProduct QuadraticMap

namespace H4.Orthogonal.OG

variable {K : Type} [Field K] {n r s : ℕ}

/-- 商の階数による表示への変換。 -/
def asQuotient {q : Form K n} (W : OGr q r) : Grassmannian K (Vec K n) (n-r) where
  toSubmodule := W.U
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_finrank_of_free]
    change finrank K (Vec K n ⧸ W.U) = n-r
    have h := W.U.finrank_quotient_add_finrank
    rw [W.dim, show finrank K (Vec K n) = n by simp [Vec]] at h
    omega

/-- 等方条件を二次形式の言葉で保ったまま、添字を変換する。 -/
def quotientEquiv (q : Form K n) (hr : r ≤ n) :
    OGr q r ≃ {N : Grassmannian K (Vec K n) (n-r) // ∀ x ∈ N.toSubmodule, q x = 0} where
  toFun W := ⟨asQuotient W, W.iso⟩
  invFun N := ⟨N.1.toSubmodule, by
    rw [N.1.finrank_toSubmodule, show finrank K (Vec K n) = n by simp [Vec]]
    omega, N.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Grassmannian.ext rfl)

variable [NeZero (2 : K)]

/-- 係数拡大した二次形式と両立する座標変換による、全等方部分空間の対応。 -/
def equivOfCoordinates (q : Form K n) {L : Type} [Field L] [Algebra K L]
    (qL : Form L n) (e : Vec L n ≃ₗ[L] L ⊗[K] Vec K n)
    (he : ∀ x, scalarForm q L (e x) = qL x) (hr : r ≤ n) :
    OGr qL r ≃ {N : Grassmannian L (L ⊗[K] Vec K n) (n-r) //
      N.toSubmodule ≤ (LinearMap.BilinForm.baseChange L q.polarBilin).orthogonal N.toSubmodule} := by
  refine (quotientEquiv qL hr).trans (Equiv.subtypeEquiv e.grassmannianCongr ?_)
  intro N
  rw [isotropic_iff, LinearEquiv.toSubmodule_grassmannianCongr_apply]
  constructor
  · intro h
    rintro _ ⟨x, hx, rfl⟩
    exact (he x).trans (h x hx)
  · intro h x hx
    exact (he x).symm.trans (h _ ⟨x, hx, rfl⟩)

/-- 底体上の対応。K ⊗[K] V と V の標準同型を使う。 -/
def fieldEquiv (q : Form K n) (hr : r ≤ n) :
    OGr q r ≃ {N : Grassmannian K (K ⊗[K] Vec K n) (n-r) //
      N.toSubmodule ≤ (LinearMap.BilinForm.baseChange K q.polarBilin).orthogonal N.toSubmodule} :=
  equivOfCoordinates q q (TensorProduct.lid K (Vec K n)).symm
    (by intro x; simp) hr

/-- 体値点に対応する核は、もとの部分空間を 1 ⊗ x で移したもの。 -/
theorem fieldEquiv_submodule (q : Form K n) (hr : r ≤ n) (W : OGr q r) :
    (fieldEquiv q hr W).1.toSubmodule =
      W.U.map (TensorProduct.lid K (Vec K n)).symm.toLinearMap :=
  LinearEquiv.toSubmodule_grassmannianCongr_apply (TensorProduct.lid K (Vec K n)).symm
    (asQuotient W)

/-- 体値点の核に属することを、もとの座標で判定する。 -/
theorem fieldEquiv_mem_iff (q : Form K n) (hr : r ≤ n) (W : OGr q r)
    (z : K ⊗[K] Vec K n) :
    z ∈ (fieldEquiv q hr W).1.toSubmodule ↔ TensorProduct.lid K (Vec K n) z ∈ W.U := by
  rw [fieldEquiv_submodule, Submodule.mem_map_equiv]
  rfl

/-- 部分空間の包含を保存かつ反映する。 -/
theorem fieldEquiv_le_iff (q : Form K n) (hr : r ≤ n) (hs : s ≤ n)
    (W : OGr q r) (Z : OGr q s) :
    (fieldEquiv q hr W).1.toSubmodule ≤ (fieldEquiv q hs Z).1.toSubmodule ↔ W.U ≤ Z.U :=
  LinearEquiv.toSubmodule_grassmannianCongr_le_iff
    (TensorProduct.lid K (Vec K n)).symm (asQuotient W) (asQuotient Z)

section Extension

variable (q : Form K n) (L : Type) [Field L] [Algebra K L]

/-- 係数を L に拡大し、L ⊗[K] Kⁿ を標準座標 Lⁿ で表示した二次形式。 -/
def extendForm : Form L n :=
  (scalarForm q L).comp (TensorProduct.piScalarRight K L L (Fin n)).symm.toLinearMap

theorem extendForm_tmul (a : L) (x : Vec K n) :
    extendForm q L (fun i ↦ x i • a) = algebraMap K L (q x) * a ^ 2 := by
  let e := TensorProduct.piScalarRight K L L (Fin n)
  have h : e (a ⊗ₜ[K] x) = (fun i ↦ x i • a) := by simp [e]
  change scalarForm q L (e.symm (fun i ↦ x i • a)) = _
  rw [← h, e.symm_apply_apply, scalarForm_tmul]

@[simp]
theorem extendForm_map (x : Vec K n) :
    extendForm q L (fun i ↦ algebraMap K L (x i)) = algebraMap K L (q x) := by
  simpa [Algebra.smul_def] using extendForm_tmul q L 1 x

@[simp]
theorem extendForm_self : extendForm q K = q := by
  apply QuadraticMap.ext
  intro x
  simpa using extendForm_map q K x

/-- 拡大体 L 上の全等方部分空間とスキームの L 値点の代数的表示との同一視。 -/
def extensionEquiv (hr : r ≤ n) :
    OGr (extendForm q L) r ≃ {N : Grassmannian L (L ⊗[K] Vec K n) (n-r) //
      N.toSubmodule ≤ (LinearMap.BilinForm.baseChange L q.polarBilin).orthogonal N.toSubmodule} :=
  equivOfCoordinates q (extendForm q L)
    (TensorProduct.piScalarRight K L L (Fin n)).symm (fun _ ↦ rfl) hr

theorem extensionEquiv_submodule (hr : r ≤ n) (W : OGr (extendForm q L) r) :
    (extensionEquiv q L hr W).1.toSubmodule =
      W.U.map (TensorProduct.piScalarRight K L L (Fin n)).symm.toLinearMap :=
  LinearEquiv.toSubmodule_grassmannianCongr_apply
    (TensorProduct.piScalarRight K L L (Fin n)).symm (asQuotient W)

theorem extensionEquiv_mem_iff (hr : r ≤ n) (W : OGr (extendForm q L) r)
    (z : L ⊗[K] Vec K n) :
    z ∈ (extensionEquiv q L hr W).1.toSubmodule ↔
      TensorProduct.piScalarRight K L L (Fin n) z ∈ W.U := by
  rw [extensionEquiv_submodule, Submodule.mem_map_equiv]
  rfl

theorem extensionEquiv_le_iff (hr : r ≤ n) (hs : s ≤ n)
    (W : OGr (extendForm q L) r) (Z : OGr (extendForm q L) s) :
    (extensionEquiv q L hr W).1.toSubmodule ≤ (extensionEquiv q L hs Z).1.toSubmodule ↔
      W.U ≤ Z.U :=
  LinearEquiv.toSubmodule_grassmannianCongr_le_iff
    (TensorProduct.piScalarRight K L L (Fin n)).symm (asQuotient W) (asQuotient Z)

end Extension

end H4.Orthogonal.OG
end
end
