import H4Base
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Topology.NoetherianSpace
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

section
set_option maxHeartbeats 600000
section
/-!
# 加法的特殊化の生成元と関係式

可換環 `R` と準同型 `R → ℤ` を固定する。`ι` を生成元の型、`P` を関係式の
張る部分加群とする。任意のアーベル群への準同型を、特殊化後の生成元の
像と関係式から構成する。係数変更の平坦性は仮定しない。
-/
noncomputable section
open TensorProduct
namespace H4.LM

variable {ι : Type*} {C : Type*} [AddCommGroup C]

section Evaluation

variable (R : Type) [CommRing R] [Algebra R ℤ] (b : ι → C)

/-- 係数を整数に移し、指定された像を加法的に延長する。 -/
def eval : (ι →₀ R) →+ C :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun r => algebraMap R ℤ r • b i
      map_zero' := by rw [map_zero, zero_smul]
      map_add' := fun x y => by rw [map_add, add_smul] }

@[simp] theorem eval_single (i : ι) (r : R) :
    eval R b (Finsupp.single i r) = algebraMap R ℤ r • b i := by
  unfold eval
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem eval_smul (r : R) (x : ι →₀ R) :
    eval R b (r • x) = algebraMap R ℤ r • eval R b x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | single i s =>
    rw [Finsupp.smul_single, eval_single, eval_single, smul_eq_mul, map_mul, smul_smul]

end Evaluation

variable {R : Type} [CommRing R] [Algebra R ℤ] (P : Submodule R (ι →₀ R))

/-- 自由加群の標準生成元を商に移してから係数を整数に変更したもの。 -/
def generator (i : ι) : ((ι →₀ R) ⧸ P) ⊗[R] ℤ :=
  (Submodule.Quotient.mk (Finsupp.single i 1) : (ι →₀ R) ⧸ P) ⊗ₜ[R] (1 : ℤ)

section Extension

variable (b : ι → C) (h : ∀ x ∈ P, eval R b x = 0)

def descend : (ι →₀ R) ⧸ P →+ C :=
  QuotientAddGroup.lift P.toAddSubgroup (eval R b) (fun {x} hx => h x hx)

/-- 関係式を零に送る写像から誘導される、特殊化後の準同型。 -/
def extend : ((ι →₀ R) ⧸ P) ⊗[R] ℤ →+ C :=
  TensorProduct.liftAddHom ((smulAddHom ℤ C).flip.comp (descend P b h)) (by
    intro r y n
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P y
    rw [← Submodule.Quotient.mk_smul]
    change n • eval R b (r • x) = (r • n) • eval R b x
    rw [eval_smul, smul_smul, Algebra.smul_def r n, mul_comm n])

theorem extend_tmul (x : ι →₀ R) (n : ℤ) :
    extend P b h ((Submodule.Quotient.mk x : (ι →₀ R) ⧸ P) ⊗ₜ[R] n) =
    n • eval R b x := rfl

@[simp] theorem extend_generator (i : ι) :
    extend P b h (generator P i) = b i := by
  rw [generator, extend_tmul, eval_single, map_one, one_smul, one_smul]

end Extension

/-- 純テンソルの係数を生成元の外へ出す。 -/
theorem single_tmul (i : ι) (r : R) (n : ℤ) :
    (Submodule.Quotient.mk (Finsupp.single i r) : (ι →₀ R) ⧸ P) ⊗ₜ[R] n =
    (algebraMap R ℤ r * n) • generator P i := by
  have eq : Finsupp.single i r = r • Finsupp.single i (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [eq, Submodule.Quotient.mk_smul, TensorProduct.smul_tmul, Algebra.smul_def r n,
      generator, ← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_id, mul_one]

/-- 特殊化した加群からの加法準同型は生成元上の値で定まる。 -/
theorem tensor_ext (f g : ((ι →₀ R) ⧸ P) ⊗[R] ℤ →+ C)
    (h : ∀ i, f (generator P i) = g (generator P i)) : f = g := by
  apply AddMonoidHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul y n =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P y
    induction x using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, zero_tmul, map_zero, map_zero]
    | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, add_tmul, map_add, map_add, hu, hv]
    | single i r => rw [single_tmul, map_zsmul, map_zsmul, h]

end H4.LM
end
end

section
/-! # Lazard 環と加法的形式群則。v2 の Lazard と IntegralChange から抽出。 -/
noncomputable section

end
end

section
/-!
# Levine–Morel のサイクル表示と加法的特殊化

Levine, Algebraic cobordism (ICM 2002), §3. 次元、切断、形式群則を
一つの部分加群の生成元として同時に課す。次数を忘れた全群を扱う。
基礎体上のスキームによるデータは LMScheme で与える。
-/
noncomputable section
open TensorProduct
namespace H4.LM
universe u v
def Λ := Lazard.L
instance instRing : CommRing Λ := inferInstanceAs (CommRing Lazard.L)
instance instAug : Algebra Λ ℤ := Lazard.intAlgebra

/-- 一つの標的に対する滑らかな射影的生成元と、その上の直線束。 -/
structure System where
  Obj : Type u
  B : Obj → Type v
  dim : Obj → ℕ
  tensor : ∀ {Y}, B Y → B Y → B Y
  iso : (Σ Y, List (B Y)) → (Σ Y, List (B Y)) → Prop
  excess : ∀ Y, List (B Y) → Prop
  cut : ∀ Y, B Y → List (Σ D, B Y → B D) → Prop

namespace System
variable (S : System.{u,v})
abbrev Word := Σ Y, List (S.B Y)
abbrev Parts (Y : S.Obj) := List (Σ D, S.B Y → S.B D)
abbrev Free := S.Word →₀ Λ

def bare (Y : S.Obj) : S.Word := ⟨Y, []⟩
def weight (w : S.Word) : ℤ := (S.dim w.1 : ℤ) - w.2.length
def basis (w : S.Word) : S.Free := Finsupp.single w 1
def onPart {Y : S.Obj} (t : List (S.B Y)) (d : Σ D, S.B Y → S.B D) : S.Word :=
  ⟨d.1, t.map d.2⟩

def mixed {Y : S.Obj} (l m : S.B Y) (t : List (S.B Y)) (i j : ℕ) : S.Word :=
  ⟨Y, List.replicate i l ++ List.replicate j m ++ t⟩

/-- The universal coefficient, including both pure axes and the origin. -/
def a (i j : ℕ) : Λ :=
  MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) Lazard.U

theorem aug_a (i j : ℕ) :
    algebraMap Λ ℤ (a i j) =
      (if i = 1 ∧ j = 0 then 1 else 0) + (if i = 0 ∧ j = 1 then 1 else 0) := by
  let n : Lazard.Exp := Finsupp.single 0 i + Finsupp.single 1 j
  have e₀ : n = Finsupp.single 0 1 ↔ i = 1 ∧ j = 0 := by
    constructor
    · intro h
      exact ⟨by simpa [n] using DFunLike.congr_fun h 0,
        by simpa [n] using DFunLike.congr_fun h 1⟩
    · rintro ⟨rfl,rfl⟩
      simp [n]
  have e₁ : n = Finsupp.single 1 1 ↔ i = 0 ∧ j = 1 := by
    constructor
    · intro h
      exact ⟨by simpa [n] using DFunLike.congr_fun h 0,
        by simpa [n] using DFunLike.congr_fun h 1⟩
    · rintro ⟨rfl,rfl⟩
      simp [n]
  change Lazard.toZ (MvPowerSeries.coeff n Lazard.U) = _
  rw [← MvPowerSeries.coeff_map, Lazard.toZ_spec, FormalGroup.𝔾ₐ_toPowerSeries,
    map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  simp only [e₀, e₁]

/-- The extra index 1 is retained also for dimension zero. -/
def series {Y : S.Obj} (l m : S.B Y) (t : List (S.B Y)) : S.Free :=
  ∑ i ∈ Finset.range (S.dim Y + 2), ∑ j ∈ Finset.range (S.dim Y + 2),
    a i j • S.basis (S.mixed l m t i j)

def fiberSum {Y : S.Obj} (ds : S.Parts Y) (t : List (S.B Y)) : S.Free :=
  (ds.map fun d => S.basis (S.onPart t d)).sum

/-- Disconnected smooth zero schemes give sums. The empty one gives zero. -/
inductive Relation : S.Free → Prop
  | iso {w w'} : S.iso w w' → Relation (S.basis w - S.basis w')
  | perm {Y} {t t' : List (S.B Y)} : t.Perm t' →
      Relation (S.basis ⟨Y,t⟩ - S.basis ⟨Y,t'⟩)
  | dim {Y} {t : List (S.B Y)} : S.dim Y < t.length ∨ S.excess Y t →
      Relation (S.basis ⟨Y,t⟩)
  | sect {Y} {l : S.B Y} {ds : S.Parts Y} (t : List (S.B Y)) : S.cut Y l ds →
      Relation (S.basis ⟨Y,l :: t⟩ - S.fiberSum ds t)
  | law {Y} (l m : S.B Y) (t : List (S.B Y)) :
      Relation (S.basis ⟨Y,S.tensor l m :: t⟩ - S.series l m t)

def P : Submodule Λ S.Free := Submodule.span Λ {x | S.Relation x}
abbrev Omega := S.Free ⧸ S.P
abbrev Plus := S.Omega ⊗[Λ] ℤ
def cl (w : S.Word) : S.Omega := Submodule.Quotient.mk (S.basis w)
def gen (w : S.Word) : S.Plus := generator S.P w

theorem vanishes {x : S.Free} (h : S.Relation x) : S.P.mkQ x = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span h)

theorem dim_zero {Y : S.Obj} {t : List (S.B Y)} (h : S.dim Y < t.length) :
    S.cl ⟨Y,t⟩ = 0 := S.vanishes (.dim (.inl h))

theorem mixed_zero {Y : S.Obj} (l m : S.B Y) (t : List (S.B Y)) (i j : ℕ)
    (h : S.dim Y < i + j + t.length) : S.cl (S.mixed l m t i j) = 0 := by
  apply S.dim_zero
  simpa [mixed, Nat.add_assoc] using h

theorem formal_law {Y : S.Obj} (l m : S.B Y) (t : List (S.B Y)) :
    S.cl ⟨Y,S.tensor l m :: t⟩ =
      ∑ i ∈ Finset.range (S.dim Y + 2), ∑ j ∈ Finset.range (S.dim Y + 2),
        a i j • S.cl (S.mixed l m t i j) := by
  have h := S.vanishes (.law l m t)
  rw [map_sub, sub_eq_zero] at h
  have aux (r : Λ) (w : S.Word) : S.P.mkQ (r • S.basis w) = r • S.cl w :=
    map_smul S.P.mkQ r (S.basis w)
  simp only [series, map_sum, aux] at h
  exact h

variable {C : Type*} [AddCommGroup C]

@[simp] theorem eval_basis (b : S.Word → C) (w : S.Word) :
    eval Λ b (S.basis w) = b w := by simp [basis]

theorem eval_series (b : S.Word → C) {Y : S.Obj} (l m : S.B Y) (t : List (S.B Y)) :
    eval Λ b (S.series l m t) = b ⟨Y,l :: t⟩ + b ⟨Y,m :: t⟩ := by
  have aux (r : Λ) (w : S.Word) : eval Λ b (r • S.basis w) = algebraMap Λ ℤ r • b w :=
    (eval_smul Λ b r (S.basis w)).trans (congrArg _ (S.eval_basis b w))
  simp only [series, map_sum, aux, aug_a, add_smul,
    ite_smul, zero_smul, one_smul, Finset.sum_add_distrib]
  simp [ite_and, mixed]

theorem eval_fiber (b : S.Word → C) {Y : S.Obj} (ds : S.Parts Y) (t : List (S.B Y)) :
    eval Λ b (S.fiberSum ds t) = (ds.map fun d => b (S.onPart t d)).sum := by
  induction ds with
  | nil => simp [fiberSum]
  | cons d ds ih => simp [fiberSum] at ih ⊢; exact ih

/-- Additive relations, now with no Lazard coefficients. -/
structure Additive (b : S.Word → C) : Prop where
  iso : ∀ {w w'}, S.iso w w' → b w = b w'
  perm : ∀ {Y} {t t' : List (S.B Y)}, t.Perm t' → b ⟨Y,t⟩ = b ⟨Y,t'⟩
  dim : ∀ {Y} {t : List (S.B Y)}, S.dim Y < t.length ∨ S.excess Y t → b ⟨Y,t⟩ = 0
  sect : ∀ {Y} {l : S.B Y} {ds : S.Parts Y} (t : List (S.B Y)), S.cut Y l ds →
    b ⟨Y,l :: t⟩ = (ds.map fun d => b (S.onPart t d)).sum
  law : ∀ {Y} (l m : S.B Y) (t : List (S.B Y)),
    b ⟨Y,S.tensor l m :: t⟩ = b ⟨Y,l :: t⟩ + b ⟨Y,m :: t⟩

theorem kills_iff (b : S.Word → C) :
    (∀ x, S.Relation x → eval Λ b x = 0) ↔ S.Additive b := by
  constructor
  · intro h
    constructor
    · intro w w' e
      simpa only [map_sub, eval_basis, sub_eq_zero] using h _ (.iso e)
    · intro Y t t' e
      simpa only [map_sub, eval_basis, sub_eq_zero] using h _ (.perm e)
    · intro Y t e
      simpa only [eval_basis] using h _ (.dim e)
    · intro Y l ds t e
      simpa only [map_sub, eval_basis, eval_fiber, sub_eq_zero] using h _ (.sect t e)
    · intro Y l m t
      simpa only [map_sub, eval_basis, eval_series, sub_eq_zero] using h _ (.law l m t)
  · intro h x hx
    cases hx with
    | iso e => rw [map_sub, eval_basis, eval_basis, h.iso e, sub_self]
    | perm e => rw [map_sub, eval_basis, eval_basis, h.perm e, sub_self]
    | dim e => rw [eval_basis, h.dim e]
    | sect t e => rw [map_sub, eval_basis, eval_fiber, h.sect t e, sub_self]
    | law l m t => rw [map_sub, eval_basis, eval_series, h.law, sub_self]

theorem kills_span (b : S.Word → C) (h : S.Additive b) :
    ∀ x ∈ S.P, eval Λ b x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact (S.kills_iff b).mpr h y hy
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [eval_smul, hx, smul_zero]

def lift (b : S.Word → C) (h : S.Additive b) : S.Plus →+ C :=
  extend S.P b (S.kills_span b h)

@[simp] theorem lift_gen (b : S.Word → C) (h : S.Additive b) (w : S.Word) :
    S.lift b h (S.gen w) = b w := extend_generator _ _ _ _

theorem hom_ext (f g : S.Plus →+ C) (h : ∀ w, f (S.gen w) = g (S.gen w)) : f = g :=
  tensor_ext _ _ _ h

def spec : S.Omega →+ S.Plus := (TensorProduct.mk Λ S.Omega ℤ).flip 1 |>.toAddMonoidHom

theorem spec_smul (r : Λ) (z : S.Omega) :
    S.spec (r • z) = algebraMap Λ ℤ r • S.spec z := by
  change (r • z) ⊗ₜ[Λ] (1 : ℤ) = _ • (z ⊗ₜ[Λ] (1 : ℤ))
  erw [TensorProduct.smul_tmul (R := Λ) r z (1 : ℤ), Algebra.smul_def, ← TensorProduct.tmul_smul, zsmul_eq_mul,
    Int.cast_id]

theorem eval_gen (x : S.Free) :
    eval Λ S.gen x = S.spec (S.P.mkQ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single i r =>
    rw [eval_single]
    change _ = (Submodule.Quotient.mk (Finsupp.single i r) : S.Omega) ⊗ₜ[Λ] (1 : ℤ)
    rw [single_tmul, mul_one]; rfl

theorem gen_additive : S.Additive S.gen := by
  apply (S.kills_iff _).mp
  intro x hx
  rw [eval_gen, S.vanishes hx, map_zero]

end System
end H4.LM
end
end

section
/-!
# 増大イデアルによる商と整数への係数変更

幾何学的仮定なしに、増大イデアルの生成元を与え、
任意の加群でテンソル積と商との間の同型を構成する。
-/
noncomputable section
open TensorProduct MvPowerSeries
namespace H4.LM

def augmentation : Λ →+* ℤ := Lazard.toZ
abbrev augIdeal : Ideal Λ := RingHom.ker augmentation

def lc (n : Lazard.Exp) : Λ := coeff n Lazard.U

def defect (n : Lazard.Exp) : Λ :=
  lc n - (augmentation (lc n) : ℤ)

theorem augIdeal_eq : augIdeal = Ideal.span (Set.range defect) := by
  let J := Ideal.span (Set.range defect)
  let π : Λ →+* Λ ⧸ J := Ideal.Quotient.mk J
  let ι := Int.castRingHom (Λ ⧸ J)
  have h : π = ι.comp augmentation := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show MvPolynomial.C z = (z : Lazard.Poly) from map_intCast _ _,
        map_intCast, map_intCast]
    · intro n
      change π (lc n) = ι (augmentation (lc n))
      change π (lc n) = ((augmentation (lc n) : ℤ) : Λ ⧸ J)
      rw [← map_intCast π]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self n))
  apply le_antisymm
  · intro a ha
    change augmentation a = 0 at ha
    change a ∈ J
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π a = 0
    rw [h, RingHom.comp_apply, ha, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change augmentation (defect n) = 0
    rw [defect, map_sub, map_intCast, Int.cast_id, sub_self]

def aug : Λ →ₐ[Λ] ℤ := Algebra.ofId Λ ℤ

theorem aug_surjective : Function.Surjective aug :=
  fun n => ⟨(n : Λ), by rw [map_intCast, Int.cast_id]⟩

def residue : (Λ ⧸ augIdeal) ≃ₐ[Λ] ℤ :=
  Ideal.quotientKerAlgEquivOfSurjective (f := aug) aug_surjective

variable (M : Type*) [AddCommGroup M] [Module Λ M]

def quotientEquiv :
    M ⊗[Λ] ℤ ≃ₗ[Λ] M ⧸ (augIdeal • (⊤ : Submodule Λ M)) :=
  (TensorProduct.congr (LinearEquiv.refl Λ M) residue.symm.toLinearEquiv).trans
    (TensorProduct.tensorQuotEquivQuotSMul M augIdeal)

theorem quotientEquiv_one (x : M) :
    quotientEquiv M (x ⊗ₜ[Λ] (1 : ℤ)) = Submodule.Quotient.mk x := by
  rw [quotientEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  change TensorProduct.tensorQuotEquivQuotSMul M augIdeal (x ⊗ₜ[Λ] residue.symm 1) = _
  rw [map_one]
  exact Eq.symm <| (LinearEquiv.symm_apply_eq _).mp
    (TensorProduct.tensorQuotEquivQuotSMul_symm_mk augIdeal x)

theorem specialization_exact (x : M) :
    x ⊗ₜ[Λ] (1 : ℤ) = 0 ↔ x ∈ augIdeal • (⊤ : Submodule Λ M) := by
  rw [← (quotientEquiv M).map_eq_zero_iff, quotientEquiv_one, Submodule.Quotient.mk_eq_zero]

theorem specialization_onto : Function.Surjective (fun x : M => x ⊗ₜ[Λ] (1 : ℤ)) := by
  intro z
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (quotientEquiv M z)
  exact ⟨x, (quotientEquiv M).injective ((quotientEquiv_one M x).trans hx)⟩

end H4.LM
end

noncomputable section
namespace H4.LM.System
variable (S : System) (C : Type*) [AddCommGroup C]

/-- 特殊化した群から任意のアーベル群への準同型は、加法的な関係を
満たす生成元の像と一対一に対応する。 -/
def additiveUniversal : (S.Plus →+ C) ≃ {b : S.Word → C // S.Additive b} where
  toFun f := ⟨fun w => f (S.gen w), by
    constructor
    · intro w w' e
      exact congrArg f (S.gen_additive.iso e)
    · intro Y t t' e
      exact congrArg f (S.gen_additive.perm e)
    · intro Y t e
      rw [S.gen_additive.dim e, map_zero]
    · intro Y l ds t e
      rw [S.gen_additive.sect t e, AddMonoidHom.map_list_sum, List.map_map]
      rfl
    · intro Y l m t
      rw [S.gen_additive.law, map_add]⟩
  invFun b := S.lift b.1 b.2
  left_inv f := S.hom_ext _ _ (fun w => S.lift_gen _ _ w)
  right_inv b := Subtype.ext (funext (fun w => S.lift_gen _ _ w))

end H4.LM.System
end
end

section
/-! ## v2 の CycleSpread から取り出した整係数 Chow 群の定義 -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
namespace H4.Generic.Cycles
universe u
variable {T : Scheme.{u}}
end H4.Generic.Cycles
end
end

section
/-!
# 整係数での比較写像と逆写像

Levine–Morel §4.5. 比較同型、生成性、解消の独立性、主因子の消滅を導く。
-/
noncomputable section
open AlgebraicGeometry H4.Generic.Cycles
namespace H4.LM.System
universe u v
variable {S : System.{u,v}} {X : Scheme.{0}}

structure Images (S : System.{u,v}) (X : Scheme.{0}) where
  pt : S.Obj → X
  degree : S.Obj → ℤ
  rank : X → ℕ

namespace Images
variable (I : S.Images X)
def push (Y : S.Obj) : H4.Generic.Cycles.Cycle X := Finsupp.single (I.pt Y) (I.degree Y)

structure Models where
  model : X → S.Obj
  image : ∀ x, I.pt (model x) = x
  one : ∀ x, I.degree (model x) = 1

/-- 真に小さい台で、増大写像で残る項の始域は元と同次元。 -/
def Boundary (Y : S.Obj) (e : Λ × S.Obj) : Prop :=
  I.rank (I.pt e.2) < I.rank (I.pt Y) ∧
    (algebraMap Λ ℤ e.1 = 0 ∨ S.dim e.2 = S.dim Y)

def DegreeInput (M : I.Models) : Prop :=
  (∀ Y, I.rank (I.pt Y) ≤ S.dim Y) ∧
  (∀ Y, I.rank (I.pt Y) < S.dim Y → I.degree Y = 0) ∧
  ∀ Y, ∃ (r : Λ) (es : List (Λ × S.Obj)),
    algebraMap Λ ℤ r = I.degree Y ∧ (∀ e ∈ es, I.Boundary Y e) ∧
    S.cl (S.bare Y) = r • S.cl (S.bare (M.model (I.pt Y))) +
      (es.map fun e => e.1 • S.cl (S.bare e.2)).sum

variable {I} (M : I.Models)
def resolve : H4.Generic.Cycles.Cycle X →+ S.Plus :=
  Finsupp.liftAddHom (fun x => (smulAddHom ℤ S.Plus).flip (S.gen (S.bare (M.model x))))

theorem resolve_single (x : X) (d : ℤ) :
    resolve M (Finsupp.single x d) = d • S.gen (S.bare (M.model x)) := by
  unfold resolve
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem resolve_push (h : I.DegreeInput M) (Y : S.Obj) :
    resolve M (I.push Y) = S.gen (S.bare Y) := by
  induction Y using WellFounded.induction
      (measure (fun Y => I.rank (I.pt Y))).wf with
  | h Y ih =>
    obtain ⟨r,es,hr,he,eq⟩ := h.2.2 Y
    have zero : S.spec (es.map fun e => e.1 • S.cl (S.bare e.2)).sum = 0 := by
      rw [AddMonoidHom.map_list_sum]
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hz
      obtain ⟨lt,hcase⟩ := he e hem
      rw [spec_smul]
      rcases hcase with hr0 | hd
      · rw [hr0, zero_smul]
      · have hy := ih e.2 lt
        have lt' : I.rank (I.pt e.2) < S.dim e.2 := by rw [hd]; exact lt_of_lt_of_le lt (h.1 Y)
        rw [push, resolve_single, h.2.1 _ lt', zero_smul] at hy
        change _ • S.gen (S.bare e.2) = 0
        rw [← hy, smul_zero]
    have a := congrArg S.spec eq
    rw [map_add, spec_smul, zero, add_zero, hr] at a
    rw [push, resolve_single]
    exact a.symm

theorem model_independent (h : I.DegreeInput M) (Y : S.Obj) (x : X)
    (hy : I.pt Y = x) (hd : I.degree Y = 1) :
    S.gen (S.bare Y) = S.gen (S.bare (M.model x)) := by
  rw [← resolve_push M h Y, push, hy, hd, resolve_single, one_smul]

end Images

/-- A と L ⊗ A に対する Bertini の定理の帰結。 -/
def Bertini (S : System.{u,v}) : Prop :=
  ∀ (Y : S.Obj) (l : S.B Y), ∃ (a : S.B Y) (ds es : S.Parts Y),
    S.cut Y (S.tensor l a) ds ∧ S.cut Y a es

theorem bare_ext (bt : S.Bertini) {C : Type*} [AddCommGroup C] (f g : S.Plus →+ C)
    (e : ∀ Y, f (S.gen (S.bare Y)) = g (S.gen (S.bare Y))) : f = g := by
  apply S.hom_ext
  suffices ∀ n : ℕ, ∀ (Y : S.Obj) (t : List (S.B Y)), t.length = n →
      f (S.gen ⟨Y,t⟩) = g (S.gen ⟨Y,t⟩) from fun w => this _ _ _ rfl
  intro n
  induction n with
  | zero =>
    intro Y t ht
    rw [List.length_eq_zero_iff.mp ht]
    exact e Y
  | succ n ih =>
    intro Y t ht
    cases t with
    | nil => simp at ht
    | cons l t =>
      have len : t.length = n := Nat.succ.inj ht
      have cuts (b : S.B Y) (ds : S.Parts Y) (h : S.cut Y b ds) :
          f (S.gen ⟨Y,b :: t⟩) = g (S.gen ⟨Y,b :: t⟩) := by
        rw [S.gen_additive.sect t h, AddMonoidHom.map_list_sum, AddMonoidHom.map_list_sum,
            List.map_map, List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro d _
        exact ih d.1 (t.map d.2) (by simpa using len)
      obtain ⟨a,ds,es,hla,ha⟩ := bt Y l
      have h := cuts _ _ hla
      rw [S.gen_additive.law, map_add, map_add, cuts _ _ ha] at h
      exact add_right_cancel h

namespace Images
variable (I : S.Images X)

/-- Smooth components, repeated according to multiplicity. -/
inductive Divisor (W : S.Obj) : S.B W → H4.Generic.Cycles.Cycle X → Prop
  | empty {a : S.B W} : S.cut W a [] → Divisor W a 0
  | component {a : S.B W} {d : Σ D, S.B W → S.B D} :
      S.cut W a [d] → Divisor W a (I.push d.1)
  | add {a b : S.B W} {z t : H4.Generic.Cycles.Cycle X} :
      Divisor W a z → Divisor W b t → Divisor W (S.tensor a b) (z + t)
  | change {a b : S.B W} {z : H4.Generic.Cycles.Cycle X} :
      S.iso ⟨W,[a]⟩ ⟨W,[b]⟩ → Divisor W a z → Divisor W b z

/-- 同じ直線束の二つの有効因子の押し出し。商群での等式は要求しない。 -/
def GraphInput : Prop :=
  ∀ z : H4.Generic.Cycles.Cycle X, Principal z →
    ∃ (W : S.Obj) (a : S.B W) (u v : H4.Generic.Cycles.Cycle X),
      I.Divisor W a u ∧ I.Divisor W a v ∧ z = u - v

variable {I} (M : I.Models) (h : I.DegreeInput M)

include h in
theorem resolve_divisor {W : S.Obj} {a : S.B W} {z : H4.Generic.Cycles.Cycle X}
    (d : I.Divisor W a z) : resolve M z = S.gen ⟨W,[a]⟩ := by
  induction d with
  | empty e => rw [S.gen_additive.sect [] e, map_zero]; rfl
  | component e =>
    rw [resolve_push M h, S.gen_additive.sect [] e]
    simp [onPart, bare]
  | add _ _ hu hv => rw [map_add, hu, hv, S.gen_additive.law]
  | change e _ ih => rw [ih, S.gen_additive.iso e]

include h in
theorem principal_zero (gr : I.GraphInput) (z : H4.Generic.Cycles.Cycle X) (hz : Principal z) :
    resolve M z = 0 := by
  obtain ⟨W,a,u,v,hu,hv,rfl⟩ := gr z hz
  rw [map_sub, resolve_divisor M h hu, resolve_divisor M h hv, sub_self]

def inverse (gr : I.GraphInput) (dh : I.DegreeInput M) : CH X 0 →+ S.Plus :=
  QuotientAddGroup.lift (relations X 0) (resolve M) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change resolve M z = 0
    rcases hz with hp | ⟨w,rfl⟩
    · exact principal_zero M dh gr z hp
    · rw [zero_smul, map_zero])

structure Intersection (I : S.Images X) where
  value : S.Word → CH X 0
  relations : S.Additive value
  fundamental : ∀ Y, value (S.bare Y) = QuotientAddGroup.mk (I.push Y)

def forward (c : I.Intersection) : S.Plus →+ CH X 0 :=
  S.lift c.value c.relations

theorem forward_bare (c : I.Intersection) (Y : S.Obj) :
    forward c (S.gen (S.bare Y)) = QuotientAddGroup.mk (I.push Y) := by
  rw [forward, lift_gen, c.fundamental]

theorem right_inverse (c : I.Intersection) (z : H4.Generic.Cycles.Cycle X) :
    forward c (resolve M z) = QuotientAddGroup.mk z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, QuotientAddGroup.mk_add]
  | single x d =>
    rw [resolve_single, map_zsmul, forward_bare, push, M.image, M.one,
      ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]

theorem surjective (models : I.Models) (c : I.Intersection) :
    Function.Surjective (forward c) := by
  intro y
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨resolve models z, right_inverse models c z⟩

def compare (dh : I.DegreeInput M) (gr : I.GraphInput) (bt : S.Bertini)
    (c : I.Intersection) : S.Plus ≃+ CH X 0 where
  toFun := forward c
  invFun := inverse M gr dh
  left_inv := by
    have e : (inverse M gr dh).comp (forward c) = AddMonoidHom.id S.Plus := by
      apply bare_ext bt
      intro Y
      rw [AddMonoidHom.comp_apply, forward_bare]
      exact resolve_push M dh Y
    exact DFunLike.congr_fun e
  right_inv := by
    intro y
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact right_inverse M c z
  map_add' := map_add _

theorem compare_bare (dh : I.DegreeInput M) (gr : I.GraphInput) (bt : S.Bertini)
    (c : I.Intersection) (Y : S.Obj) :
    compare M dh gr bt c (S.gen (S.bare Y)) = QuotientAddGroup.mk (I.push Y) :=
  forward_bare c Y
end Images
end H4.LM.System
end
end

section
/-!
# 比較写像の一意性と核
-/
noncomputable section
open AlgebraicGeometry H4.Generic.Cycles
namespace H4.LM.System.Images
variable {S : System} {X : Scheme.{0}} {I : S.Images X}

theorem forward_unique (bt : S.Bertini) (c : I.Intersection) (f : S.Plus →+ CH X 0)
    (hf : ∀ Y, f (S.gen (S.bare Y)) = QuotientAddGroup.mk (I.push Y)) :
    f = forward c := by
  apply bare_ext bt
  intro Y
  rw [hf, forward_bare]

def cycleMap (c : I.Intersection) : S.Omega →+ CH X 0 := (forward c).comp S.spec

theorem cycleMap_cl (c : I.Intersection) (w : S.Word) : cycleMap c (S.cl w) = c.value w :=
  S.lift_gen c.value c.relations w

theorem cycleMap_surjective (M : I.Models) (c : I.Intersection) :
    Function.Surjective (cycleMap c) :=
  (surjective M c).comp (specialization_onto S.Omega)

/-- Levine–Morel 4.5.6 の形での核の記述。 -/
theorem cycleMap_exact (M : I.Models) (dh : I.DegreeInput M) (gr : I.GraphInput)
    (bt : S.Bertini) (c : I.Intersection) (x : S.Omega) :
    cycleMap c x = 0 ↔ x ∈ augIdeal • (⊤ : Submodule Λ S.Omega) := by
  change compare M dh gr bt c (S.spec x) = 0 ↔ _
  rw [(compare M dh gr bt c).map_eq_zero_iff]
  exact specialization_exact _ x

theorem cycleMap_ker (M : I.Models) (dh : I.DegreeInput M) (gr : I.GraphInput)
    (bt : S.Bertini) (c : I.Intersection) :
    (cycleMap c).ker = (augIdeal • (⊤ : Submodule Λ S.Omega)).toAddSubgroup := by
  ext x
  exact cycleMap_exact M dh gr bt c x

/-- 逆写像の像が全体を生成することには、Chow の交叉演算が不要。 -/
theorem inverse_onto (M : I.Models) (dh : I.DegreeInput M) (gr : I.GraphInput)
    (bt : S.Bertini) : Function.Surjective (inverse M gr dh) := by
  let f := inverse M gr dh
  let q := QuotientAddGroup.mk' f.range
  have eq : q = 0 := by
    apply bare_ext bt
    intro Y
    change QuotientAddGroup.mk (S.gen (S.bare Y)) = (0 : S.Plus ⧸ f.range)
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨QuotientAddGroup.mk (I.push Y), resolve_push M dh Y⟩
  intro x
  change x ∈ f.range
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact DFunLike.congr_fun eq x

end H4.LM.System.Images
end
end

section
/-!
# 局所枠による直線束

各点の茎で基底を一つ固定した座標を使う。各開集合の局所枠を、点ごとの
単元の族で表し、重なりでの比が構造層の可逆な切断の芽であることを課す。
点ごとの基底自体は開集合での正則な枠ではない。したがってこの記法は
大域的な自明化を要求しない。局所枠の定義域外の値は使わない。
-/

open AlgebraicGeometry CategoryTheory

noncomputable section
namespace H4.LM

variable {Y D : Scheme.{0}}

/-- 茎の元の族が点 x の近傍で一つの切断から得られること。 -/
def GermAt (x : Y) (f : ∀ y : Y, Y.presheaf.stalk y) : Prop :=
  ∃ (V : Y.Opens), x ∈ V ∧ ∃ s : Γ(Y, V), ∀ (z : Y) (h : z ∈ V),
    Y.presheaf.germ V z h s = f z

theorem GermAt.one (x : Y) : GermAt x (fun _ => 1) := by
  exact ⟨⊤, trivial, 1, fun z h => map_one (Y.presheaf.germ ⊤ z h).hom⟩

theorem GermAt.mul {x : Y} {f g : ∀ y : Y, Y.presheaf.stalk y}
    (hf : GermAt x f) (hg : GermAt x g) : GermAt x (fun z => f z * g z) := by
  obtain ⟨U,hU,s,hs⟩ := hf
  obtain ⟨V,hV,t,ht⟩ := hg
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  refine ⟨U ⊓ V, ⟨hU,hV⟩, Y.presheaf.map i.op s * Y.presheaf.map j.op t, ?_⟩
  intro z hz
  rw [map_mul, Y.presheaf.germ_res_apply i z hz s, Y.presheaf.germ_res_apply j z hz t,
    hs z _, ht z _]

theorem GermAt.pull (i : D ⟶ Y) {x : D} {f : ∀ y : Y, Y.presheaf.stalk y}
    (hf : GermAt (i x) f) : GermAt x (fun z => i.stalkMap z (f (i z))) := by
  obtain ⟨U,hU,s,hs⟩ := hf
  refine ⟨i ⁻¹ᵁ U,hU,i.app U s,?_⟩
  intro z hz
  rw [← i.germ_stalkMap_apply U z hz s]
  exact congrArg (i.stalkMap z).hom (hs (i z) hz)

abbrev Frames (Y : Scheme.{0}) := ∀ z : Y, (Y.presheaf.stalk z)ˣ

/-- 正則な単元の芽。逆元の正則性も明示する。 -/
def RegularUnit (x : Y) (u : Frames Y) : Prop :=
  GermAt x (fun z => (u z).val) ∧ GermAt x (fun z => ((u z)⁻¹).val)


theorem RegularUnit.one (x : Y) : RegularUnit x 1 :=
  ⟨GermAt.one x, GermAt.one x⟩

theorem RegularUnit.mul {x : Y} {u v : Frames Y} (hu : RegularUnit x u)
    (hv : RegularUnit x v) : RegularUnit x (u * v) := by
  refine ⟨hu.1.mul hv.1, ?_⟩
  simp only [Pi.mul_apply, mul_inv_rev]
  exact hv.2.mul hu.2

theorem RegularUnit.inv {x : Y} {u : Frames Y} (hu : RegularUnit x u) :
    RegularUnit x u⁻¹ := by
  refine ⟨hu.2, ?_⟩
  simp only [Pi.inv_apply, inv_inv]
  exact hu.1

def framePull (i : D ⟶ Y) : Frames Y →* Frames D where
  toFun u := fun z => Units.map (i.stalkMap z).hom (u (i z))
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

theorem RegularUnit.pull (i : D ⟶ Y) {x : D} {u : Frames Y}
    (hu : RegularUnit (i x) u) : RegularUnit x (framePull i u) :=
  ⟨hu.1.pull i, hu.2.pull i⟩

/-- 各点の近傍の枠とその張り合わせ。 -/
structure Line (Y : Scheme.{0}) where
  chart : Y → Y.Opens
  mem : ∀ x : Y, x ∈ chart x
  frame : Y → Frames Y
  regular : ∀ x y z : Y, z ∈ chart x → z ∈ chart y →
    RegularUnit z (frame x / frame y)

namespace Line

def transition (a : Line Y) (x y : Y) : Frames Y := a.frame x / a.frame y

theorem cocycle (a : Line Y) (x y z : Y) :
    a.transition x y * a.transition y z = a.transition x z :=
  div_mul_div_cancel _ _ _

def trivial (Y : Scheme.{0}) : Line Y where
  chart _ := ⊤
  mem _ := True.intro
  frame _ := 1
  regular _ _ z _ _ := by rw [div_self']; exact RegularUnit.one z

def tensor (a b : Line Y) : Line Y where
  chart x := a.chart x ⊓ b.chart x
  mem x := ⟨a.mem x,b.mem x⟩
  frame x := a.frame x * b.frame x
  regular x y z hx hy := by
    rw [mul_div_mul_comm]
    exact (a.regular x y z hx.1 hy.1).mul (b.regular x y z hx.2 hy.2)

def pull (i : D ⟶ Y) (a : Line Y) : Line D where
  chart x := i ⁻¹ᵁ a.chart (i x)
  mem x := a.mem (i x)
  frame x := framePull i (a.frame (i x))
  regular x y z hx hy := by
    rw [← map_div]
    exact (a.regular (i x) (i y) (i z) hx hy).pull i

/-- 直線束の同型。各点での基底変換を局所枠で表すと正則な単元になる。 -/
def Equiv (a b : Line Y) : Prop :=
  ∃ u : Frames Y, ∀ x : Y, RegularUnit x (u * (a.frame x / b.frame x))

theorem Equiv.refl (a : Line Y) : Equiv a a :=
  ⟨1, fun x => by rw [div_self',one_mul]; exact RegularUnit.one x⟩

theorem Equiv.symm {a b : Line Y} (h : Equiv a b) : Equiv b a := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u⁻¹,fun x => ?_⟩
  simpa only [mul_inv, inv_div] using (hu x).inv

theorem Equiv.trans {a b c : Line Y} (h : Equiv a b) (k : Equiv b c) : Equiv a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨u * v,fun x => ?_⟩
  have t := (hu x).mul (hv x)
  rw [mul_mul_mul_comm, div_mul_div_cancel] at t
  exact t

/-- 各点の近傍で局所枠に関して正則な切断。 -/
def IsSection (a : Line Y) (s : ∀ z : Y, Y.presheaf.stalk z) : Prop :=
  ∀ x : Y, GermAt x (fun z => s z * ((a.frame x z)⁻¹).val)

/-- 閉埋め込み i に対して、像の台と各茎での定義イデアルの両方を指定する。
切断が正則列をなすことや横断性はこの定義に含めない。 -/
def ZeroLocus (i : D ⟶ Y) (a : Line Y) : Prop :=
  ∃ s : ∀ z : Y, Y.presheaf.stalk z, a.IsSection s ∧
    (∀ z : Y, z ∈ Set.range i ↔ ¬ IsUnit (s z)) ∧
    ∀ x : D, RingHom.ker (i.stalkMap x).hom = Ideal.span {s (i x)}

end Line
end H4.LM
end
end

section
/-!
# コボルディズム・サイクルの定義域と基本サイクルの押し出し

基礎体上の射影空間は標準次数を入れた多項式環の Proj で表す。
準射影性はこの射影空間への基礎体上のはめ込みによって定義する。
押し出しの重複度では一般点の像の次元を比較してから剰余体の拡大次数をとる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
namespace H4.LM

attribute [local instance] MvPolynomial.gradedAlgebra

/-- 標準次数の多項式環から得られる射影空間。 -/
def projectiveSpace (k : Type) [Field k] (n : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k)

/-- 射影空間の構造射。 -/
def projectiveMap (k : Type) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k ↥(MvPolynomial.homogeneousSubmodule (Fin (n+1)) k 0)))

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- 有限次元の射影空間に基礎体上で局所閉埋め込みが存在すること。 -/
def QuasiProjective (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ projectiveSpace k n), IsImmersion j ∧ j ≫ projectiveMap k n = p

/-- 直線束の列を付ける前のサイクルのデータ。
`smooth` と `compact` により定義域は基礎体上有限型である。 -/
structure Source (p : X ⟶ Spec (CommRingCat.of k)) where
  Y : Scheme.{0}
  f : Y ⟶ X
  [integral : IsIntegral Y]
  [smooth : Smooth (f ≫ p)]
  [proper : IsProper f]
  [compact : QuasiCompact (f ≫ p)]
  qp : QuasiProjective (f ≫ p)

attribute [instance] Source.integral Source.smooth Source.proper Source.compact

namespace Source

variable {p : X ⟶ Spec (CommRingCat.of k)} (a : Source p)

open CategoryTheory.Limits in
/-- 基礎体上の準射影性と標的への固有性から、射の射影性を導く。
グラフ射は、第二射影との合成がはめ込みなので、はめ込みである。
第一射影との合成の固有性からグラフ射は固有となり、従って閉埋め込みである。 -/
theorem projective :
    ∃ (n : ℕ) (i : a.Y ⟶ pullback p (projectiveMap k n)),
      IsClosedImmersion i ∧ i ≫ pullback.fst p (projectiveMap k n) = a.f := by
  obtain ⟨n, j, hj, he⟩ := a.qp
  let i : a.Y ⟶ pullback p (projectiveMap k n) := pullback.lift a.f j he.symm
  have hf : i ≫ pullback.fst p (projectiveMap k n) = a.f := pullback.lift_fst _ _ _
  have hs : i ≫ pullback.snd p (projectiveMap k n) = j := pullback.lift_snd _ _ _
  have : IsImmersion (i ≫ pullback.snd p (projectiveMap k n)) := hs.symm ▸ hj
  have : IsImmersion i := IsImmersion.of_comp i (pullback.snd p (projectiveMap k n))
  have : (projectiveSpace k n).IsSeparated := by unfold projectiveSpace; infer_instance
  have : IsSeparated (projectiveMap k n) := by infer_instance
  have : IsProper (i ≫ pullback.fst p (projectiveMap k n)) := by rw [hf]; infer_instance
  have : IsProper i := IsProper.of_comp i (pullback.fst p (projectiveMap k n))
  exact ⟨n, i, IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range, hf⟩

/-- 押し出しの台の一般点。 -/
def image : X := a.f (genericPoint a.Y)

/-- 定義域の次元。スキームの点の順序では一般点の高さを使う。 -/
def dim : ℕ := (Order.height (genericPoint a.Y)).toNat

/-- Stacks Project 02R4 における基本サイクルの押し出しの重複度。 -/
def degree : ℤ :=
  if Order.height (genericPoint a.Y) = Order.height a.image
  then (a.f.residueDegree (genericPoint a.Y) : ℤ) else 0

theorem range_eq_closure : Set.range a.f = closure {a.image} := by
  have h := ((genericPoint_spec a.Y).image a.f.continuous).def
  rw [Set.image_univ, a.f.isClosedMap.isClosed_range.closure_eq] at h
  exact h.symm

theorem degree_eq_zero (h : Order.height (genericPoint a.Y) ≠ Order.height a.image) :
    a.degree = 0 := if_neg h

theorem degree_eq_of_birational
    (hd : Order.height (genericPoint a.Y) = Order.height a.image)
    (h : Function.Bijective (a.f.residueFieldMap (genericPoint a.Y)).hom) :
    a.degree = 1 := by
  have he : a.f.residueDegree (genericPoint a.Y) = 1 := by
    let _ := (a.f.residueFieldMap (genericPoint a.Y)).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap h
  rw [degree, if_pos hd, he, Nat.cast_one]

/-- 固有射によって部分多様体の次元は増えない。
特殊化の鎖を一般点から順に持ち上げる。 -/
theorem height_image_le : Order.height a.image ≤ Order.height (genericPoint a.Y) := by
  suffices ∀ y : a.Y, Order.height (a.f y) ≤ Order.height y from this _
  intro y
  refine Order.height_le_iff'.mpr fun q hq => ?_
  induction q using RelSeries.inductionOn' generalizing y with
  | singleton x => simp
  | snoc q z hz ih =>
    rw [RelSeries.last_snoc] at hq
    subst z
    have h : q.last < a.f y := hz
    obtain ⟨w, hw, he⟩ := a.f.isClosedMap.specializingMap h.le
    have hwy : w < y := ⟨hw, fun hy => h.not_ge (by rw [← he]; exact Specializes.map hy a.f.continuous)⟩
    rw [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (ih w he.symm) le_rfl).trans (Order.height_add_one_le hwy)

/-- 閉埋め込みのとき、特殊化の鎖は像から定義域へ持ち上がる。 -/
theorem height_eq_of_closedImmersion [IsClosedImmersion a.f] :
    Order.height (genericPoint a.Y) = Order.height a.image := by
  have lt : ∀ x y : a.Y, a.f x < a.f y ↔ x < y := by
    intro x y
    have hi := a.f.isEmbedding.toIsInducing
    exact and_congr hi.specializes_iff (not_congr hi.specializes_iff)
  refine Order.height_eq_of_strictMono a.f (fun x y h => (lt x y).mpr h) ?_ _
  intro x y h
  obtain ⟨z, _, rfl⟩ := a.f.isClosedMap.specializingMap h.le
  exact ⟨z, (lt z x).mp h, rfl⟩

/-- 閉埋め込みでは剰余体は変わらず、基本サイクルの押し出しの係数は 1。 -/
theorem degree_of_closedImmersion [IsClosedImmersion a.f] : a.degree = 1 := by
  apply a.degree_eq_of_birational a.height_eq_of_closedImmersion
  refine ⟨(a.f.residueFieldMap _).hom.injective, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := a.Y.residue_surjective _ y
  obtain ⟨x, rfl⟩ := a.f.stalkMap_surjective _ z
  refine ⟨X.residue _ x, ?_⟩
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.residue_residueFieldMap a.f (genericPoint a.Y))) x

end Source
end H4.LM
end
end

section
/-!
# スキームに対するサイクル表示

準射影的で滑らかな整スキーム Y と固有射 Y → X を使う。
束の同型は局所枠の変換で判定する。切断の零スキームが非連結のときは
成分ごとの制限を足す。特異点解消などの入力は末尾の定理にのみ現れる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TensorProduct H4.Generic.Cycles
namespace H4.LM
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))

abbrev Decorated := Σ Y : Source p, List (Line Y.Y)
def Same (a b : Decorated p) : Prop :=
  ∃ e : a.1.Y ≅ b.1.Y, e.hom ≫ b.1.f = a.1.f ∧
    List.Forall₂ Line.Equiv a.2 (b.2.map (Line.pull e.hom))

/-- 次元関係で用いる滑らかな射と、その引き戻しによる束の列。 -/
def Excess (Y : Source p) (t : List (Line Y.Y)) : Prop :=
  ∃ (Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of k)) (π : Y.Y ⟶ Z)
    (ls : List (Line Z)) (ts : List (Line Y.Y)),
    π ≫ q = Y.f ≫ p ∧ Smooth π ∧ Smooth q ∧ QuasiProjective q ∧
    (∀ z : Z, Order.height z < (ls.length : ℕ∞)) ∧
    t = ls.map (Line.pull π) ++ ts

/-- 切断の零点の一成分。 -/
structure Component (Y : Source p) where
  D : Source p
  i : D.Y ⟶ Y.Y
  closed : IsClosedImmersion i
  overBase : i ≫ Y.f = D.f
  codim : D.dim + 1 = Y.dim

abbrev Pieces (Y : Source p) := List (Σ D : Source p, Line Y.Y → Line D.Y)

def Cut (Y : Source p) (l : Line Y.Y) (ds : Pieces p Y) : Prop :=
  ∃ (s : ∀ z : Y.Y, Y.Y.presheaf.stalk z) (cs : List (Component p Y)),
    l.IsSection s ∧ IsUnit (s (genericPoint Y.Y)) ∧
    cs.Pairwise (fun a b => Disjoint (Set.range a.i) (Set.range b.i)) ∧
    (∀ z : Y.Y, ¬IsUnit (s z) ↔ ∃ c ∈ cs, z ∈ Set.range c.i) ∧
    (∀ c ∈ cs, ∀ x : c.D.Y, RingHom.ker (c.i.stalkMap x).hom = Ideal.span {s (c.i x)}) ∧
    ds = cs.map (fun c => ⟨c.D,Line.pull c.i⟩)

def system : System.{1,0} where
  Obj := Source p
  B := fun Y => Line Y.Y
  dim := Source.dim
  tensor := fun {_} => Line.tensor
  iso := Same p
  excess := Excess p
  cut := Cut p

abbrev Omega := (system p).Omega
abbrev OmegaPlus := (Omega p) ⊗[Λ] ℤ

def images : (system p).Images X where
  pt := Source.image
  degree := Source.degree
  rank := fun x => (Order.height x).toNat

theorem degree_zero (Y : Source p)
    (h : (images p).rank ((images p).pt Y) < (system p).dim Y) : Y.degree = 0 := by
  apply Y.degree_eq_zero
  intro he
  exact (ne_of_lt h) (congrArg ENat.toNat he.symm)

/-- 特異点解消が与える射から比較に必要なモデルを作る。 -/
structure Resolution where
  model : X → Source p
  image : ∀ x, (model x).image = x
  dim : ∀ x, Order.height (genericPoint (model x).Y) = Order.height (model x).image
  birational : ∀ x, Function.Bijective
    ((model x).f.residueFieldMap (genericPoint (model x).Y)).hom

def models (r : Resolution p) : (images p).Models where
  model := r.model
  image := r.image
  one x := (r.model x).degree_eq_of_birational (r.dim x) (r.birational x)

def Fundamental (Y : Source p) : Omega p := (system p).cl ((system p).bare Y)

/-- 一般化次数公式に必要な境界項のみを抽出した条件。 -/
def BoundaryFormula (r : Resolution p) : Prop :=
  ∀ Y : Source p, ∃ (a : Λ) (es : List (Λ × Source p)),
    Lazard.toZ a = Y.degree ∧ (∀ e ∈ es, (images p).Boundary Y e) ∧
    Fundamental p Y = a • Fundamental p (r.model Y.image) +
      (es.map fun e => e.1 • Fundamental p e.2).sum

theorem degreeInput (r : Resolution p) (finiteDim : ∀ Y : Source p,
    Order.height (genericPoint Y.Y) ≠ ⊤)
    (b : BoundaryFormula p r) : (images p).DegreeInput (models p r) := by
  refine ⟨?_, degree_zero p, b⟩
  intro Y
  exact ENat.toNat_le_toNat (Source.height_image_le Y) (finiteDim Y)

/-- Levine–Morel 4.5.1 の加法群としての比較。
引数に含まれる個別の幾何学的事実はこのファイルでは仮定。 -/
def integralSpecialization [CharZero k] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    (r : Resolution p) (finiteDim : ∀ Y : Source p, Order.height (genericPoint Y.Y) ≠ ⊤)
    (b : BoundaryFormula p r) (gr : (images p).GraphInput) (bt : (system p).Bertini)
    (c : (images p).Intersection) :
    (Omega p ⊗[Λ] ℤ) ≃+ CH X 0 :=
  System.Images.compare (models p r) (degreeInput p r finiteDim b) gr bt c

end H4.LM
end
end

section
/-!
# 交叉類のサイクル代表

局所枠で有理切断を表し、零点の位数により第一 Chern 類を計算する。
位数の存在と交叉公式を分ける。特に次数超過による消滅は支持から従う。
-/
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles
noncomputable section
namespace H4.LM
abbrev Z (T : Scheme.{0}) := H4.Generic.Cycles.Cycle T

def extendPoints {T : Scheme.{0}} {A : Type*} [AddCommGroup A] (b : T → A) :
    Z T →+ A :=
  Finsupp.liftAddHom (fun x => (smulAddHom ℤ A).flip (b x))

theorem extendPoints_single {T : Scheme.{0}} {A : Type*} [AddCommGroup A] (b : T → A)
    (x : T) (m : ℤ) : extendPoints b (Finsupp.single x m) = m • b x := by
  unfold extendPoints
  rw [Finsupp.liftAddHom_apply_single]
  rfl

def directImage {Y X : Scheme.{0}} (f : Y ⟶ X) : Z Y →+ Z X :=
  extendPoints (T:=Y) fun y =>
    Finsupp.single (f y) (if Order.height y = Order.height (f y)
      then (f.residueDegree y : ℤ) else 0)

/-- 一般点 x の近傍で選んだ局所枠を有理切断とする。
y での枠に対する座標は (l.frame x / l.frame y) x。 -/
def Represents {Y : Scheme.{0}} (l : Line Y) (x : Y) (z : Z Y) : Prop :=
  (∀ y, z y ≠ 0 → y ⋖ x) ∧
  ∀ (y : Y) (h : y ⋖ x), HasOrder h.1.le ((l.frame x / l.frame y) x).val (z y)

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}

structure Divisors (p : X ⟶ Spec (CommRingCat.of k)) where
  div : ∀ (Y : Source p), Line Y.Y → Y.Y → Z Y.Y
  order : ∀ Y l x, Represents l x (div Y l x)

namespace Divisors
variable (D : Divisors p)
def first (Y : Source p) (l : Line Y.Y) : Z Y.Y →+ Z Y.Y :=
  extendPoints (T:=Y.Y) (D.div Y l)

def action (Y : Source p) : List (Line Y.Y) → (Z Y.Y →+ Z Y.Y)
  | [] => AddMonoidHom.id _
  | l :: t => (action Y t).comp (D.first Y l)

theorem action_above (Y : Source p) (t : List (Line Y.Y)) (x : Y.Y)
    (h : Order.height x < (t.length : ℕ∞)) :
    D.action Y t (Finsupp.single x 1) = 0 := by
  induction t generalizing x with
  | nil => simp at h
  | cons l t ih =>
    rw [action, AddMonoidHom.comp_apply, first, extendPoints_single, one_smul]
    have drop (y : Y.Y) (hy : y ⋖ x) : Order.height y < (t.length : ℕ∞) := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      exact lt_of_not_ge fun ge =>
        h.not_ge ((add_le_add ge (le_refl 1)).trans (Order.height_add_one_le hy.1))
    have aux (z : Z Y.Y) (hz : ∀ y, z y ≠ 0 → y ⋖ x) : D.action Y t z = 0 := by
      induction z using Finsupp.induction with
      | zero => exact map_zero _
      | @single_add y r z hy hr hz' =>
        have cov : y ⋖ x := hz y (by simp [Finsupp.notMem_support_iff.mp hy, hr])
        have rest : ∀ w, z w ≠ 0 → w ⋖ x := by
          intro w hw
          by_cases e : y = w
          · exact e ▸ cov
          · exact hz w (by simpa [Finsupp.single_eq_of_ne' e] using hw)
        have he : Finsupp.single y r = r • (Finsupp.single y (1 : ℤ) : Z Y.Y) := by
          rw [Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
        rw [map_add, hz' rest, add_zero, he, map_zsmul, ih y (drop y cov), smul_zero]
    exact aux _ (D.order Y l x).1

def value (w : Decorated p) : CH X 0 :=
  QuotientAddGroup.mk (directImage w.1.f
    (D.action w.1 w.2 (Finsupp.single (genericPoint w.1.Y) 1)))

theorem value_bare (Y : Source p) :
    D.value ⟨Y,[]⟩ = QuotientAddGroup.mk ((images p).push Y) := by
  unfold value
  dsimp only [action, AddMonoidHom.id_apply]
  erw [directImage, extendPoints_single, one_smul]
  rfl

theorem value_dim (Y : Source p) (t : List (Line Y.Y))
    (finiteDim : Order.height (genericPoint Y.Y) ≠ ⊤)
    (h : Y.dim < t.length) : D.value ⟨Y,t⟩ = 0 := by
  have lt : Order.height (genericPoint Y.Y) < (t.length : ℕ∞) := by
    simpa only [Source.dim, ENat.natCast_toNat finiteDim] using
      (Nat.cast_lt (α := ℕ∞) |>.mpr h)
  change QuotientAddGroup.mk (directImage Y.f (D.action Y t _)) = (0 : CH X 0)
  rw [D.action_above Y t _ lt, map_zero]
  rfl

end Divisors
end H4.LM
end
end

section
/-!
# 余次元一での有限長性と Chern 類のサイクル代表の存在
-/
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
noncomputable section
namespace H4.Generic.Cycles
variable {T : Scheme.{0}}

theorem local_maximal {x y : T} (h : y ⋖ x) (a : LocalRing y) (ha : IsUnit (germ h.1.le a))
    (P : Ideal (LocalRing y)) (hp : P.IsPrime) (hle : vanishing h.1.le ⊔ Ideal.span {a} ≤ P) :
    P.IsMaximal := by
  let i := T.fromSpecStalk y
  let q := Spec.map (T.presheaf.stalkSpecializes h.1.le) (IsLocalRing.closedPoint (LocalRing x))
  let p : PrimeSpectrum (LocalRing y) := ⟨P,hp⟩
  let m := IsLocalRing.closedPoint (LocalRing y)
  have hq : i q = x := by
    exact (congrArg (fun f : Spec (T.presheaf.stalk x) ⟶ T =>
      f (IsLocalRing.closedPoint (LocalRing x)))
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h.1.le)).trans
      Scheme.fromSpecStalk_closedPoint
  have hm : i m = y := Scheme.fromSpecStalk_closedPoint
  have hqp : q ⤳ p :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (le_sup_left.trans hle)
  have hpm : p ⤳ m :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (IsLocalRing.le_maximalIdeal hp.ne_top)
  have hpx : i p < x := by
    rw [← hq]
    refine ⟨hqp.map i.continuous, fun e => ?_⟩
    have hle' : p ≤ q := (PrimeSpectrum.le_iff_specializes _ _).mpr
      (i.isEmbedding.toIsInducing.specializes_iff.mp e)
    have ap : a ∈ P := (le_sup_right.trans hle) (Ideal.subset_span (Set.mem_singleton a))
    exact (show ¬IsUnit (germ h.1.le a) from hle' ap) ha
  have hyp : y ≤ i p := le_trans (le_of_eq hm.symm) (show i m ≤ i p from hpm.map i.continuous)
  have eq : i p = y := by
    refine (Specializes.antisymm hyp ?_).eq
    by_contra hh
    exact h.2 (show y < i p from ⟨hyp,hh⟩) hpx
  have pm : p = m := i.isEmbedding.injective (eq.trans hm.symm)
  have eqP : P = IsLocalRing.maximalIdeal (LocalRing y) := congrArg PrimeSpectrum.asIdeal pm
  rw [eqP]
  infer_instance

theorem finite_colength [IsLocallyNoetherian T] (x y : T) (h : y ⋖ x)
    (a : LocalRing y) (ha : IsUnit (germ h.1.le a)) :
    ∃ m : ℕ, colength h.1.le a = m := by
  let J : Ideal (LocalRing y) := vanishing h.1.le ⊔ Ideal.span {a}
  have : Ring.KrullDimLE 0 (LocalRing y ⧸ J) := by
    apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
    intro P hP
    exact local_maximal h a ha P hP.1.1 hP.1.2
  have : IsArtinianRing (LocalRing y ⧸ J) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hlen : Module.length (LocalRing y) (LocalRing y ⧸ J) ≠ ⊤ := by
    rw [Module.length_eq_of_surjective (R := LocalRing y ⧸ J)
      (S := LocalRing y) (M := LocalRing y ⧸ J) Ideal.Quotient.mk_surjective]
    exact Module.length_ne_top
  rw [Module.length_quotient] at hlen
  exact ⟨_, (ENat.natCast_toNat hlen).symm⟩
end H4.Generic.Cycles
namespace H4.LM
open H4.Generic.Cycles
variable {T : Scheme.{0}}

theorem exists_divisor [AlgebraicGeometry.IsNoetherian T] (l : Line T) (x : T) :
    ∃ z : Z T, Represents l x z := by
  classical
  have data (y : T) : ∃ r : ℤ, (r ≠ 0 → y ⋖ x ∧ y ∉ l.chart x) ∧
      (∀ h : y ⋖ x, HasOrder h.1.le ((l.frame x / l.frame y) x).val r) := by
    by_cases h : y ⋖ x
    · by_cases hy : y ∈ l.chart x
      · refine ⟨0, by simp, fun hh => ?_⟩
        obtain ⟨V,hyV,s,hs⟩ := (l.regular x y y hy (l.mem y)).1
        have he := germ_of_section hh.1.le hyV s
        rw [hs, hs] at he
        exact (congrArg (fun u => HasOrder hh.1.le u 0) he).mp
          (order_zero_of_unit _ _ (Units.isUnit _))
      · let u := (l.frame x / l.frame y) x
        obtain ⟨b,c,hb,hc,he⟩ := local_fraction h.1.le u.val u.isUnit
        obtain ⟨m,hm⟩ := finite_colength x y h b hb
        obtain ⟨n,hn⟩ := finite_colength x y h c hc
        exact ⟨(m : ℤ) - n, fun _ => ⟨h,hy⟩,
          fun _ => ⟨b,c,m,n,hb,hc,by rw [he, sub_self]; exact Ideal.zero_mem _,hm,hn,rfl⟩⟩
    · exact ⟨0, by simp, fun h' => (h h').elim⟩
  choose f hf using data
  have fs : (Function.support f).Finite :=
    (finite_boundary x (l.chart x) (l.mem x)).subset (fun y hy => (hf y).1 hy)
  exact ⟨Finsupp.ofSupportFinite f fs, fun y hy => ((hf y).1 hy).1, fun y => (hf y).2⟩

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))

theorem source_noetherian (Y : Source p) : AlgebraicGeometry.IsNoetherian Y.Y := by
  have : IsLocallyNoetherian Y.Y := LocallyOfFiniteType.isLocallyNoetherian (Y.f ≫ p)
  have : CompactSpace Y.Y := QuasiCompact.compactSpace_of_compactSpace (Y.f ≫ p)
  exact AlgebraicGeometry.IsNoetherian.mk

def divisors : Divisors p where
  div Y l x := by
    have := source_noetherian p Y
    exact Classical.choose (exists_divisor l x)
  order Y l x := by
    have := source_noetherian p Y
    exact Classical.choose_spec (exists_divisor l x)

end H4.LM
end
end

section
/-! # 消滅位数の一意性とテンソル積に関する加法性 -/
open AlgebraicGeometry CategoryTheory Topology
noncomputable section
namespace H4.Generic.Cycles

variable {T : Scheme.{0}} {x y : T} (h : x ⤳ y)
def res (a : LocalRing y) := IsLocalRing.residue (LocalRing x) (germ h a)

theorem residue_test (a b : LocalRing y) (u : LocalRing x) :
    germ h a - u * germ h b ∈ IsLocalRing.maximalIdeal (LocalRing x) ↔
      res h a = IsLocalRing.residue _ u * res h b := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, sub_eq_zero]
  rfl

theorem order_mul {u v : LocalRing x} {m n : ℤ} (hm : HasOrder h u m) (hn : HasOrder h v n) :
    HasOrder h (u * v) (m + n) := by
  obtain ⟨a,b,i,j,ha,hb,hab,hi,hj,rfl⟩ := hm
  obtain ⟨c,d,k,l,hc,hd,hcd,hk,hl,rfl⟩ := hn
  refine ⟨a*c,b*d,i+k,j+l,?_,?_,?_,?_,?_,?_⟩
  · rw [map_mul]; exact ha.mul hc
  · rw [map_mul]; exact hb.mul hd
  · have mul (q r : LocalRing y) : res h (q*r) = res h q * res h r := by simp [res]
    rw [residue_test, mul, mul, map_mul, (residue_test h a b u).mp hab,
      (residue_test h c d v).mp hcd]
    exact mul_mul_mul_comm _ _ _ _
  · rw [colength_mul h a c hc,hi,hk,Nat.cast_add]
  · rw [colength_mul h b d hd,hj,hl,Nat.cast_add]
  · omega
end H4.Generic.Cycles

namespace H4.LM
open H4.Generic.Cycles
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}

theorem Represents.unique {Y : Scheme.{0}} {l : Line Y} {x : Y} {a b : Z Y}
    (ha : Represents l x a) (hb : Represents l x b) : a = b := by
  ext y
  by_cases h : y ⋖ x
  · exact order_unique _ (ha.2 y h) (hb.2 y h)
  · exact (not_ne_iff.mp (mt (ha.1 y) h)).trans (not_ne_iff.mp (mt (hb.1 y) h)).symm

theorem Divisors.tensor (D : Divisors p) (Y : Source p) (a b : Line Y.Y) (x : Y.Y) :
    D.div Y (a.tensor b) x = D.div Y a x + D.div Y b x := by
  apply (D.order Y (a.tensor b) x).unique
  constructor
  · intro y hy
    by_contra h
    apply hy
    rw [Finsupp.add_apply, not_ne_iff.mp (mt ((D.order Y a x).1 y) h),
      not_ne_iff.mp (mt ((D.order Y b x).1 y) h), zero_add]
  · intro y h
    change HasOrder h.1.le (((a.frame x * b.frame x) / (a.frame y * b.frame y)) x).val _
    rw [mul_div_mul_comm, Finsupp.add_apply]
    exact order_mul _ ((D.order Y a x).2 y h) ((D.order Y b x).2 y h)

theorem Divisors.value_tensor (D : Divisors p) (Y : Source p) (a b : Line Y.Y)
    (t : List (Line Y.Y)) :
    D.value ⟨Y,a.tensor b :: t⟩ = D.value ⟨Y,a :: t⟩ + D.value ⟨Y,b :: t⟩ := by
  simp only [Divisors.value, Divisors.action, AddMonoidHom.comp_apply, Divisors.first,
    extendPoints_single, one_smul, D.tensor, map_add, QuotientAddGroup.mk_add]

end H4.LM
end
end

section
/-! # 有限型スキームの次元に対する有限な上界 -/
open AlgebraicGeometry CategoryTheory Topology
noncomputable section
namespace H4.LM
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}

set_option backward.isDefEq.respectTransparency.types false in
theorem affine_bound {A : CommRingCat.{0}} (f : Spec A ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] : ∃ n : ℕ, ∀ x : Spec A, Order.coheight x ≤ n := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  have h : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  let _ : Algebra k A := φ.hom.toAlgebra
  obtain ⟨s,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (show Algebra.FiniteType k A from h)
  refine ⟨Nat.card {x // x ∈ s}, fun x => ?_⟩
  have b := ringKrullDim_le_of_surjective g.toRingHom hg
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add] at b
  rw [← idealHeight_eq_coheight]
  change (x : PrimeSpectrum A).asIdeal.height ≤ _
  erw [PrimeSpectrum.height_eq_orderHeight (x : PrimeSpectrum A)]
  exact WithBot.coe_le_coe.mp ((Order.height_le_krullDim (α := PrimeSpectrum A) x).trans b)

theorem Source.finiteDim (Y : Source p) : Order.height (genericPoint Y.Y) ≠ ⊤ := by
  classical
  have : CompactSpace Y.Y := QuasiCompact.compactSpace_of_compactSpace (Y.f ≫ p)
  let U := Y.Y.affineCover.finiteSubcover
  have bound (i : U.I₀) : ∃ n : ℕ, ∀ x : U.X i, Order.coheight x ≤ n := by
    have : IsAffine (U.X i) := by
      unfold U
      erw [Scheme.OpenCover.finiteSubcover_X]
      apply Scheme.isAffine_affineCover
    let e := (U.X i).isoSpec
    obtain ⟨n,hn⟩ := affine_bound (e.inv ≫ U.f i ≫ (Y.f ≫ p))
    refine ⟨n, fun x => ?_⟩
    exact (coheight_eq_of_isOpenImmersion (x := x) e.hom).symm.le.trans (hn (e.hom x))
  choose d hd using bound
  let N := Finset.univ.sup d
  have dim : Order.krullDim Y.Y ≤ ((N : ℕ∞) : WithBot ℕ∞) := by
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro y
    obtain ⟨i,x,rfl⟩ := U.exists_eq y
    apply WithBot.coe_le_coe.mpr
    rw [coheight_eq_of_isOpenImmersion]
    exact (hd i x).trans (Nat.cast_le.mpr (Finset.le_sup (f:=d) (Finset.mem_univ i)))
  exact (lt_of_le_of_lt (WithBot.coe_le_coe.mp
    ((Order.height_le_krullDim (genericPoint Y.Y)).trans dim)) (ENat.natCast_lt_top N)).ne
end H4.LM
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles
namespace H4.LM
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
namespace Divisors
variable (D : Divisors p)
/-- サイクル上の交叉に必要な残りの公式。等式はすべて有理同値を法とする。 -/
structure Compatibility : Prop where
  iso : ∀ {w w'}, Same p w w' → D.value w = D.value w'
  perm : ∀ {Y : Source p} {t t' : List (Line Y.Y)}, t.Perm t' →
    D.value ⟨Y,t⟩ = D.value ⟨Y,t'⟩
  pull : ∀ {Y : Source p} {t : List (Line Y.Y)}, Excess p Y t → D.value ⟨Y,t⟩ = 0
  sect : ∀ {Y : Source p} {l : Line Y.Y} {ds : Pieces p Y} (t : List (Line Y.Y)),
    Cut p Y l ds →
    D.value ⟨Y,l :: t⟩ = (ds.map (fun d => D.value ⟨d.1,t.map d.2⟩)).sum

def intersection (fd : ∀ Y : Source p, Order.height (genericPoint Y.Y) ≠ ⊤)
    (c : D.Compatibility) : (images p).Intersection where
  value := D.value
  relations := ⟨c.iso, c.perm, fun {Y t} e =>
    e.elim (D.value_dim Y t (fd Y)) (fun h => c.pull h), c.sect, fun {Y} => D.value_tensor Y⟩
  fundamental := D.value_bare

def compare [CharZero k] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    (r : Resolution p) (fd : ∀ Y : Source p, Order.height (genericPoint Y.Y) ≠ ⊤)
    (b : BoundaryFormula p r) (gr : (images p).GraphInput) (bt : (system p).Bertini)
    (c : D.Compatibility) : OmegaPlus p ≃+ CH X 0 :=
  integralSpecialization p r fd b gr bt (D.intersection fd c)

theorem compare_apply [CharZero k] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    (r : Resolution p) (fd : ∀ Y : Source p, Order.height (genericPoint Y.Y) ≠ ⊤)
    (b : BoundaryFormula p r) (gr : (images p).GraphInput) (bt : (system p).Bertini)
    (c : D.Compatibility) (w : Decorated p) :
    D.compare r fd b gr bt c ((system p).gen w) = D.value w :=
  (system p).lift_gen D.value (D.intersection fd c).relations w

end Divisors
end H4.LM
end

/-! # 標数零での整係数特殊化の帰結 -/
open AlgebraicGeometry CategoryTheory Topology TensorProduct H4.Generic.Cycles
noncomputable section
namespace H4.LM
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]

/-- 直線束から構成したサイクルを使う形。幾何学的入力は r, b, gr, bt, c の五つ。 -/
def integralComparison (r : Resolution p) (b : BoundaryFormula p r)
    (gr : (images p).GraphInput) (bt : (system p).Bertini) (c : (divisors p).Compatibility) :
    (Omega p ⊗[Λ] ℤ) ≃+ CH X 0 :=
  (divisors p).compare r Source.finiteDim b gr bt c

theorem integralComparison_apply (r : Resolution p) (b : BoundaryFormula p r)
    (gr : (images p).GraphInput) (bt : (system p).Bertini) (c : (divisors p).Compatibility)
    (w : Decorated p) :
    integralComparison p r b gr bt c ((system p).gen w) = (divisors p).value w :=
  (divisors p).compare_apply r Source.finiteDim b gr bt c w

/-- 比較同型に必要な事実を使う前に、加法的関係の検証だけから作れる写像。 -/
def toChow (c : (divisors p).Compatibility) : Omega p →+ CH X 0 :=
  System.Images.cycleMap ((divisors p).intersection Source.finiteDim c)

omit [CharZero k] [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] in
theorem toChow_surjective (r : Resolution p) (c : (divisors p).Compatibility) :
    Function.Surjective (toChow p c) :=
  System.Images.cycleMap_surjective (models p r) ((divisors p).intersection Source.finiteDim c)

omit [CharZero k] [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] in
theorem toChow_exact (r : Resolution p) (b : BoundaryFormula p r)
    (gr : (images p).GraphInput) (bt : (system p).Bertini) (c : (divisors p).Compatibility)
    (x : Omega p) :
    toChow p c x = 0 ↔ x ∈ augIdeal • (⊤ : Submodule Λ (Omega p)) :=
  System.Images.cycleMap_exact (models p r) (degreeInput p r Source.finiteDim b) gr bt
    ((divisors p).intersection Source.finiteDim c) x

end H4.LM
end
end

section
/-! # 局所枠の変更による差は主因子 -/
open AlgebraicGeometry CategoryTheory Topology
noncomputable section
namespace H4.Generic.Cycles
variable {T : Scheme.{0}} {x y : T}

theorem order_inv (h : x ⤳ y) (u : (LocalRing x)ˣ) {m : ℤ} (hm : HasOrder h u.val m) :
    HasOrder h (u⁻¹).val (-m) := by
  obtain ⟨a,b,i,j,ha,hb,hab,hi,hj,rfl⟩ := hm
  refine ⟨b,a,j,i,hb,ha,?_,hj,hi,by omega⟩
  rw [residue_test, (residue_test h a b u.val).mp hab, ← mul_assoc, ← map_mul,
    Units.inv_mul, map_one, one_mul]

theorem regular_zero (h : x ⤳ y) (v : LM.Frames T) (reg : LM.RegularUnit y v) :
    HasOrder h (v x).val 0 := by
  obtain ⟨V,hy,s,hs⟩ := reg.1
  have he := germ_of_section h hy s
  rw [hs,hs] at he
  exact (congrArg (fun u => HasOrder h u 0) he).mp
    (order_zero_of_unit _ _ (Units.isUnit _))
end H4.Generic.Cycles

namespace H4.LM
open H4.Generic.Cycles
variable {T : Scheme.{0}}

theorem principal_of_equiv {a b : Line T} (e : a.Equiv b) {x : T} {z t : Z T}
    (hz : Represents a x z) (ht : Represents b x t) : Principal (z-t) := by
  obtain ⟨u,hu⟩ := e
  let v := fun y => u * (a.frame y / b.frame y)
  refine ⟨x,(v x x).val,(v x x).isUnit,?_,?_⟩
  · intro y hy
    by_contra h
    apply hy
    rw [Finsupp.sub_apply, not_ne_iff.mp (mt (hz.1 y) h), not_ne_iff.mp (mt (ht.1 y) h), sub_zero]
  · intro y h
    let A := (a.frame x / a.frame y) x
    let B := (b.frame x / b.frame y) x
    have eq : A * v y x * B⁻¹ = v x x := by
      have e' : A * v y x = v x x * B := by
        change (a.frame x x / a.frame y x) * (u x * (a.frame y x / b.frame y x)) =
          (u x * (a.frame x x / b.frame x x)) * (b.frame x x / b.frame y x)
        rw [mul_left_comm, div_mul_div_cancel, mul_assoc, div_mul_div_cancel]
      rw [e', mul_inv_cancel_right]
    have calcOrd := order_mul h.1.le
      (order_mul h.1.le (hz.2 y h) (regular_zero h.1.le (v y) (hu y)))
      (order_inv h.1.le B (ht.2 y h))
    rw [Finsupp.sub_apply, sub_eq_add_neg, ← eq]
    rw [add_zero] at calcOrd
    exact calcOrd

theorem first_equiv {k : Type} [Field k] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} (D : Divisors p) (Y : Source p)
    {a b : Line Y.Y} (e : a.Equiv b) (z : Z Y.Y) :
    (QuotientAddGroup.mk (D.first Y a z) : CH Y.Y 0) =
      QuotientAddGroup.mk (D.first Y b z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hx, hy]
  | single x r =>
    have h := principal_of_equiv e (D.order Y a x) (D.order Y b x)
    have he : (QuotientAddGroup.mk (D.div Y a x) : CH Y.Y 0) =
        QuotientAddGroup.mk (D.div Y b x) := by
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.subset_closure (Or.inl h)
    rw [Divisors.first, Divisors.first, extendPoints_single, extendPoints_single,
        QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul, he]
end H4.LM
end
end

section
/-! # 整数係数の表示との比較
右辺は整数上で直接定義する。係数環のテンソル積も Chow 群も定義には使わない。 -/
noncomputable section
namespace H4.LM.System
variable (S : System)
abbrev FreeZ := S.Word →₀ ℤ
def eZ (w : S.Word) : S.FreeZ := Finsupp.single w 1

inductive RelZ : S.FreeZ → Prop
  | iso {w v} : S.iso w v → RelZ (S.eZ w - S.eZ v)
  | perm {Y} {t u : List (S.B Y)} : t.Perm u → RelZ (S.eZ ⟨Y,t⟩ - S.eZ ⟨Y,u⟩)
  | dim {Y} {t : List (S.B Y)} : S.dim Y < t.length ∨ S.excess Y t → RelZ (S.eZ ⟨Y,t⟩)
  | sect {Y} {l : S.B Y} {ds : S.Parts Y} (t : List (S.B Y)) : S.cut Y l ds →
      RelZ (S.eZ ⟨Y,l :: t⟩ - (ds.map fun d => S.eZ (S.onPart t d)).sum)
  | law {Y} (l m : S.B Y) (t : List (S.B Y)) :
      RelZ (S.eZ ⟨Y,S.tensor l m :: t⟩ - (S.eZ ⟨Y,l :: t⟩ + S.eZ ⟨Y,m :: t⟩))

def spanZ := AddSubgroup.closure {v : S.FreeZ | S.RelZ v}
abbrev OmegaZ := S.FreeZ ⧸ S.spanZ
def qZ : S.FreeZ →+ S.OmegaZ := QuotientAddGroup.mk' _
def genZ (w : S.Word) := S.qZ (S.eZ w)

theorem relZ_iff {A : Type*} [AddCommGroup A] (f : S.FreeZ →+ A) :
    (∀ v, S.RelZ v → f v = 0) ↔ S.Additive (fun w => f (S.eZ w)) := by
  constructor
  · intro h
    constructor
    · intro w v e
      simpa only [map_sub, sub_eq_zero] using h _ (.iso e)
    · intro Y t u e
      simpa only [map_sub, sub_eq_zero] using h _ (.perm e)
    · intro Y t e
      exact h _ (.dim e)
    · intro Y l ds t e
      simpa only [map_sub, sub_eq_zero, AddMonoidHom.map_list_sum, List.map_map,
        Function.comp_def] using h _ (.sect t e)
    · intro Y l m t
      simpa only [map_sub, map_add, sub_eq_zero] using h _ (.law l m t)
  · intro h v hv
    cases hv with
    | iso e => rw [map_sub, h.iso e, sub_self]
    | perm e => rw [map_sub, h.perm e, sub_self]
    | dim e => exact h.dim e
    | sect t e =>
      rw [map_sub, h.sect t e, AddMonoidHom.map_list_sum, List.map_map, sub_eq_zero]
      rfl
    | law l m t => rw [map_sub, map_add, h.law, sub_self]

theorem genZ_additive : S.Additive S.genZ := by
  apply (S.relZ_iff S.qZ).mp
  intro v hv
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hv)

def backZ : S.OmegaZ →+ S.Plus :=
  QuotientAddGroup.lift S.spanZ (eval ℤ S.gen) (by
    apply (AddSubgroup.closure_le _).mpr
    have eq : (fun w => eval ℤ S.gen (S.eZ w)) = S.gen := by
      funext w
      rw [eZ, eval_single, map_one, one_smul]
    have h : S.Additive (fun w => eval ℤ S.gen (S.eZ w)) := by rw [eq]; exact S.gen_additive
    exact fun v hv => (S.relZ_iff (eval ℤ S.gen)).mpr h v hv)

theorem backZ_genZ (w : S.Word) : S.backZ (S.genZ w) = S.gen w := by
  change eval ℤ S.gen (Finsupp.single w 1) = _
  rw [eval_single, map_one, one_smul]

theorem extZ {C : Type*} [AddCommGroup C] (f g : S.OmegaZ →+ C)
    (h : ∀ w, f (S.genZ w) = g (S.genZ w)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective S.spanZ x
  change f (S.qZ z) = g (S.qZ z)
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single w r =>
    have e : Finsupp.single w r = r • S.eZ w := by
      rw [eZ, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
    rw [e, map_zsmul, map_zsmul, map_zsmul]
    exact congrArg (fun a => r • a) (h w)

/-- 整係数特殊化の生成元と関係による表示。同型の構成に幾何学的仮定は要らない。 -/
def integralPresentation : S.Plus ≃+ S.OmegaZ where
  toFun := S.lift S.genZ S.genZ_additive
  invFun := S.backZ
  left_inv := by
    have h : S.backZ.comp (S.lift S.genZ S.genZ_additive) = AddMonoidHom.id S.Plus := by
      apply S.hom_ext
      intro w
      rw [AddMonoidHom.comp_apply, lift_gen, backZ_genZ]
      rfl
    exact DFunLike.congr_fun h
  right_inv := by
    have h : (S.lift S.genZ S.genZ_additive).comp S.backZ = AddMonoidHom.id S.OmegaZ := by
      apply S.extZ
      intro w
      rw [AddMonoidHom.comp_apply, backZ_genZ, lift_gen]
      rfl
    exact DFunLike.congr_fun h
  map_add' := map_add _

theorem integralPresentation_gen (w : S.Word) :
    S.integralPresentation (S.gen w) = S.genZ w :=
  S.lift_gen S.genZ S.genZ_additive w

end H4.LM.System
end

/-! # 自明束と双対束の関係 -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace H4.LM

def Line.dual {T : Scheme.{0}} (l : Line T) : Line T where
  chart := l.chart
  mem := l.mem
  frame x := (l.frame x)⁻¹
  regular x y z hx hy := by
    simpa only [inv_div, inv_div_inv] using (l.regular x y z hx hy).inv

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
    (Y : Source p)

theorem cut_empty (l : Line Y.Y) (h : ∀ x, l.frame x = 1) : Cut p Y l [] := by
  refine ⟨fun _ => 1, [], ?_, isUnit_one, by simp, ?_, by simp, rfl⟩
  · intro x
    simp only [h, Pi.one_apply, inv_one, Units.val_one, mul_one]
    exact GermAt.one x
  · intro z
    simp

theorem trivial_vanishes (t : List (Line Y.Y)) :
    (system p).cl ⟨Y,Line.trivial Y.Y :: t⟩ = 0 := by
  have e : (system p).cut Y (Line.trivial Y.Y) [] := cut_empty Y _ (fun _ => rfl)
  have h := (system p).vanishes (.sect t e)
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (map_zero (system p).P.mkQ)

theorem dual_specialization (l : Line Y.Y) (t : List (Line Y.Y)) :
    (system p).gen ⟨Y,l.dual :: t⟩ = - (system p).gen ⟨Y,l :: t⟩ := by
  have e : (system p).cut Y ((system p).tensor l.dual l) [] :=
    cut_empty Y (l.dual.tensor l) (fun x => inv_mul_cancel (l.frame x))
  have h := (system p).gen_additive.sect t e
  apply eq_neg_of_add_eq_zero_left
  exact ((system p).gen_additive.law (Y := Y) l.dual l t).symm.trans h

end H4.LM
end
end

section
/-! # コボルディズム群上の第一 Chern 類作用素 -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM
namespace System
variable {S : System}

/-- 切断の零スキームの各成分への制限と両立する直線束の族。 -/
structure Bundle (S : System) where
  elem : ∀ Y, S.B Y
  iso : ∀ {w v : S.Word}, S.iso w v →
    S.iso ⟨w.1,w.2 ++ [elem w.1]⟩ ⟨v.1,v.2 ++ [elem v.1]⟩
  excess : ∀ {Y t}, S.excess Y t → S.excess Y (t ++ [elem Y])
  restrict : ∀ {Y l ds}, S.cut Y l ds → ∀ d ∈ ds, d.2 (elem Y) = elem d.1

namespace Bundle
variable (a : S.Bundle)
def append (w : S.Word) : S.Word := ⟨w.1,w.2 ++ [a.elem w.1]⟩
def act : S.Free →ₗ[Λ] S.Free := Finsupp.lmapDomain Λ Λ a.append

theorem act_basis (w : S.Word) : a.act (S.basis w) = S.basis (a.append w) := by
  rw [act, basis, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem act_fiber {Y l ds} (t : List (S.B Y)) (h : S.cut Y l ds) :
    a.act (S.fiberSum ds t) = S.fiberSum ds (t ++ [a.elem Y]) := by
  unfold fiberSum
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  simp only [Function.comp_apply, act_basis, append, onPart, List.map_append,
    List.map_cons, List.map_nil, a.restrict h d hd]

theorem act_series {Y} (l m : S.B Y) (t : List (S.B Y)) :
    a.act (S.series l m t) = S.series l m (t ++ [a.elem Y]) := by
  simp only [series, map_sum, map_smul, act_basis, append, mixed, List.append_assoc]

theorem act_rel {z : S.Free} (h : S.Relation z) : S.Relation (a.act z) := by
  cases h with
  | iso e =>
    rw [map_sub, act_basis, act_basis]
    exact .iso (a.iso e)
  | perm e =>
    rw [map_sub, act_basis, act_basis]
    exact .perm (e.append_right _)
  | @dim Y t e =>
    rw [act_basis]
    apply Relation.dim (t := t ++ [a.elem Y])
    exact e.imp (fun ht => by simp only [List.length_append, List.length_singleton]; omega)
      (fun he => a.excess he)
  | sect t e =>
    rw [map_sub, act_basis, act_fiber a t e]
    exact .sect (t ++ [_]) e
  | law l m t =>
    rw [map_sub, act_basis, act_series]
    exact .law l m (t ++ [_])

def c1 : S.Omega →ₗ[Λ] S.Omega :=
  S.P.mapQ S.P a.act (by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span (a.act_rel hx))

theorem c1_cl (w : S.Word) : a.c1 (S.cl w) = S.cl (a.append w) := by
  erw [c1, cl, Submodule.mapQ_apply, act_basis]
  rfl

theorem commute (b : S.Bundle) (x : S.Omega) : a.c1 (b.c1 x) = b.c1 (a.c1 x) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective S.P x
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [Submodule.Quotient.mk_add, map_add, hx, hy]
  | single w r =>
    have e : Finsupp.single w r = r • S.basis w := by
      rw [basis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, Submodule.Quotient.mk_smul, map_smul, map_smul, map_smul, map_smul]
    apply congrArg (fun y => r • y)
    change a.c1 (b.c1 (S.cl w)) = b.c1 (a.c1 (S.cl w))
    rw [c1_cl, c1_cl, c1_cl, c1_cl]
    have hp : (a.append (b.append w)).2.Perm (b.append (a.append w)).2 := by
      simp only [append, List.append_assoc, List.cons_append, List.nil_append]
      exact (List.Perm.swap _ _ _).append_left _
    have eq := S.vanishes (.perm hp)
    rw [map_sub, sub_eq_zero] at eq
    exact eq

end Bundle
end System

theorem Line.pull_comp {X Y Z : Scheme.{0}} (i : X ⟶ Y) (f : Y ⟶ Z) (l : Line Z) :
    Line.pull (i ≫ f) l = Line.pull i (Line.pull f l) := by
  unfold pull
  congr 1
  funext x z
  apply Units.ext
  change (i ≫ f : X ⟶ Z).stalkMap z ((l.frame (f (i x)) (f (i z))).val) =
    i.stalkMap z (f.stalkMap (i z) ((l.frame (f (i x)) (f (i z))).val))
  rw [Scheme.Hom.stalkMap_comp]
  rfl

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))

theorem same_append (l : Line X) {w v : Decorated p} (h : Same p w v) :
    Same p ⟨w.1, w.2 ++ [Line.pull w.1.f l]⟩ ⟨v.1, v.2 ++ [Line.pull v.1.f l]⟩ := by
  obtain ⟨e,hf,hl⟩ := h
  refine ⟨e,hf,?_⟩
  change List.Forall₂ Line.Equiv (w.2 ++ [Line.pull w.1.f l])
    ((v.2 ++ [Line.pull v.1.f l]).map (Line.pull e.hom))
  rw [List.map_append, List.map_singleton, ← Line.pull_comp, hf]
  exact List.rel_append hl (.cons (Line.Equiv.refl _) .nil)

theorem excess_append (l : Line X) {Y : Source p} {t : List (Line Y.Y)}
    (h : Excess p Y t) : Excess p Y (t ++ [Line.pull Y.f l]) := by
  obtain ⟨Z,q,i,ls,ts,hi,si,sq,qp,dim,eq⟩ := h
  refine ⟨Z,q,i,ls,ts ++ [Line.pull Y.f l],hi,si,sq,qp,dim,?_⟩
  rw [eq, List.append_assoc]

def bundle (l : Line X) : (system p).Bundle where
  elem Y := Line.pull Y.f l
  iso := fun {_ _} => same_append p l
  excess := fun {_ _} => excess_append p l
  restrict := by
    intro Y a ds h d hd
    obtain ⟨s,cs,_,_,_,_,_,eq⟩ := h
    rw [eq] at hd
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
    exact (Line.pull_comp c.i Y.f l).symm.trans (congrArg (fun f => Line.pull f l) c.overBase)

/-- 標的上の直線束を引き戻して列に付け加える操作は商に降りる。 -/
def chern (l : Line X) : Omega p →ₗ[Λ] Omega p := (bundle p l).c1

theorem chern_cl (l : Line X) (Y : Source p) (t : List (Line Y.Y)) :
    chern p l ((system p).cl ⟨Y,t⟩) = (system p).cl ⟨Y,t ++ [Line.pull Y.f l]⟩ :=
  (bundle p l).c1_cl ⟨Y,t⟩

theorem chern_commute (l m : Line X) (x : Omega p) :
    chern p l (chern p m x) = chern p m (chern p l x) :=
  (bundle p l).commute (bundle p m) x

end H4.LM
end
end

