import H4ChowRestriction
import H4OrdinarySeed
import Mathlib.Algebra.Module.ZMod

/-!
# CH(P; ℤ/8)[t]/(t³) の加法群上の補正順像

定数項は通常の基本サイクルの順像で固定する。残りの二つの項だけを
入力とし、v = −2t の作用、還元、一般ファイバーへの制限を構成する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM.Truncated
open Generic Generic.Cycles Generic.Cycles.Product Corrected
variable {k : Type} [Field k] {P T X V : Scheme.{0}} {p : P ⟶ Spec (.of k)}

scoped instance modEight (P : Scheme.{0}) : Module (ZMod 8) (CH P 8) :=
  AddCommGroup.zmodModule fun x => by
    rw [← natCast_zsmul]
    exact multiple_zero 8 x

abbrev Carrier (P : Scheme.{0}) := CH P 8 × CH P 8 × CH P 8

def timesV (P : Scheme.{0}) : Module.End (ZMod 8) (Carrier P) :=
  AddMonoidHom.toZModLinearMap 8 {
    toFun := fun x => (0,(-2 : ℤ) • x.1,(-2 : ℤ) • x.2.1)
    map_zero' := by simp
    map_add' := by intros; simp [smul_add,add_comm] }

theorem square (x : Carrier P) : timesV P (timesV P x) = (0,0,(4 : ℤ) • x.1) := by
  change (0,(-2 : ℤ) • (0 : CH P 8),(-2 : ℤ) • ((-2 : ℤ) • x.1)) = _
  rw [smul_zero,smul_smul,show (-2 : ℤ) * -2 = 4 by decide]

/-- t と t² の係数を順に指定する。 -/
abbrev Terms (p : P ⟶ Spec (.of k)) := Source p → CH P 8 × CH P 8

def corrected (u : Terms p) : Corrected p (Carrier P) where
  gen a := (a.degree • prime 8 a.image, u a)
  v := timesV P
  cube := by
    apply LinearMap.ext
    intro x
    change timesV P (timesV P (timesV P x)) = 0
    rw [square (timesV P x)]
    change (0,0,(4 : ℤ) • (0 : CH P 8)) = _
    rw [smul_zero]
    rfl

def reduction (u : Terms p) : (corrected u).Reduction where
  red := AddMonoidHom.fst _ _
  on_gen _ := rfl
  on_v _ := rfl

def restrictAll (r : CH P 8 →+ CH T 8) : Carrier P →ₗ[ZMod 8] Carrier T :=
  AddMonoidHom.toZModLinearMap 8 {
    toFun := fun x => (r x.1,r x.2.1,r x.2.2)
    map_zero' := by simp
    map_add' := by intros; simp }

def read (a b c : CH P 8 →+ ZMod 8) : Carrier P →+ Triple where
  toFun x := (a x.1,b x.2.1,c x.2.2)
  map_zero' := by simp
  map_add' := by intros; simp

theorem read_square (a b c : CH P 8 →+ ZMod 8) (x : Carrier P) :
    read a b c (timesV P (timesV P x)) = (0,0,4 * c x.1) := by
  rw [square]
  simp [read,zsmul_eq_mul]

theorem read_gen_square (u : Terms p) (a b c : CH P 8 →+ ZMod 8)
    (z : Source p) (h : z.degree = 1) :
    read a b c ((corrected u).v ((corrected u).v ((corrected u).gen z))) =
      (0,0,4 * c (prime 8 z.image)) := by
  apply (read_square a b c ((corrected u).gen z)).trans
  change (0,0,4 * c (z.degree • prime 8 z.image)) = _
  rw [h,one_smul]

open H4.LM.BaseChange _root_.Kaplansky

/-- 終端の top に必要な読み取りを通常の素サイクル上の比較に帰着する。 -/
theorem top [IsIntegral P] [AlgebraicGeometry.IsNoetherian T]
    (u : Terms p) (a b c : CH P 8 →+ ZMod 8) (j : T ⟶ P) (pair : CH T 8 →+ ZMod 8)
    (hc : ∀ x : P, pointCodim x = 8 →
      c (prime 8 x) = pair (cl 8 (pullCycle j (Finsupp.single x 1))))
    (z : Source p) (hz : codim z = 8) (hd : z.degree = 1) :
    read a b c ((corrected u).v ((corrected u).v ((corrected u).gen z))) =
      (0,0,4 * pair (cl 8 (pullCycle j (Finsupp.single z.image 1)))) := by
  rw [read_gen_square _ _ _ _ _ hd,hc _ ((pointCodim_image z (by rw [hd]; decide)).trans hz)]

def sumRead (a b c : CH P 8 →+ ZMod 8) : Carrier P →+ ZMod 8 where
  toFun x := a x.1 + b x.2.1 + c x.2.2
  map_zero' := by simp
  map_add' := by intros; simp; abel

/-- 初期値では通常の余次元 8 の生成元で c の偶性を調べればよい。 -/
theorem seed [IsIntegral P] (u : Terms p) (a b c : CH P 8 →+ ZMod 8) {r : Resolution p}
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (g₂ : Generators (reduction u) 2 (sumRead a b c))
    (g₅ : Generators (reduction u) 5 ((sumRead a b c).comp (timesV P).toAddMonoidHom))
    (classes : Set (CH P 8)) (span : chow P 8 ≤ AddSubgroup.closure classes)
    (zero : ∀ z ∈ classes, 4 * c z = 0)
    (coord : (corrected u).M 2 → Coeff)
    (hw : ∀ x : (corrected u).M 2, read a b c x = encode (coord x))
    (x : (corrected u).M 2) : ∃ m n, same (coord x) (generated m n) := by
  refine Generators.seed_of_ordinary h₂ h₅ g₂ g₅ ((4 : ℤ) • c) ?_ classes span ?_ coord ?_ x
  · intro z _
    change sumRead a b c (timesV P (timesV P ((corrected u).gen z))) = _
    rw [square]
    simp [sumRead,corrected]
  · intro z hz
    simpa [zsmul_eq_mul] using zero z hz
  · intro y
    have he := congrArg (fun t : Triple => t.1 + t.2.1 + t.2.2) (hw y)
    simpa [sumRead,read,encode,weight,sub_eq_add_neg,neg_mul] using he

variable [IsIntegral X] (s : X ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [LocallyOfFiniteType v]
  [IsIntegral (total s v)] [IsIntegral (fiber s v)]
local infixr:80 " ≫ₛ " => CategoryStruct.comp

theorem compatible
    (u : Terms (pullback.fst s v ≫ₛ s)) (w : Terms (pullback.fst (eta X ≫ₛ s) v))
    (h : ∀ (a : Source (pullback.fst (eta X ≫ₛ s) v))
      (b : Source (pullback.fst s v ≫ₛ s)) (i : a.Y ⟶ b.Y), IsPullback i a.f b.f (incl s v) →
      (resCH s v 8 (u b).1, resCH s v 8 (u b).2) = w a) :
    Compatible (corrected u) (corrected w) (incl s v) (restrictAll (resCH s v 8)) where
  mul_v x := by
    change (resCH s v 8 0,resCH s v 8 ((-2 : ℤ) • x.1),resCH s v 8 ((-2 : ℤ) • x.2.1)) =
      (0,(-2 : ℤ) • resCH s v 8 x.1,(-2 : ℤ) • resCH s v 8 x.2.1)
    rw [map_zero,map_zsmul,map_zsmul]
  baseChange a b i hi :=
    Prod.ext (fundamental_resCH s v a b i hi 8) (h a b i hi)

#print axioms read_square
#print axioms read_gen_square
#print axioms top
#print axioms seed
#print axioms compatible
end H4.LM.Truncated
end
