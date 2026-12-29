import H4CorrectedSpread
import Kaplansky.Tower

/-!
# 命題 9、15 変数の場合の式 (10) と一段の保存

分裂後の二つの切断成分の順像を使う。m = 14 − 3 = 11。
点での値は一般ファイバーへの制限から読む。延長の存在は広中の定理から導く。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kaplansky
namespace H4.LM.Corrected
open Generic Generic.Cycles
universe u

abbrev Triple := ZMod 8 × ZMod 8 × ZMod 8

/-- 1, t, t² の係数。v = −2t なので b と c の法はそれぞれ 4 と 2。 -/
def encode (x : Coeff) : Triple := (x.a, ((-2 * x.b : ℤ) : ZMod 8), ((4 * x.c : ℤ) : ZMod 8))

theorem encode_eq {x y : Coeff} : encode x = encode y ↔ same x y := by
  rw [← embed_iff]
  simp only [encode, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff']
  norm_num

theorem encode_plus (x y : Coeff) : encode (plus x y) = encode x + encode y := by
  simp [encode, plus, mul_add]

variable {k K : Type} [Field k] [Field K] {P V : Scheme.{0}}
    {p : P ⟶ Spec (.of k)} {q : V ⟶ Spec (.of K)}
    [IsIntegral P] [IsIntegral V]
    {A B E L F G CM CL CK W : Type u}
    [AddCommGroup A] [Module (ZMod 8) A] [AddCommGroup B] [Module (ZMod 8) B]
    [AddCommGroup W]

/-- E, F は基礎体と旗の体での M²。W は分裂後の周囲の群。
    plane と point は ℓ₃ と tℓ₀ に対する順像の値。 -/
structure Projection (C : Corrected p A) (D : Corrected q B) (ρ : A →ₗ[ZMod 8] B)
    (base : E → Coeff) (tail : D.M 5 → Coeff) (flag : F → Coeff)
    (W : Type u) [AddCommGroup W] where
  z : C.M 5 → E
  proj : C.M 5 → F
  plane : C.M 5 → W
  point : B → W
  atBase : E → W
  atFlag : F → W
  coords : W →+ Triple
  base_eq : ∀ x, coords (atBase x) = encode (base x)
  flag_eq : ∀ y, coords (atFlag y) = encode (flag y)
  point_eq : ∀ γ : D.M 5, coords ((-2 : ℤ) • point γ) = encode (shift (tail γ))
  section_push : ∀ α, (2 : ℤ) • plane α + (22 : ℤ) • point (ρ α) = atBase (z α)
  plane_push : ∀ α, plane α + (12 : ℤ) • point (ρ α) = atFlag (proj α)

variable {C : Corrected p A} {D : Corrected q B} {ρ : A →ₗ[ZMod 8] B}
    {base : E → Coeff} {tail : D.M 5 → Coeff} {flag : F → Coeff}

def Projection.transfer (r : Projection C D ρ base tail flag W)
    (lift : ∀ γ : D.M 5, ∃ α : C.M 5, ρ α = γ) :
    Transfer E (D.M 5) F (C.M 5) W 11 base tail flag where
  Special := {x : W × Coeff // r.coords x.1 = encode x.2}
  read x := x.1.1
  coord x := x.1.2
  z := r.z
  p := r.proj
  atBase x := ⟨(r.atBase x, base x), r.base_eq x⟩
  atFlag y := ⟨(r.atFlag y, flag y), r.flag_eq y⟩
  atPoint γ := ⟨((-2 : ℤ) • r.point γ, shift (tail γ)), r.point_eq γ⟩
  base_eq _ := rfl
  flag_eq _ := rfl
  point_eq _ := rfl
  eval α x := x.plane • r.plane α + x.point • r.point (ρ α)
  add α x y := by simp only [addSlice, add_smul]; abel
  section_push α := r.section_push α
  plane_push α := by
    simpa only [planeClass, one_smul, show (11 : ℤ) + 1 = 12 by decide] using r.plane_push α
  spread γ := by
    obtain ⟨α, hα⟩ := lift γ
    exact ⟨α, by simp [vPoint, hα]⟩
  reflect x y z w h := by
    apply encode_eq.mp
    rw [encode_plus, encode_plus, ← x.property, ← y.property, ← z.property, ← w.property,
      h, map_add, map_add]

section Product
variable {X S : Scheme.{0}} [IsIntegral X] [CharZero k]
  (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
  (step : BlowupPreservesQP k) (s : X ⟶ Spec (.of k)) (v : S ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [LocallyOfFiniteType v] [QuasiCompact v]
  [IsIntegral (total s v)] [IsIntegral (fiber s v)]
  (ambient : ProjectiveAmbient (pullback.fst s v ≫ s))
  (M₀ : Corrected (pullback.fst s v ≫ s) A)
  (Mη : Corrected (pullback.fst (eta X ≫ s) v) B)
  (restriction : A →ₗ[ZMod 8] B) (compat : Compatible M₀ Mη (incl s v) restriction)

include res step ambient compat

/-- 生成元の基底変換と二つの射影公式から式 (10) を得る。 -/
theorem eq10 {b : E → Coeff} {t : Mη.M 5 → Coeff} {f : F → Coeff}
    (r : Projection M₀ Mη restriction b t f W) (γ : Mη.M 5) :
    ∃ z u, same (b z) (plus (twice (f u)) (shift (t γ))) :=
  Kaplansky.eq10 (r.transfer (spreadProduct res step s v ambient M₀ Mη restriction compat 5)) γ

/-- 式 (8) の還元データと旗の最終段のテストを用いて保存を導く。 -/
theorem preserve {b : E → Coeff}
    (l : Layer E L (Mη.M 5) CM CL b) (a : Layer E F G CM CK b)
    (r : Projection M₀ Mη restriction b l.tail a.coord W)
    (test : FlagTest G a.tail) (h : Good b) : Good l.coord :=
  Kaplansky.preserve l a
    (r.transfer (spreadProduct res step s v ambient M₀ Mη restriction compat 5))
    (flag_even test) h

end Product
#print axioms eq10
#print axioms preserve
end H4.LM.Corrected
end
