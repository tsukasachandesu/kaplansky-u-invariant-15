import H4SeedSymmetric
import H4SeedSplitting

/-!
# §8.1 の一般点と普遍商の座標変換

一般対称行列の関数体を K₀ 上の 105 変数の有理関数体 F で表す。
任意の F 代数で i を T i に移すと、商写像は p T⁻¹ になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Kap15
  OAI.NumberTheory.BirchSwinnertonDyer.Matrix
open scoped nonZeroDivisors
namespace H4.Generic.Cycles.Diagonal.Symmetric
open H4.Generic.IncidenceChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- 一般対称行列の関数体からの同型。 -/
def fieldIso : CommRingCat.of K ≅ CommRingCat.of F := by
  let f := CommRingCat.ofHom changeField
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr bijective
  exact asIso f

def eta : Spec (.of F) ⟶ Spec (.of Base) :=
  (Scheme.Spec.mapIso fieldIso.op).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Base K))

instance eta_preimmersion : IsPreimmersion eta := by
  have : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap Base K))) :=
    IsPreimmersion.of_isLocalization Base⁰
  unfold eta
  infer_instance

instance eta_flat : Flat eta := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap Base K))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K Base⁰))
  unfold eta
  infer_instance

variable {A : Type} [CommRing A] {i : Matrix I U A} {p : Matrix W I A}

/-- 分裂つき普遍完全列の同型。部分束と商束の座標は固定する。 -/
def move (e : Splitting i p) (g h : Mat A) (hg : h * g = 1) (gh : g * h = 1) :
    Splitting (g * i) (p * h) where
  r := e.r * h
  s := g * e.s
  zero := by rw [Matrix.mul_assoc,← Matrix.mul_assoc h,hg,Matrix.one_mul,e.zero]
  ri := by rw [Matrix.mul_assoc,← Matrix.mul_assoc h,hg,Matrix.one_mul,e.ri]
  ps := by rw [Matrix.mul_assoc,← Matrix.mul_assoc h,hg,Matrix.one_mul,e.ps]
  id := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc g e.s, ← Matrix.mul_add,
      ← Matrix.mul_assoc i, ← Matrix.mul_assoc e.s, ← Matrix.add_mul,
      e.id, Matrix.one_mul, gh]

theorem gram_algebra (f : F →+* A) :
    generic.map (f.comp changeField) = gram (f ∘ d) (T.map f) := by
  change (generic.map changeField).map f = _
  rw [gram_generic,gram,Matrix.map_mul,Matrix.map_mul,transpose_map]
  have hd : (diagonal d).map f = diagonal (f ∘ d) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [hd]; rfl

theorem transport (f : F →+* A) (e : Splitting i p) :
    ∃ h : Mat A, h * T.map f = 1 ∧ T.map f * h = 1 ∧
      Nonempty (Splitting (T.map f * i) (p * h)) ∧ (p * h) * T.map f = p ∧
      (T.map f * i)ᵀ * diagonal (f.comp embed ∘ coeff₀) * (T.map f * i) =
        iᵀ * generic.map (f.comp changeField) * i := by
  have left : (T⁻¹).map f * T.map f = 1 := by
    rw [← Matrix.map_mul,Matrix.nonsing_inv_mul _ upper.unit,Matrix.map_one f (map_zero f) (map_one f)]
  have right : T.map f * (T⁻¹).map f = 1 := by
    rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ upper.unit,Matrix.map_one f (map_zero f) (map_one f)]
  refine ⟨(T⁻¹).map f,left,right,⟨move e _ _ left right⟩,?_,?_⟩
  · rw [Matrix.mul_assoc,left,Matrix.mul_one]
  · rw [gram_algebra,gram,transpose_mul]
    simp only [Matrix.mul_assoc]
    rfl

#print axioms fieldIso
#print axioms eta_flat
#print axioms transport
end H4.Generic.Cycles.Diagonal.Symmetric
end
