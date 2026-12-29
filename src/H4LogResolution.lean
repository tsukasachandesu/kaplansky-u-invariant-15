import H4LogPrime
import H4LogFactors

/-!
# 標数零の準射影スキーム上の主因子の解消

H4 の LogResolution と Principalization の両方を構成する。
既に Resolution を選んでいる場合にはそのモデルから出発できる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
namespace H4.LM
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

namespace LogModel

theorem Factors.localFibers {Y : Source p} {u : (LocalRing (genericPoint Y.Y))ˣ}
    {A B : List (Prime Y)} (h : Factors u A B) : LocalFibers u A B := by
  intro y
  obtain ⟨v,hv⟩ := h y
  refine ⟨equations A y * v.val,equations B y,?_,?_,fiberIdeal_eq ..⟩
  · have e : productAt A y * atGenericUnit y v = u * productAt B y := by
      rw [hv,mul_assoc,div_mul_cancel,mul_comm]
    rw [map_mul,equations_generic,equations_generic]
    exact congrArg Units.val e
  · rw [fiberIdeal_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨v,rfl⟩

end LogModel

namespace IAS
open LogModel
variable [CharZero k]

/-- 既存の像の解消から出発し、零点と極を同時に主化する。 -/
theorem principalization (r : Resolution p) : Principalization p := by
  intro x u
  obtain ⟨Y,e,b,ds,h⟩ := resolve_primes r x u
  obtain ⟨A,B,hf⟩ := factors_of_support ds (pullFunction Y (e.symm ▸ u)) h
  exact ⟨Y,e,b,A,B,hf.localFibers⟩

/-- 有限型の準射影的標的では像の解消も IAS で構成する。 -/
theorem logResolution (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (qp : QuasiProjective p) : LogResolution p :=
  (principalization (resolution p qp)).log

#check @principalization
#print axioms principalization
#check @logResolution
#print axioms logResolution
end IAS
end H4.LM
end
