import H4LogDivisor
import H4PrincipalDrop
import H4CorrectedDivisor

/-!
# 通常のノルム公式から補正された主因子の消滅へ

H4 の DivisorAt と LevineMorelGraded の局所単元による DivOf を接続する。
双有理な場合のノルムは恒等写像になる。一般の Chow 群での降下と
補正した主因子に同じ等次元ノルム公式を使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
namespace H4.LM
open LogModel
variable {k : Type} [Field k] {P T : Scheme.{0}} {p : P ⟶ Spec (.of k)}

def NormFormula (f : T ⟶ P) : Prop :=
  ∀ (x : T) (u : kappa x) (z : Z T), DivisorAt x u z →
    Order.height x = Order.height (f x) →
    DivisorAt (f x) (residueNorm f x u) (directImage f z)

theorem divOf_iff_at {x : T} {u : (LocalRing x)ˣ} {z : Z T} :
    DivOf x u z ↔ DivisorAt x (IsLocalRing.residue _ u.val) z := by
  constructor
  · exact fun h => ⟨(IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit,
      h.1,fun y e => (order_iff_field _ _ _).mp (h.2 y e)⟩
  · exact fun h => ⟨h.2.1,fun y e => (order_iff_field _ _ _).mpr (h.2.2 y e)⟩

theorem norm_pull_unit (f : T ⟶ P) (x : T)
    (h : Function.Bijective (f.residueFieldMap x).hom) (u : (LocalRing (f x))ˣ) :
    residueNorm f x (IsLocalRing.residue _ ((f.stalkMap x).hom u.val)) =
      IsLocalRing.residue _ u.val := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have he : IsLocalRing.residue _ ((f.stalkMap x).hom u.val) =
      algebraMap (P.residueField (f x)) (T.residueField x) (IsLocalRing.residue _ u.val) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap f x))
      u.val).symm
  rw [he]
  change Algebra.norm (P.residueField (f x)) (algebraMap _ (T.residueField x) _) = _
  have hd : Module.finrank (P.residueField (f x)) (T.residueField x) = 1 :=
    Module.finrank_of_bijective_algebraMap h
  erw [Algebra.norm_algebraMap,hd,pow_one]

theorem birationalPush_of_norm (norm : ∀ W : Source p, NormFormula W.f) :
    BirationalPush p := by
  intro W h u z hz
  have eq := norm W _ _ z (divOf_iff_at.mp hz) h.1
  have he : residueNorm W.f (genericPoint W.Y)
      (IsLocalRing.residue _ (pullFunction W u).val) = IsLocalRing.residue _ u.val :=
    norm_pull_unit W.f _ h.2 u
  rw [he] at eq
  exact divOf_iff_at.mpr eq

theorem graph_of_norm (log : LogResolution p) (norm : ∀ W : Source p, NormFormula W.f) :
    (images p).GraphInput :=
  log.graph (birationalPush_of_norm norm)

namespace Corrected
variable [IsIntegral P] {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
    {C : Corrected p A} {r : Resolution p} {d : ℤ}

/-- グラフのサイクル等式を仮定せず、局所因子分解とノルムから得る。 -/
theorem DivisorLaw.principal (L : C.DivisorLaw d) (deg : C.DegreeFormula r d)
    (log : LogResolution p) (norm : ∀ W : Source p, NormFormula W.f)
    (z : Z P) (hz : Principal z) :
    C.liftCycle r d z ∈ C.multiples d :=
  (L.formula deg (graph_of_norm log norm)).principal z hz

#print axioms norm_pull_unit
#print axioms graph_of_norm
#print axioms DivisorLaw.principal
end Corrected
end H4.LM
end
