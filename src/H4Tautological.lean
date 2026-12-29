import H4GraphOpen
import H4OG

/-! 普遍商の各点でのファイバーから Realization を構成する。 -/
noncomputable section
open Module AlgebraicGeometry CategoryTheory Topology
namespace H4.Orthogonal.BigCell
variable {m n : ℕ} {k : Type} [Field k] {V : Scheme.{0}}
set_option maxHeartbeats 1050000

/-- 標準開集合の非空な切片が一般点を決定する。 -/
theorem closure_from_chart (j : affine m k ⟶ V) [IsOpenImmersion j]
    (x : affine m k) (Z : Set V) (hc : IsClosed Z) (hi : IsPreirreducible Z)
    (e : ∀ y, j y ∈ Z ↔ y ∈ closure ({x} : Set (affine m k))) :
    closure ({j x} : Set V) = Z := by
  have hx := (e x).mpr (subset_closure (Set.mem_singleton x))
  refine le_antisymm (closure_minimal (Set.singleton_subset_iff.mpr hx) hc) ?_
  apply Set.Subset.trans (subset_closure_inter_of_isPreirreducible_of_isOpen hi
    j.isOpenEmbedding.isOpen_range ⟨_,hx,x,rfl⟩)
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨hy,y,rfl⟩
  exact specializes_iff_mem_closure.mp
    ((specializes_iff_mem_closure.mpr ((e y).mp hy)).map j.continuous)

/-- 残差体上で普遍商の核を読む。商の階数が n-(m+1) という mathlib の規約を用いる。 -/
structure Tautological (V : Scheme.{0}) (m n : ℕ) where
  le : m+1 ≤ n
  q : ∀ v : V, Form (V.residueField v) n
  frame : ∀ v, Frame (q v) m
  quot : ∀ v, Grassmannian (V.residueField v) (Vec (V.residueField v) n) (n-(m+1))
  isotropic : ∀ v x, x ∈ (quot v).toSubmodule → q v x = 0

namespace Tautological
variable (d : Tautological V m n)

def plane (v : V) : OGr (d.q v) (m+1) :=
  (OG.quotientEquiv (d.q v) d.le).symm ⟨d.quot v,d.isotropic v⟩

def incident : Set V := {v | (d.frame v).line.val.submodule ≤ (d.quot v).toSubmodule}
def opposite : Set V := {v | m ≤ finrank (V.residueField v)
    ((d.quot v).toSubmodule ⊓ (d.frame v).base.U : Submodule (V.residueField v) _)}

variable (j : affine m k ⟶ V) [IsOpenImmersion j]

def atPoint (x : affine m k) : Ring m k →+* V.residueField (j x) :=
  let e : V.residueField (j x) ≃+* (affine m k).residueField x :=
    IsLocalRing.ResidueField.mapEquiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  e.symm.toRingHom.comp (value m k x)

theorem ker_atPoint (x : affine m k) : RingHom.ker (atPoint j x) = x.asIdeal := by
  unfold atPoint
  dsimp only
  ext a
  rw [← ker_value m k x, RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply]
  simp

/-- 筆頭ブロックの可逆性で指定した開集合と、そこでの普遍商の座標表示。
二つの閉包の式はこの入力に含めない。 -/
structure StandardChart : Prop where
  open_iff : ∀ v, v ∈ Set.range j ↔ Function.Bijective ((d.frame v).pivot (d.plane v))
  kernel : ∀ x, (d.quot (j x)).toSubmodule =
    ((d.frame (j x)).plane
      (fun i => atPoint j x (MvPolynomial.C (MvPolynomial.X i)))
      (fun l => atPoint j x (MvPolynomial.X l))).U

def realization (g : d.StandardChart j)
    (ci : IsClosed d.incident) (ii : IsPreirreducible d.incident)
    (cs : IsClosed d.opposite) (irre : IsPreirreducible d.opposite) :
    Realization j n where
  q := d.q
  frame := d.frame
  plane := d.plane
  graph_open v := (g.open_iff v).trans ((d.frame v).pivot_iff _)
  incidence v := by
    change _ ↔ v ∈ d.incident
    rw [closure_from_chart j _ _ ci ii]
    intro x
    change (d.frame (j x)).line.val.submodule ≤ (d.quot (j x)).toSubmodule ↔ _
    rw [g.kernel,Frame.contains]
    have h := point_equations m k (atPoint j x)
    dsimp only at h
    rw [contains_iff,ker_atPoint] at h
    refine h.trans ?_
    change _ ↔ (x : PrimeSpectrum (Ring m k)) ∈
      closure ({⟨pointIdeal m k,_⟩} : Set (PrimeSpectrum (Ring m k)))
    rw [PrimeSpectrum.closure_singleton]
    rfl
  schubert v := by
    change _ ↔ v ∈ d.opposite
    rw [closure_from_chart j _ _ cs irre]
    intro x
    change m ≤ finrank _ ((d.quot (j x)).toSubmodule ⊓ (d.frame (j x)).base.U :
      Submodule (V.residueField (j x)) _) ↔ _
    rw [g.kernel,Frame.rank_condition]
    have h := opposite_equations m k (atPoint j x)
    dsimp only at h
    rw [opposite_iff,ker_atPoint] at h
    refine h.trans ?_
    change _ ↔ (x : PrimeSpectrum (Ring m k)) ∈
      closure ({⟨oppositeIdeal m k,_⟩} : Set (PrimeSpectrum (Ring m k)))
    rw [PrimeSpectrum.closure_singleton]
    rfl

end Tautological
end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.Tautological.realization
end
