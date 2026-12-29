import H4Codimension

/-! 分裂した直交グラスマン多様体のグラフ開集合上の普遍点。
座標はすべての剰余体について同じ順序で選ぶ。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module MvPolynomial
namespace H4.Orthogonal.BigCell
set_option maxHeartbeats 850000
variable (m : ℕ) (k : Type) [Field k]

abbrev size (m : ℕ) := (m+1) + ((m+1) + 3)

def blocks : Ambient m k ≃ₗ[k] ((Row m ⊕ (Row m ⊕ Fin 3)) → k) where
  toFun v := Sum.elim v.1 (Sum.elim v.2.1 v.2.2)
  invFun v := (fun i => v (.inl i),fun j => v (.inr (.inl j)),fun l => v (.inr (.inr l)))
  left_inv _ := rfl
  right_inv v := by funext i; rcases i with i|i|i <;> rfl
  map_add' x y := by funext i; rcases i with i|i|i <;> rfl
  map_smul' a x := by funext i; rcases i with i|i|i <;> rfl

def flatten : Ambient m k ≃ₗ[k] Vec k (size m) :=
  (blocks m k).trans (LinearEquiv.funCongrLeft k k
    ((Equiv.sumCongr (Equiv.refl (Row m)) finSumFinEquiv).trans finSumFinEquiv).symm)

def quadratic : QuadraticForm k (Ambient m k) :=
  let x : Ambient m k →ₗ[k] (Row m → k) := LinearMap.fst _ _ _
  let tail : Ambient m k →ₗ[k] (Row m → k) × (Fin 3 → k) := LinearMap.snd _ _ _
  let y := (LinearMap.fst k _ _).comp tail
  let z := (LinearMap.snd k _ _).comp tail
  (∑ i : Row m, QuadraticMap.linMulLin ((LinearMap.proj i).comp x)
    ((LinearMap.proj i).comp y)) +
  ∑ l : Fin 3, QuadraticMap.linMulLin ((LinearMap.proj l).comp z)
    ((LinearMap.proj l).comp z)

theorem quadratic_eval (v : Ambient m k) : quadratic m k v = form v := by
  simp [quadratic, form, dot, QuadraticMap.linMulLin_apply]

def standardForm : Form k (size m) :=
  (quadratic m k).comp (flatten m k).symm.toLinearMap

def standardFrame : Frame (standardForm m k) m where
  e := flatten m k
  split v := by simp [standardForm,quadratic_eval]

/-- Spec の点における座標の値。 -/
def value (x : affine m k) : Ring m k →+* (affine m k).residueField x :=
  letI : x.asIdeal.IsPrime := (show PrimeSpectrum (Ring m k) from x).isPrime
  (Scheme.Spec.residueFieldIso (.of (Ring m k)) x).inv.hom.comp
    (algebraMap (Ring m k) x.asIdeal.ResidueField)

theorem ker_value (x : affine m k) : RingHom.ker (value m k x) = x.asIdeal := by
  letI : x.asIdeal.IsPrime := (show PrimeSpectrum (Ring m k) from x).isPrime
  let g : x.asIdeal.ResidueField →+* (affine m k).residueField x := (Scheme.Spec.residueFieldIso (.of (Ring m k)) x).inv.hom
  have hi : Function.Injective g := g.injective
  ext a
  rw [RingHom.mem_ker, value, RingHom.comp_apply, ← map_zero g, hi.eq_iff]
  exact (RingHom.mem_ker (f := algebraMap (Ring m k) x.asIdeal.ResidueField)).symm.trans
    (by rw [Ideal.ker_algebraMap_residueField])

def normalAt (x : affine m k) (i : Normal m) := value m k x (C (X i))
def alongAt (x : affine m k) (i : Along m) := value m k x (X i)

def universalPlane (x : affine m k) :
    OGr (standardForm m ((affine m k).residueField x)) (m+1) :=
  (standardFrame m _).plane (normalAt m k x) (alongAt m k x)

theorem incidence_at (x : affine m k) :
    x ∈ closure ({incidencePt m k} : Set (affine m k)) ↔
      (standardFrame m _).line.val.submodule ≤ (universalPlane m k x).U := by
  have h := point_equations m k (value m k x)
  dsimp only at h
  rw [contains_iff,ker_value] at h
  rw [universalPlane,Frame.contains]
  refine Iff.trans ?_ h.symm
  change (x : PrimeSpectrum (Ring m k)) ∈
    closure ({⟨pointIdeal m k,_⟩} : Set (PrimeSpectrum (Ring m k))) ↔ _
  rw [PrimeSpectrum.closure_singleton]
  rfl

theorem schubert_at (x : affine m k) :
    x ∈ closure ({schubertPt m k} : Set (affine m k)) ↔
    m ≤ finrank ((affine m k).residueField x)
      ((universalPlane m k x).U ⊓ (standardFrame m _).base.U :
        Submodule ((affine m k).residueField x) _) := by
  have h := opposite_equations m k (value m k x)
  dsimp only at h
  rw [opposite_iff,ker_value] at h
  rw [universalPlane,Frame.rank_condition]
  refine Iff.trans ?_ h.symm
  change (x : PrimeSpectrum (Ring m k)) ∈
    closure ({⟨oppositeIdeal m k,_⟩} : Set (PrimeSpectrum (Ring m k))) ↔ _
  rw [PrimeSpectrum.closure_singleton]
  rfl

/-- 標準開集合そのものに対する、仮定のない Realization。 -/
def chartRealization : Realization (𝟙 (affine m k)) (size m) where
  q x := standardForm m ((affine m k).residueField x)
  frame _ := standardFrame m _
  plane := universalPlane m k
  graph_open x := iff_of_true ⟨x,rfl⟩ ⟨normalAt m k x,alongAt m k x,rfl⟩
  incidence := incidence_at m k
  schubert := schubert_at m k

end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.chartRealization
end
