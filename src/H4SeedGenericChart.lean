import H4SeedIncidenceBundle

/-!
# 貼り合わせた入射多様体の一般ファイバーの方程式

試験スキームの上で、対称行列の空間への二つの射が等しい条件を
Kap15 の対角形式に対する 6 平面の全等方性で表す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Kap15
namespace H4.Generic.IncidenceChart.Atlas
open H4.Generic.Cycles.Diagonal H4.LM.Segre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G Y : Scheme.{0}} {𝒰 : G.OpenCover.{0}} [Category.{0} 𝒰.I₀]
  [𝒰.LocallyDirected] (a : Atlas 𝒰) (s : G ⟶ Spec (.of ℚ))
  (x : Y ⟶ Spec (.of Symmetric.F))

private theorem at_generic (j : Symmetric.Entries) :
    H4.LM.Segre.read (x ≫ Symmetric.eta) (MvPolynomial.X j) =
      H4.LM.Segre.read x (Symmetric.entry j) := by
  rw [Symmetric.eta,← Category.assoc,read_spec]
  change H4.LM.Segre.read (x ≫ Spec.map (CommRingCat.ofHom Symmetric.changeField)) _ = _
  rw [read_spec,Symmetric.changeField_X]

def specialized := Symmetric.generic.map ((H4.LM.Segre.read x).comp Symmetric.changeField)

private theorem symm_specialized : (specialized x).IsSymm := by
  rw [specialized,Symmetric.gram_algebra]
  exact gram_symm _ _

private theorem specialized_entry (j : Symmetric.Entries) :
    specialized x j.val.1 j.val.2 = H4.LM.Segre.read x (Symmetric.entry j) := by
  rcases j with ⟨⟨i,j⟩,h⟩
  change i ≤ j at h
  change (Symmetric.generic.map Symmetric.changeField).map (H4.LM.Segre.read x) i j = _
  rw [Symmetric.gram_generic]
  rfl

theorem matrix_iff (i : 𝒰.I₀) (f : Y ⟶ Space (𝒰.X i)) :
    (f ≫ a.localMatrix s i) = (x ≫ Symmetric.eta) ↔
      (a.plane i).form f = specialized x := by
  have entry (j : Symmetric.Entries) :
      H4.LM.Segre.read (f ≫ a.localMatrix s i) (MvPolynomial.X j) =
      (a.plane i).form f j.val.1 j.val.2 := by
    rw [read_comp,local_entry]; rfl
  constructor
  · intro h
    have e (m n : V) (hm : m ≤ n) : (a.plane i).form f m n = specialized x m n := by
      let j : Symmetric.Entries := ⟨(m,n),hm⟩
      exact (entry j).symm.trans (by rw [h,at_generic]; exact (specialized_entry x j).symm)
    ext m n
    rcases le_total m n with l|l
    · exact e m n l
    · rw [((a.plane i).fits f).1.apply n m, (symm_specialized x).apply n m]
      exact e n m l
  · intro h
    apply read_mono
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro j
    rw [entry,h,specialized_entry,at_generic]

variable [Quiver.IsThin 𝒰.I₀]

/-- Z → S と一般点のファイバー積を、対角形式の標準的な方程式で記述する。
    左辺の商写像は transport の p T⁻¹ である。 -/
theorem generic_chart (i : 𝒰.I₀) (u : Y ⟶ 𝒰.X i) :
    let f := H4.LM.Segre.read x
    let b := Symmetric.T.map f * (a.plane i).i.map u.appTop.hom
    bᵀ * diagonal (f.comp Symmetric.embed ∘ coeff₀) * b = 0 ↔
      ∃! z : Y ⟶ Space (𝒰.X i), (z ≫ proj _) = u ∧
        (z ≫ a.chart i ≫ a.parameters s) = (x ≫ Symmetric.eta) := by
  obtain ⟨_,_,_,_,_,h⟩ := Symmetric.transport (H4.LM.Segre.read x)
    ((a.plane i).split.map u.appTop.hom)
  dsimp only
  rw [h]
  simp_rw [a.parameters_chart, a.matrix_iff]
  exact (and_iff_right (symm_specialized x)).symm.trans (represents_frame (a.plane i).split u _)

#print axioms generic_chart
end H4.Generic.IncidenceChart.Atlas
end
