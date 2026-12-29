import H4SeedSplitting
import H4SeedRestriction

/-!
# 入射条件から Chow 群に必要な階数を導く

体値点の上で U と Q の基底を一度ずつ選ぶ。ファイバーの同型は
任意の試験スキーム上での入射条件から構成する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
  OAI.NumberTheory.BirchSwinnertonDyer.Matrix
namespace H4.Generic.IncidenceChart
open H4.Generic.Cycles.Frame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X Y Z : Scheme.{0}} {i : Matrix V U Γ(X, ⊤)} {p : Matrix W V Γ(X, ⊤)}
  {q : Y ⟶ X} {A : Matrix V V Γ(Y, ⊤)}

/-- Y は X 上で i による制限が零となる対称形式を分類する。 -/
structure Presents (i : Matrix V U Γ(X, ⊤)) (q : Y ⟶ X) (A : Matrix V V Γ(Y, ⊤)) : Prop where
  valid : A.IsSymm ∧ (i.map q.appTop.hom)ᵀ * A * i.map q.appTop.hom = 0
  lift : ∀ {T : Scheme.{0}} (u : T ⟶ X) (B : Matrix V V Γ(T, ⊤)),
    B.IsSymm ∧ (i.map u.appTop.hom)ᵀ * B * i.map u.appTop.hom = 0 →
    ∃! f : T ⟶ Y, (f ≫ q) = u ∧ A.map f.appTop.hom = B

namespace Presents

theorem affine (e : Splitting i p) :
    Presents i (𝔸(Coord; X) ↘ X) (universalForm e) where
  valid := writeForm_mem (e.map (𝔸(Coord; X) ↘ X).appTop.hom) _
  lift u B := (represents_frame e u B).mp

variable (h : Presents i q A) {r : Z ⟶ X} {B : Matrix V V Γ(Z, ⊤)}

include h in
private theorem inverse (f : Y ⟶ Z) (g : Z ⟶ Y) (hf : (f ≫ r) = q) (hg : (g ≫ q) = r)
    (fa : B.map f.appTop.hom = A) (gb : A.map g.appTop.hom = B) : (f ≫ g) = 𝟙 Y := by
  apply (h.lift q A h.valid).unique
  · refine ⟨by rw [Category.assoc,hg,hf],?_⟩
    rw [Scheme.Hom.comp_appTop]
    exact (congrArg (fun m : Matrix V V Γ(Z, ⊤) => m.map f.appTop.hom) gb).trans fa
  · exact ⟨Category.id_comp _,by rw [Scheme.Hom.id_appTop]; rfl⟩

include h in
theorem iso (e : Splitting i p) :
    ∃ a : Y ≅ 𝔸(Coord; X), (a.hom ≫ 𝔸(Coord; X) ↘ X) = q ∧
      (universalForm e).map a.hom.appTop.hom = A := by
  have other := affine e
  obtain ⟨f,⟨hf,fa⟩,_⟩ := other.lift q A h.valid
  obtain ⟨g,⟨hg,gb⟩,_⟩ := h.lift _ _ other.valid
  exact ⟨⟨f,g,inverse h f g hf hg fa gb,inverse other g f hg hf gb fa⟩,hf,fa⟩

end Presents

/-- 各体値点での普遍完全列と入射条件。全体での自明化は要求しない。 -/
def IncidenceFibers (q : Y ⟶ X) : Prop :=
  ∀ (k : Type) [Field k] (a : Spec (.of k) ⟶ X),
    ∃ (i : Matrix V U Γ(Spec (.of k), ⊤)) (p : Matrix W V Γ(Spec (.of k), ⊤))
      (A : Matrix V V Γ(pullback a q, ⊤)),
    Function.Injective i.mulVec ∧ (∀ y, p *ᵥ y = 0 ↔ y ∈ Set.range i.mulVec) ∧
    Function.Surjective p.mulVec ∧ Presents i (pullback.fst a q) A

theorem IncidenceFibers.rank (h : IncidenceFibers q) : Rank q 99 := by
  intro k _ a
  obtain ⟨i,p,A,hi,hex,hp,univ⟩ := h k a
  obtain ⟨e⟩ := Splitting.exists_of_exact hi hex hp
  obtain ⟨iso,_,_⟩ := univ.iso e
  let r := MvPolynomial.renameEquiv k (Fintype.equivFinOfCardEq coord_card)
  exact ⟨iso ≪≫ AffineSpace.SpecIso Coord (.of k) ≪≫
    (Scheme.Spec.mapIso r.toRingEquiv.toCommRingCatIso.op).symm⟩

#print axioms Presents.iso
#print axioms IncidenceFibers.rank
end H4.Generic.IncidenceChart
end
