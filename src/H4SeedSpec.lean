import H4SeedModel
import H4ProjectiveCharts

/-!
# 適合基底を分類するスキーム

試験スキームの大域切断環で行列を評価する。基底の空間のアフィン性を
仮定せず、座標環 L をもつアフィンスキームとの同型を構成する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 H4.LM.Segre
namespace H4.Generic.Cycles.Diagonal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Y Z W : Scheme.{0}}

structure Triple (Y : Scheme.{0}) where
  x : K₀ →+* Γ(Y, ⊤)
  g : Mat Γ(Y, ⊤)
  t : Mat Γ(Y, ⊤)
  valid : Adapted x g t

def Triple.eval (a : Triple Y) (u : Z ⟶ Y) : Triple Z :=
  ⟨u.appTop.hom.comp a.x, u.appTop.hom.mapMatrix a.g, u.appTop.hom.mapMatrix a.t,
    a.valid.map u.appTop.hom⟩

theorem Triple.ext {a b : Triple Y} (hx : a.x = b.x) (hg : a.g = b.g) (ht : a.t = b.t) :
    a = b := by cases a; cases b; congr

@[simp] theorem Triple.eval_id (a : Triple Y) : a.eval (𝟙 Y) = a := by
  apply Triple.ext <;> simp [eval]

theorem Triple.eval_comp (a : Triple Y) (u : Z ⟶ Y) (v : W ⟶ Z) :
    a.eval (v ≫ u) = (a.eval u).eval v := by
  apply Triple.ext <;> simp only [eval,Scheme.Hom.comp_appTop] <;> rfl

def Universal (a : Triple Y) : Prop :=
  ∀ (Z : Scheme.{0}) (b : Triple Z), ∃! u : Z ⟶ Y, a.eval u = b

theorem spec_universal : ∃ a : Triple (Spec (.of L)), Universal a := by
  obtain ⟨x,G,T,h,r⟩ := represents
  let l := (Scheme.ΓSpecIso (.of L)).inv.hom
  let a : Triple (Spec (.of L)) :=
    ⟨l.comp x,l.mapMatrix G,l.mapMatrix T,h.map l⟩
  refine ⟨a,?_⟩
  intro Z b
  obtain ⟨f,⟨ex,eg,et⟩,uniq⟩ := r Γ(Z, ⊤) b.x b.g b.t b.valid
  have test (u : Z ⟶ Spec (.of L)) : a.eval u = b ↔
      (read u).comp x = b.x ∧ (read u).mapMatrix G = b.g ∧ (read u).mapMatrix T = b.t := by
    constructor
    · intro e
      exact ⟨congrArg Triple.x e,congrArg Triple.g e,congrArg Triple.t e⟩
    · rintro ⟨e,g,t⟩
      exact Triple.ext e g t
  refine ⟨write f,(test _).mpr ?_,fun u hu => read_mono ?_⟩
  · rw [read_write]; exact ⟨ex,eg,et⟩
  · rw [read_write]; exact uniq _ ((test u).mp hu)

theorem Universal.iso {a : Triple Y} (h : Universal a) :
    Nonempty (Y ≅ Spec (.of L)) := by
  obtain ⟨b,k⟩ := spec_universal
  obtain ⟨f,hf,-⟩ := k Y a
  obtain ⟨g,hg,-⟩ := h _ b
  refine ⟨⟨f,g,?_,?_⟩⟩
  · apply (h Y a).unique _ (a.eval_id)
    rw [Triple.eval_comp,hg,hf]
  · apply (k _ b).unique _ (b.eval_id)
    rw [Triple.eval_comp,hf,hg]

theorem Universal.acyclic {a : Triple Y} (h : Universal a) : Low.PositiveZero Y := by
  obtain ⟨e⟩ := h.iso
  exact positiveZero.restrict e.hom

#print axioms Universal.iso
#print axioms Universal.acyclic
end H4.Generic.Cycles.Diagonal
end
