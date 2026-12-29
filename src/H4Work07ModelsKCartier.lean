import H4Work07ModelsKWeak
import H4LogPrime

/-!
# Cartier 中心を除外し、共通の支配モデルで比較する

必要な変形は非 Cartier 中心一回のものだけに限る。分解列が与えられた
二つの射が同じ基底上にあれば、射の向きを逆にした比較も合成できる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace H4.LM.Corrected.Pencil.Relative
open WeakFactorisation LogModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {B : Set (Decorated p)} {U V W : Source p}

theorem iso_of_cartier {X Y : Scheme.{0}} {f : Y ⟶ X} {I : X.IdealSheafData}
    (h : IsBlowup f I) (c : IsEffectiveCartier I) : IsIso f := by
  have id : IsEffectiveCartier (I.comap (𝟙 X)) := by rw [Scheme.IdealSheafData.comap_id]; exact c
  obtain ⟨g,hg,_⟩ := h.2 X (𝟙 X) id
  have e : (f ≫ g) = 𝟙 Y := (h.2 Y f h.1).unique
    (by rw [Category.assoc,hg,Category.comp_id]) (Category.id_comp f)
  exact ⟨g,e,hg⟩

theorem cartier {g : U.Y ⟶ V.Y} (hg : (g ≫ V.f) = U.f) {J : V.Y.IdealSheafData}
    (hb : IsBlowup g J) (hc : IsEffectiveCartier J) (ls : List (Line V.Y)) :
    Changes B ⟨U,ls.map (Line.pull g)⟩ ⟨V,ls⟩ := by
  have := iso_of_cartier hb hc
  refine .rel _ _ (.iso ⟨asIso g,hg,?_⟩)
  change List.Forall₂ Line.Equiv (ls.map (Line.pull g)) (ls.map (Line.pull g))
  induction ls with
  | nil => exact .nil
  | cons l _ ih => exact .cons (Line.Equiv.refl _) ih

/-- 分解列に残る一回の変形。二つのファイバーは同型を介して指定する。 -/
def Deform (B : Set (Decorated p)) : Prop :=
  ∀ {U V : Source p} (g : U.Y ⟶ V.Y), (g ≫ V.f) = U.f →
    ∀ (D : Closeds V.Y) (J : V.Y.IdealSheafData),
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal D) →
    IsBlowup g J → IsSNCCentre (Scheme.IdealSheafData.vanishingIdeal D) J →
    ¬ IsEffectiveCartier J → ∀ ls : List (Line V.Y),
    ∃ (M : Source p) (a b e : Prime M) (t : List (Line M.Y)),
      Same p ⟨V,ls⟩ ⟨a.c.D,t.map (Line.pull a.c.i)⟩ ∧
      Same p ⟨U,ls.map (Line.pull g)⟩ ⟨b.c.D,t.map (Line.pull b.c.i)⟩ ∧
      Same p ⟨M,a.line :: t⟩ ⟨M,Line.tensor b.line e.line :: t⟩ ∧
      (⟨e.c.D,t.map (Line.pull e.c.i)⟩ : Decorated p) ∈ B

theorem Deform.one (h : Deform B) : OneBlowup B := by
  intro U V g hg D O snc hb ls
  obtain ⟨J,hJ,good,_⟩ := hb
  by_cases c : IsEffectiveCartier J
  · exact cartier (U:=U) (V:=V) hg hJ c ls
  obtain ⟨M,a,b,e,t,l,r,eq,exc⟩ := h (U:=U) (V:=V) g hg D J snc hJ good c ls
  exact .trans _ _ _ (.rel _ _ (.iso r))
    (.symm _ _ (.trans _ _ _ (.rel _ _ (.iso l)) (.rel _ _ (.fibers a b e t eq exc))))

theorem off_center {g : U.Y ⟶ V.Y} {I : V.Y.IdealSheafData} (bl : IsBlowup g I) :
    ∃ x : V.Y, x ∉ ((⊥ : Closeds V.Y) : Set V.Y) ∪ (I.support : Set V.Y) := by
  by_contra! h
  apply Hironaka.effectiveCartierNoComponent _ _ bl.1 Set.univ
    (by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
  intro y _
  rw [Scheme.IdealSheafData.support_comap]
  exact (h (g y)).resolve_left (by simp)

variable [PerfectField k]

/-- 射影的双有理射が一つのブローアップで、境界なしの弱分解列を持つ場合。 -/
def Factors (U V : Source p) : Prop :=
  ∃ (g : U.Y ⟶ V.Y) (I : V.Y.IdealSheafData), (g ≫ V.f) = U.f ∧
    IsBlowup g I ∧ IsWeakFactorisation g I ⊥

theorem Factors.compare (h : Factors U V) (defm : Deform B) :
    Changes B ⟨U,[]⟩ ⟨V,[]⟩ := by
  obtain ⟨g,I,hg,b,w⟩ := h
  exact changes defm.one g hg (off_center (U:=U) (V:=V) b) w []

theorem common (defm : Deform B) (left : Factors W U) (right : Factors W V) :
    Changes B ⟨U,[]⟩ ⟨V,[]⟩ :=
  .trans _ _ _ (.symm _ _ (left.compare defm)) (right.compare defm)

/-- 共通モデルによる比較を原始元または中間射影束の表示の両端に適用する。 -/
theorem transfer {U' V' L R : Source p} {n : ℕ} (defm : Deform B)
    (l : Factors L U) (l' : Factors L U') (r : Factors R V) (r' : Factors R V')
    (h : Presentation B U' V' n) : Presentation B U V n := by
  obtain ⟨M,a,b,ha,hl,hr⟩ := h
  exact ⟨M,a,b,ha,.trans _ _ _ (chain_of_changes (common defm l l')) hl,
    .trans _ _ _ hr (chain_of_changes (common defm r' r))⟩

#print axioms cartier
#print axioms common
#print axioms transfer
end H4.LM.Corrected.Pencil.Relative
end
