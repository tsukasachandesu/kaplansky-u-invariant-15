import WeakFactorisation.Statements
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupProper
import H4BlowupImmersion
import H4SeedRegularIAS
import H4StrictTransform

/-!
# 課題 07　Resolution の弱分解列を H4 の直線束つきの比較へ移す

WeakFactorisation.Statements の列そのものを使う。存在定理の正標数の
仮定を持ち込まない。各中間項が Source になることは列の条件から導く。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace H4.LM.Corrected.Pencil.Relative
open WeakFactorisation Desingularization.Blowup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [PerfectField k] {P : Scheme.{0}}
    {p : P ⟶ Spec (.of k)} {B : Set (Decorated p)}

/-- 分解列の各項から、整性・滑らかさ・固有性・準射影性を同時に得る。 -/
def model (Z : Source p) {V : Scheme.{0}} (v : V ⟶ Z.Y)
    {A : Set Z.Y} (small : ∃ x, x ∉ A)
    (reg : WeakFactorisation.IsRegular V)
    (bl : ∃ J : Z.Y.IdealSheafData, (J.support : Set Z.Y) ⊆ A ∧ IsBlowup v J) :
    Source p := by
  have := Hironaka.isNoetherian_of_locallyOfFiniteType (Z.f ≫ p)
  let J := bl.choose
  have hv : IsBlowupAlongIdealSheaf v J := bl.choose_spec.2
  have ne : (J.support : Set Z.Y) ≠ Set.univ := by
    obtain ⟨x,hx⟩ := small
    intro e
    exact hx (bl.choose_spec.1 (show x ∈ (J.support : Set Z.Y) by rw [e]; trivial))
  have := (isIntegral_and_exists_dense_isIso_restrict Z.Y V v J hv ne).1
  have := isProper_of_isBlowupAlongIdealSheaf hv
  have sm : Smooth (v ≫ Z.f ≫ p) :=
    H4.Generic.RegularIAS.smooth_of_regular_stalks _ reg
  exact {
    Y := V
    f := v ≫ Z.f
    smooth := by rw [Category.assoc]; exact sm
    compact := by rw [Category.assoc]; infer_instance
    qp := by rw [Category.assoc]; exact blowupPreservesQP k _ v J hv Z.qp }

omit [PerfectField k] in
private theorem line_list {Y : Scheme.{0}} (ls : List (Line Y)) :
    List.Forall₂ Line.Equiv ls ls := by
  induction ls with
  | nil => exact .nil
  | cons a _ ih => exact .cons (Line.Equiv.refl a) ih

omit [PerfectField k] in
private theorem map_lines {V W T : Scheme.{0}} (g : V ⟶ W) (a : W ⟶ T)
    (b : V ⟶ T) (e : (g ≫ a) = b) (ls : List (Line T)) :
    (ls.map (Line.pull a)).map (Line.pull g) = ls.map (Line.pull b) := by
  rw [List.map_map,← e]
  apply List.map_congr_left
  intro l _
  exact (Line.pull_comp g a l).symm

/-- 一回の正規交差中心の変形で必要な比較。中間モデルの存在は要求しない。 -/
def OneBlowup (B : Set (Decorated p)) : Prop :=
  ∀ {U V : Source p} (g : U.Y ⟶ V.Y), (g ≫ V.f) = U.f →
    ∀ (D : Closeds V.Y) (O : Set V.Y),
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal D) →
    IsSNCCentreBlowup g D O → ∀ ls : List (Line V.Y),
    Changes B ⟨U,ls.map (Line.pull g)⟩ ⟨V,ls⟩

/-- 両向きのブローアップを同一の基底上で追跡する。 -/
theorem changes (one : OneBlowup B) {Y Z : Source p} (φ : Y.Y ⟶ Z.Y)
    (overBase : (φ ≫ Z.f) = Y.f) {I : Z.Y.IdealSheafData} {D : Closeds Z.Y}
    (small : ∃ x : Z.Y, x ∉ (D : Set Z.Y) ∪ (I.support : Set Z.Y))
    (wf : IsWeakFactorisation φ I D) (ls : List (Line Z.Y)) :
    Changes B ⟨Y,ls.map (Line.pull φ)⟩ ⟨Z,ls⟩ := by
  obtain ⟨l,V,v,⟨e,he⟩,last,reg,bl,step⟩ := wf
  let W : Fin (l+1) → Source p := fun j => model Z (v j) small (reg j) (bl j)
  let w : Fin (l+1) → Decorated p := fun j => ⟨W j,ls.map (Line.pull (v j))⟩
  have start : Changes B (w 0) ⟨Y,ls.map (Line.pull φ)⟩ := by
    refine .rel _ _ (.iso ⟨e,?_,?_⟩)
    · change (e.hom ≫ Y.f) = (v 0 ≫ Z.f)
      rw [← overBase,← Category.assoc,he]
    · change List.Forall₂ Line.Equiv (ls.map (Line.pull (v 0)))
        ((ls.map (Line.pull φ)).map (Line.pull e.hom))
      rw [map_lines e.hom φ _ he]
      exact line_list _
  have finish : Changes B (w (Fin.last l)) ⟨Z,ls⟩ := by
    let j := Fin.last l
    have : IsIso (v j) := last
    exact .rel _ _ (.iso ⟨asIso (v j),rfl,line_list (ls.map (Line.pull (v j)))⟩)
  have along (j k : Fin (l+1)) (g : V j ⟶ V k) (hg : (g ≫ v k) = v j)
      (snc : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (v k) D)))
      {O : Set (V k)} (hb : IsSNCCentreBlowup g (preimageCloseds (v k) D) O) :
      Changes B (w j) (w k) := by
    have ho : (g ≫ (W k).f) = (W j).f := by
      change (g ≫ v k ≫ Z.f) = (v j ≫ Z.f)
      rw [← Category.assoc,hg]
    have h := one (U:=W j) (V:=W k) g ho _ O snc hb (ls.map (Line.pull (v k)))
    rw [map_lines g (v k) _ hg] at h
    exact h
  have chain (j : Fin (l+1)) : Changes B (w 0) (w j) := by
    induction j using Fin.induction with
    | zero => exact .refl _
    | succ j ih =>
      refine .trans _ _ _ ih ?_
      rcases step j with ⟨g,hg,hs,hb⟩ | ⟨g,hg,hs,hb⟩
      · exact .symm _ _ (along _ _ g hg hs hb)
      · exact along _ _ g hg hs hb
  exact .trans _ _ _ (.symm _ _ start) (.trans _ _ _ (chain (Fin.last l)) finish)

/-- 両端に付ける束が空なら、解消のモデル同士の比較にそのまま使える。 -/
theorem undecorated (one : OneBlowup B) {Y Z : Source p} (φ : Y.Y ⟶ Z.Y)
    (overBase : (φ ≫ Z.f) = Y.f) {I : Z.Y.IdealSheafData} {D : Closeds Z.Y}
    (small : ∃ x : Z.Y, x ∉ (D : Set Z.Y) ∪ (I.support : Set Z.Y))
    (wf : IsWeakFactorisation φ I D) : Chain B ⟨Y,[]⟩ ⟨Z,[]⟩ :=
  chain_of_changes (changes one φ overBase small wf [])

#print axioms changes
#print axioms undecorated
end H4.LM.Corrected.Pencil.Relative
end
