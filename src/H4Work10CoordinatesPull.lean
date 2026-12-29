import H4Work17EndpointCycles

/-! # 体拡大に使う成分サイクルの合成

pullCycle は既約成分を重複度 1 で数える。ここではこの写像の合成だけを扱う。
幾何的に非被約なファイバーでの通常の平坦引き戻しとは区別する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.BaseChange
namespace H4.Work.T10
open scoped Classical
open H4.Work.T17
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X Y W S : Scheme.{0}}

/-- 同じファイバー内で、これより真に一般の点がない。 -/
def fiberGeneric (p : W ⟶ X) (t : W) : Prop :=
  ∀ w : W, w ⤳ t → p w = p t → w = t

theorem fiberGeneric_comp (p : W ⟶ Y) [Flat p] (q : Y ⟶ X) (t : W) :
    fiberGeneric (p ≫ₛ q) t ↔ fiberGeneric p t ∧ fiberGeneric q (p t) := by
  constructor
  · intro h
    refine ⟨fun w a e => h w a (congrArg q e),?_⟩
    intro y a e
    obtain ⟨w,b,rfl⟩ := Flat.generalizingMap p a
    exact congrArg p (h w b e)
  · rintro ⟨hp,hq⟩ w a e
    exact hp w a (hq _ (a.map p.continuous) e)

theorem maximal_fiber (p : W ⟶ X) [Flat p] (t : W) (x : X) :
    maximalIn (p ⁻¹' closure {x}) t ↔ fiberGeneric p t ∧ p t = x := by
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨w,b,e⟩ := Flat.generalizingMap p
      (show x ⤳ p t from specializes_iff_mem_closure.mpr ht)
    have a : w = t := h w (show p w ∈ closure {x} by rw [e]; exact subset_closure rfl) b
    exact ⟨fun u g f => h u (show p u ∈ closure {x} by rw [f]; exact ht) g,
      (congrArg p a).symm.trans e⟩
  · rintro ⟨h,rfl⟩
    exact ⟨subset_closure rfl,fun w hw a => h w a
      (Specializes.antisymm (a.map p.continuous) (specializes_iff_mem_closure.mpr hw)).eq⟩

variable [AlgebraicGeometry.IsNoetherian W]

theorem pull_value (p : W ⟶ X) [Flat p] (z : Z X) (t : W) :
    pullCycle p z t = if fiberGeneric p t then z (p t) else 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z v hz hv => rw [map_add,Finsupp.add_apply,hz,hv,Finsupp.add_apply]; split <;> simp
  | single x n =>
    rw [pull_single,Finsupp.smul_apply,components_value (isClosed_closure.preimage p.continuous),
      maximal_fiber,Finsupp.single_apply]
    by_cases ht : fiberGeneric p t <;> by_cases e : p t = x <;>
      simp [ht,e,eq_comm (a:=x)]

variable [AlgebraicGeometry.IsNoetherian Y]

theorem pull_comp (p : W ⟶ Y) [Flat p] (q : Y ⟶ X) [Flat q] (z : Z X) :
    pullCycle p (pullCycle q z) = pullCycle (p ≫ₛ q) z := by
  ext t
  rw [pull_value,pull_value,pull_value,fiberGeneric_comp,Scheme.Hom.comp_apply]
  by_cases h : fiberGeneric p t <;> simp [h]

/-- 任意の可換正方形でよい。分裂体どうしのテンソル積が体であることは使わない。 -/
theorem pull_square [AlgebraicGeometry.IsNoetherian S]
    (p : W ⟶ Y) (q : Y ⟶ X) (r : W ⟶ S) (s : S ⟶ X)
    [Flat p] [Flat q] [Flat r] [Flat s] (h : p ≫ₛ q = r ≫ₛ s) (z : Z X) :
    pullCycle p (pullCycle q z) = pullCycle r (pullCycle s z) := by
  rw [pull_comp,pull_comp,h]

#print axioms pull_value
#print axioms pull_square
end H4.Work.T10
end
