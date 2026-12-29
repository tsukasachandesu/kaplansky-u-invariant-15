import H4GenericResolution
import H4SeedRegularIAS
import ResolutionCharZero.Coordinates.SmoothRegular

/-!
# 切断を動かすパラメータの一般点での交叉
OpenAI の BSD/Common/Sch/GenericSmooth.lean と BSD/Plate/Cut/Intersections.lean
の入射の方法を Scheme で使う。一般点だけなら茎の同型で十分。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic
namespace H4.Work.Moving
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

variable {k : Type} [Field k] [CharZero k] {S B Z Y : Scheme.{0}} [IsIntegral S]

/-- 閉じた悪い集合が一つのファイバーを外せば、一般ファイバーも外す。
B は全パラメータにわたる射影空間の積。 -/
theorem avoids (p : B ⟶ S) [IsProper p] (D : Set B) (hd : IsClosed D)
    (s₀ : S) (h : ∀ b, p b = s₀ → b ∉ D) (x : ↥(pullback p (eta S))) :
    pullback.fst p (eta S) x ∉ D := by
  have hs : s₀ ∈ (p '' D)ᶜ := by
    rintro ⟨b,hb,e⟩
    exact h b e hb
  have hg := (genericPoint_specializes s₀).mem_open (p.isClosedMap D hd).isOpen_compl hs
  intro hx
  apply hg
  refine ⟨_, hx, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have e : pullback.snd p (eta S) x = IsLocalRing.closedPoint S.functionField :=
    Subsingleton.elim (α := PrimeSpectrum S.functionField) _ _
  rw [e]
  exact Scheme.fromSpecStalk_closedPoint

/-- パラメータからの評価写像は、一般点に制限しても平坦。 -/
theorem flat_eval (p : B ⟶ S) (e : B ⟶ Z) [Smooth e] :
    Flat (pullback.fst p (eta S) ≫ e) := by
  have : Flat (eta S) := flatStalk S (genericPoint S)
  infer_instance

/-- 全空間が体上滑らかなら、標数零では一般ファイバーの全点が滑らか。 -/
theorem generic_smooth (s : S ⟶ Spec (.of k)) (p : B ⟶ S)
    [LocallyOfFiniteType p] [Smooth (p ≫ s)] :
    Smooth (pullback.snd p (eta S)) := by
  let g : Spec (.of S.functionField) ⟶ Spec (.of k) := eta S ≫ s
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero S.functionField :=
    charZero_of_injective_algebraMap (algebraMap k S.functionField).injective
  have : Flat (eta S) := flatStalk S (genericPoint S)
  apply RegularIAS.smooth_of_regular_stalks
  intro x
  let j := pullback.fst p (eta S)
  have : IsIso (j.stalkMap x) := stalkIso j x
  have := Hironaka.isRegularLocalRing_stalk_of_smooth (p ≫ s) (j x)
  exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv

/-- B は動かす切断の族、Z は標的、f は滑らかな源からの固有射。
f 自身の滑らかさも、像と切断の横断性も仮定しない。 -/
theorem intersection (s : S ⟶ Spec (.of k)) (z : Z ⟶ Spec (.of k))
    (p : B ⟶ S) [IsProper p] (e : B ⟶ Z) [Smooth e] (w : p ≫ s = e ≫ z)
    (f : Y ⟶ Z) [IsProper f] [Smooth (f ≫ z)] :
    let r := pullback.fst e f ≫ p
    Smooth (pullback.snd r (eta S)) ∧ IsProper (pullback.snd r (eta S)) := by
  let r := pullback.fst e f ≫ p
  have : IsProper r := by unfold r; infer_instance
  have : Smooth (r ≫ s) := by
    unfold r
    rw [Category.assoc,w,pullback.condition_assoc]
    infer_instance
  exact ⟨generic_smooth s r, by infer_instance⟩

#print axioms avoids
#print axioms flat_eval
#print axioms intersection
end H4.Work.Moving
end
