import H4D5Direction

/-! # 商直線の普遍性と基底変換
体拡大と開埋め込みに共通の座標で、射影化の比較射が引き戻しを与えることを示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Hironaka
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000

variable {K L : Type} [Field K] [Field L] {X Y P Q T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of K)} {q : Y ⟶ Spec (.of L)} {d : Y ⟶ X}
    {s : P ⟶ Spec (.of K)} {t : Q ⟶ Spec (.of L)} {i : P ⟶ X} {e : Q ⟶ Y}
    {φ : K →+* L} {j : Q ⟶ P}

structure Comparison (A : Projectivization p s i) (B : Projectivization q t e)
    (d : Y ⟶ X) (j : Q ⟶ P) where
  comm : e ≫ₘ d = j ≫ₘ i
  cover : MatchedCover p q d
  r : B.space.Y ⟶ A.space.Y
  proj_eq : r ≫ₘ A.space.f = B.space.f ≫ₘ j
  scale : ∀ z : B.space.Y, (LocalRing z)ˣ
  coord : ∀ {m} (F : Matched p q d m) (z : B.space.Y)
    (_ : e (B.space.f z) ∈ F.G.V) (a : Fin (m+1)),
      F.G.entries B.quotient a z =
        (scale z).val * Homogeneous.read r (F.F.entries A.quotient) a z

theorem compare_models (A : Projectivization p s i) (B : Projectivization q t e)
    (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (w : e ≫ₘ d = j ≫ₘ i) (cov : MatchedCover p q d) : Nonempty (Comparison A B d j) := by
  have h : (B.space.f ≫ₘ e) ≫ₘ d = (B.space.f ≫ₘ j) ≫ₘ i := by
    rw [Category.assoc,w,Category.assoc]
  obtain ⟨a,sc,ev⟩ := restrict_direction base B.quotient cov h
  obtain ⟨r,⟨hr,eq⟩,_⟩ := A.universal _ (B.space.f ≫ₘ j) _ a
  choose c hc he using eq
  refine ⟨⟨w,cov,r,hr,c,?_⟩⟩
  intro m F z hz u
  have hx : ((B.space.f ≫ₘ j) ≫ₘ i) z ∈ F.F.V := by rw [← h]; exact F.sub hz
  have hy : (A.space.f ≫ₘ i) (r z) ∈ F.F.V := by
    change ((r ≫ₘ A.space.f) ≫ₘ i) z ∈ F.F.V
    rw [hr]
    exact hx
  cases u using Fin.cases with
  | zero => exact (congrFun sc.symm z).trans (hc z)
  | succ u =>
    rw [F.G.entry B.quotient u z hz,Homogeneous.read,F.F.entry A.quotient u (r z) hy,
      ← ev F z hz hx u]
    exact he z _ _ hx hy

namespace Comparison
variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Comparison A B d j)
include C

theorem mem (F : Matched p q d n) (u : T ⟶ A.space.Y) (w : T ⟶ Q)
    (h : u ≫ₘ A.space.f = w ≫ₘ j) (x : T) (hx : e (w x) ∈ F.G.V) :
    (A.space.f ≫ₘ i) (u x) ∈ F.F.V := by
  change ((u ≫ₘ A.space.f) ≫ₘ i) x ∈ F.F.V
  rw [h,Category.assoc,← C.comm]
  exact F.sub hx

theorem lift_in_chart (F : Matched p q d n) (u : T ⟶ A.space.Y) (w : T ⟶ Q)
    (h : u ≫ₘ A.space.f = w ≫ₘ j) (hw : ∀ x, e (w x) ∈ F.G.V) :
    ∃! z : T ⟶ B.space.Y, z ≫ₘ C.r = u ∧ z ≫ₘ B.space.f = w := by
  have hu := fun x => C.mem F u w h x (hw x)
  have hv (x : T) : i ((w ≫ₘ j) x) ∈ F.F.V := by
    rw [← h]
    exact hu x
  have sec := F.F.read_regular A.quotient u hu
  have gen := F.F.read_spans A.quotient u hu
  have eq (z : T ⟶ B.space.Y) (hz : z ≫ₘ B.space.f = w) :
      Same (Homogeneous.read z (F.G.entries B.quotient))
        (Homogeneous.read (z ≫ₘ C.r) (F.F.entries A.quotient)) := by
    rw [read_comp]
    intro x
    have hx : e (B.space.f (z x)) ∈ F.G.V := by
      change e ((z ≫ₘ B.space.f) x) ∈ F.G.V
      rw [hz]
      exact hw x
    refine ⟨Units.map (z.stalkMap x).hom.toMonoidHom (C.scale (z x)),fun a => ?_⟩
    rw [Homogeneous.read,C.coord F (z x) hx,map_mul]
    rfl
  obtain ⟨z,⟨hz,hc⟩,uniq⟩ := F.G.universal B w hw sec gen
  refine ⟨z,⟨?_,hz⟩,?_⟩
  · apply (F.F.universal A (w ≫ₘ j) hv sec gen).unique
    · exact ⟨by rw [Category.assoc,C.proj_eq,← Category.assoc,hz],hc.trans (eq z hz)⟩
    · exact ⟨h,Same.refl _⟩
  · rintro a ⟨ha,hb⟩
    have h' := eq a hb
    rw [ha] at h'
    exact uniq a ⟨hb,h'.symm⟩

theorem lift (u : T ⟶ A.space.Y) (w : T ⟶ Q) (h : u ≫ₘ A.space.f = w ≫ₘ j) :
    ∃! z : T ⟶ B.space.Y, z ≫ₘ C.r = u ∧ z ≫ₘ B.space.f = w := by
  choose m F hm using fun x : T => C.cover (e (w x))
  let U := fun x : T => (w ≫ₘ e) ⁻¹ᵁ (F x).G.V
  let 𝒰 := T.openCoverOfIsOpenCover U (by
    apply top_unique
    exact fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hm x⟩)
  have loc (x : T) := C.lift_in_chart (F x) ((U x).ι ≫ₘ u) ((U x).ι ≫ₘ w)
    (by rw [Category.assoc,h,Category.assoc]) (fun y => y.property)
  let z := fun x => (loc x).choose
  have hu (x : T) : z x ≫ₘ C.r = (U x).ι ≫ₘ u := (loc x).choose_spec.1.1
  have hw (x : T) : z x ≫ₘ B.space.f = (U x).ι ≫ₘ w := (loc x).choose_spec.1.2
  have agree (x y : T) :
      pullback.fst ((U x).ι) ((U y).ι) ≫ₘ z x =
      pullback.snd ((U x).ι) ((U y).ι) ≫ₘ z y := by
    let a := pullback.fst (U x).ι (U y).ι
    apply (C.lift_in_chart (F x) (a ≫ₘ (U x).ι ≫ₘ u) (a ≫ₘ (U x).ι ≫ₘ w)
      (by simp only [Category.assoc,h]) (fun v => (a v).property)).unique
    · exact ⟨by rw [Category.assoc,hu],by rw [Category.assoc,hw]⟩
    · dsimp only [a]
      exact ⟨by rw [Category.assoc,hu,pullback.condition_assoc],
        by rw [Category.assoc,hw,pullback.condition_assoc]⟩
  let b := 𝒰.glueMorphisms z agree
  have hb (x : T) : (U x).ι ≫ₘ b = z x := 𝒰.ι_glueMorphisms _ _ x
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · apply 𝒰.hom_ext
    intro x
    change (U x).ι ≫ₘ b ≫ₘ C.r = (U x).ι ≫ₘ u
    rw [← Category.assoc,hb,hu]
  · apply 𝒰.hom_ext
    intro x
    change (U x).ι ≫ₘ b ≫ₘ B.space.f = (U x).ι ≫ₘ w
    rw [← Category.assoc,hb,hw]
  · rintro v ⟨hv,he⟩
    apply 𝒰.hom_ext
    intro x
    change (U x).ι ≫ₘ v = (U x).ι ≫ₘ b
    rw [hb]
    exact (loc x).choose_spec.2 _ ⟨by rw [Category.assoc,hv],by rw [Category.assoc,he]⟩

theorem square : IsPullback C.r B.space.f A.space.f j := by
  have l (a : PullbackCone A.space.f j) := C.lift a.fst a.snd a.condition
  refine ⟨⟨C.proj_eq⟩,⟨PullbackCone.IsLimit.mk _ (fun a => (l a).choose)
    (fun a => (l a).choose_spec.1.1) (fun a => (l a).choose_spec.1.2) ?_⟩⟩
  exact fun a z h₁ h₂ => (l a).choose_spec.2 z ⟨h₁,h₂⟩

#print axioms compare_models
#print axioms square
end Comparison

end H4.Stacks433.Cotangent
end
