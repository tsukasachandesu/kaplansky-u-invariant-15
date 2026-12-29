import H4A4Piece
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! # 射影化の座標変換と相対貼り合わせ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

namespace Piece
variable {q : U ⟶ Spec (.of k)} {r : V ⟶ Spec (.of k)} {s : W ⟶ Spec (.of k)}
    {i : U ⟶ X} {j : V ⟶ X} {l : W ⟶ X}
    (A : Piece p q i n) (B : Piece p r j n) (D : Piece p s l n)
    {f : U ⟶ V} (e : f ≫ₘ j = i)

def change : A.space ⟶ B.space :=
  (B.universal A.d (A.π ≫ₘ f) (by rw [Category.assoc,e])).choose

theorem change_π : A.change B e ≫ₘ B.π = A.π ≫ₘ f :=
  (B.universal A.d (A.π ≫ₘ f) (by rw [Category.assoc,e])).choose_spec.1.1

theorem change_rows {m : ℕ} (F : Frame p m) :
    Same (F.entries A.d) (Homogeneous.read (A.change B e) (F.entries B.d)) :=
  have_rows (A.change B e) (A.change_π B e) (B.universal A.d (A.π ≫ₘ f) (by rw [Category.assoc,e])).choose_spec.1.2
  where
    have_rows (u : A.space ⟶ B.space) (h : u ≫ₘ B.π = A.π ≫ₘ f) (hu : Fits A.d B.d u) :=
      hu.rows (by rw [← Category.assoc,h,Category.assoc,e]) F

theorem change_read {m : ℕ} (F : Frame p m) (t : T ⟶ A.space) :
    Same (Homogeneous.read t (F.entries A.d))
      (Homogeneous.read (t ≫ₘ A.change B e) (F.entries B.d)) := by
  rw [read_comp]
  exact (A.change_rows B e F).base t

theorem change_comp {g : V ⟶ W} (h : g ≫ₘ l = j) {b : U ⟶ W}
    (w : b ≫ₘ l = i) (hb : f ≫ₘ g = b) :
    A.change D w = A.change B e ≫ₘ B.change D h := by
  apply D.ext
  · rw [change_π,Category.assoc,change_π,← Category.assoc,change_π,Category.assoc,hb]
  exact (A.change_rows D w D.F).symm.trans
    ((A.change_rows B e D.F).trans (B.change_read D h D.F _))

theorem change_id {v : U ⟶ U} (w : v ≫ₘ i = i) (hv : v = 𝟙 _) :
    A.change A w = 𝟙 _ := by
  apply A.ext
  · rw [change_π,hv,Category.comp_id,Category.id_comp]
  rw [read_id]
  exact (A.change_rows A w A.F).symm

private theorem lift (t : PullbackCone B.π f) :
    ∃! u : t.pt ⟶ A.space, u ≫ₘ A.change B e = t.fst ∧ u ≫ₘ A.π = t.snd := by
  have w : t.fst ≫ₘ B.base = t.snd ≫ₘ i := by
    rw [base,← Category.assoc,t.condition,Category.assoc,e]
  obtain ⟨a,ha⟩ := B.F.pull_direction B.d t.fst w (fun x => by
    rw [← w]; exact B.mem _)
  obtain ⟨u,⟨hu,hf⟩,_⟩ := A.universal a t.snd rfl
  have rows (F : Frame p n) : Same (Homogeneous.read u (F.entries A.d))
      (Homogeneous.read t.fst (F.entries B.d)) :=
    (hf.rows (by rw [← Category.assoc,hu]) F).symm.trans (ha.rows w F)
  refine ⟨u,⟨B.ext ?_ ?_,hu⟩,?_⟩
  · rw [Category.assoc,change_π,← Category.assoc,hu,t.condition]
  · exact (A.change_read B e B.F _).symm.trans (rows B.F)
  · rintro v ⟨hv,hv'⟩
    apply A.ext (hv'.trans hu.symm)
    have h := A.change_read B e A.F v
    rw [hv] at h
    exact h.trans (rows A.F).symm

theorem square : IsPullback (A.change B e) A.π B.π f := by
  refine ⟨⟨A.change_π B e⟩,⟨PullbackCone.IsLimit.mk _ (fun t => (A.lift B e t).choose)
    (fun t => (A.lift B e t).choose_spec.1.1) (fun t => (A.lift B e t).choose_spec.1.2) ?_⟩⟩
  exact fun t u h₁ h₂ => (A.lift B e t).choose_spec.2 u ⟨h₁,h₂⟩

end Piece

variable {q : P ⟶ Spec (.of k)} {i : P ⟶ X} {𝒰 : P.OpenCover.{0}}

/-- 各開集合に一つの微分基底を選ぶだけでよい。 -/
structure Atlas (p : X ⟶ Spec (.of k)) (q : P ⟶ Spec (.of k)) (i : P ⟶ X)
    (𝒰 : P.OpenCover.{0}) (n : ℕ) where
  piece : ∀ a : 𝒰.I₀, Piece p (𝒰.f a ≫ₘ q) (𝒰.f a ≫ₘ i) n

namespace Atlas
variable [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected] (A : Atlas p q i 𝒰 n)

theorem comm {a b : 𝒰.I₀} (v : a ⟶ b) :
    𝒰.trans v ≫ₘ 𝒰.f b ≫ₘ i = 𝒰.f a ≫ₘ i := by
  rw [← Category.assoc,𝒰.trans_map]

def diagram : 𝒰.I₀ ⥤ Scheme.{0} where
  obj a := (A.piece a).space
  map {a b} v := (A.piece a).change (A.piece b) (comm v)
  map_id a := (A.piece a).change_id _ (𝒰.trans_id a)
  map_comp {a b c} v w :=
    (A.piece a).change_comp (A.piece b) (A.piece c) (comm v) (comm w) _ (𝒰.trans_comp v w).symm

def glue : Scheme.Cover.RelativeGluingData 𝒰 where
  functor := A.diagram
  natTrans := {
    app := fun a => (A.piece a).π
    naturality := fun _ _ v => Piece.change_π _ _ (comm v) }
  equifibered := fun _ _ v => Piece.square _ _ (comm v)

variable [Quiver.IsThin 𝒰.I₀]
abbrev total := A.glue.glued
abbrev π : A.total ⟶ P := A.glue.toBase
abbrev chart (a : 𝒰.I₀) : (A.piece a).space ⟶ A.total := colimit.ι A.glue.functor a

theorem locally (a : 𝒰.I₀) :
    IsPullback (A.chart a) (A.piece a).π A.π (𝒰.f a) :=
  (A.glue.isPullback_natTrans_ι_toBase a).flip

theorem along {a b : 𝒰.I₀} (v : a ⟶ b) :
    (A.piece a).change (A.piece b) (comm v) ≫ₘ A.chart b = A.chart a :=
  colimit.w A.glue.functor v

theorem chart_property (R : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget R]
    (h : ∀ a, R (A.piece a).π) : R A.π := by
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro a
  change R (pullback.snd A.π (𝒰.f a))
  have b := A.locally a
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=R) b.isoPullback.hom,
    b.isoPullback_hom_snd]
  exact h a

instance proper : IsProper A.π :=
  A.chart_property _ fun a => inferInstanceAs (IsProper (pullback.snd (projectiveMap k n) (𝒰.f a ≫ₘ q)))

end Atlas
#print axioms Piece.square
#print axioms Atlas.locally

end H4.Stacks433.Cotangent
end
