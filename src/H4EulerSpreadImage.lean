import H4EulerSpreadPull
import H4A5Immersion

/-!
# 接方向を全体の空間へ送る射

既存の閉埋め込みの構成を、平坦な前埋め込みによる体の取り替えへ拡張する。
二つの射影化の底には任意の試験スキームを許す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka H4.Stacks433.Cotangent H4.Stacks433.Cotangent.ClosedLift
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    {d : Y ⟶ X} [IsPreimmersion d] [Flat d]
    {s : P ⟶ Spec (.of k)} {t : V ⟶ Spec (.of K)} {i : P ⟶ X} {e : V ⟶ Y} {j : V ⟶ P}

section
variable {Z : Scheme.{0}} {g : Z ⟶ Y} {H : Line Z} (b : Direction q g H)

theorem match_test (d : Y ⟶ X) [IsPreimmersion d] [Flat d] (y : Y) (i : Test Y) :
    ∃ j : Test X, ∀ z : Z, g z = y →
      (Raw.ofDirection b).value (liftTest d j) z = (Raw.ofDirection b).value i z := by
  classical
  rcases i with _|⟨O,v⟩
  · exact ⟨none,fun _ _ => rfl⟩
  by_cases hy : y ∈ O
  · obtain ⟨U,f,W,hw,_,l,hh⟩ := extend_germ d O v y hy
    have h : d y ∈ U := l hw
    have hf : Y.presheaf.germ (d ⁻¹ᵁ U) y h (d.app U f) = Y.presheaf.germ O y hy v := by
      rw [← d.germ_stalkMap_apply U y h f,← hh y hw,map_back]
    refine ⟨some ⟨U,f⟩,fun z hz => ?_⟩
    subst y
    rw [liftTest,Raw.eval (Raw.ofDirection b) (d.app U f) z h,Raw.eval _ v z hy]
    unfold evaluate
    rw [hf]
  · refine ⟨some ⟨⊥,0⟩,fun z hz => ?_⟩
    subst y
    have hh : g z ∉ d ⁻¹ᵁ (⊥ : X.Opens) := fun e => e
    simp only [liftTest,Raw.value,dif_neg hh,dif_neg hy]

variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
include base in
theorem total_values {u : Z ⟶ X} (w : g ≫ₘ d = u) :
    ∃ a : Direction p u H, ∀ l : Test X,
      (Raw.ofDirection a).value l = (Raw.ofDirection b).value (liftTest d l) := by
  subst u
  obtain ⟨a,ha,h⟩ := ascend_direction d base b
  refine ⟨a,?_⟩
  rintro (_|⟨U,f⟩)
  · exact ha
  funext z
  by_cases hz : d (g z) ∈ U
  · rw [liftTest,Raw.eval (g:=g ≫ₘ d) _ f z hz,Raw.eval (Raw.ofDirection b) (d.app U f) z hz]
    exact eval_base d h U f z hz
  have h₁ : (g ≫ₘ d) z ∉ U := hz
  have h₂ : g z ∉ d ⁻¹ᵁ U := hz
  simp only [liftTest,Raw.value,dif_neg h₁,dif_neg h₂]
end

structure Image (A : Projectivization p s i) (B : Projectivization q t e)
    (d : Y ⟶ X) (j : V ⟶ P) where
  comm : e ≫ₘ d = j ≫ₘ i
  r : B.space.Y ⟶ A.space.Y
  proj : r ≫ₘ A.space.f = B.space.f ≫ₘ j
  line : Nonempty (Cycles.Frames.FrameChange (frames B.hyperplane) (frames (A.hyperplane.pull r)))
  coords : ∀ z : B.space.Y, ∃ c : (LocalRing z)ˣ, ∀ l : Test X,
    (Raw.ofDirection B.quotient).value (liftTest d l) z =
      c.val * r.stalkMap z ((Raw.ofDirection A.quotient).value l (r z))

theorem image_exists [Smooth p] [IsIntegral X]
    (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (A : Projectivization p s i) (B : Projectivization q t e) (w : e ≫ₘ d = j ≫ₘ i) :
    Nonempty (Image A B d j) := by
  obtain ⟨a,ha⟩ := total_values B.quotient base
    (show (B.space.f ≫ₘ e) ≫ₘ d = (B.space.f ≫ₘ j) ≫ₘ i by rw [Category.assoc,w,Category.assoc])
  obtain ⟨r,⟨hr,he⟩,_⟩ := A.universal _ _ _ a
  have h : Fits a A.quotient r := he
  have eq : r ≫ₘ A.space.f ≫ₘ i = (B.space.f ≫ₘ j) ≫ₘ i := by rw [← Category.assoc,hr]
  refine ⟨⟨w,r,hr,frame_change a A.quotient r eq h,?_⟩⟩
  intro z
  obtain ⟨c,hc⟩ := Raw.from_fits eq h z
  exact ⟨c,fun l => by rw [← ha]; exact hc l⟩

#print axioms image_exists


variable {A : Projectivization p s i} {B : Projectivization q t e}
    (C : Image A B d j)
include C

theorem Image.ext {u v : T ⟶ B.space.Y} (h : u ≫ₘ B.space.f = v ≫ₘ B.space.f)
    (eq : u ≫ₘ C.r = v ≫ₘ C.r) : u = v := by
  obtain ⟨a,sc,ev⟩ := pull_direction B.quotient u (Category.assoc u B.space.f e).symm
  have same (y : T) (l : Test Y) :
      (Raw.ofDirection a).value l y =
        u.stalkMap y ((Raw.ofDirection B.quotient).value l (u y)) := by
    rcases l with _|⟨U,b⟩
    · exact sc y
    by_cases hy : (B.space.f ≫ₘ e) (u y) ∈ U
    · rw [Raw.eval _ b y hy,Raw.eval _ b (u y) hy]
      exact ev _ _ _ _ _
    have h' : ((u ≫ₘ B.space.f) ≫ₘ e) y ∉ U := hy
    simp only [Raw.value,dif_neg hy,dif_neg h',map_zero]
  apply (B.universal _ _ _ a).unique ⟨rfl,Raw.fits a fun y => ⟨1,fun l => by
    rw [Units.val_one,one_mul]; exact same y l⟩⟩
  refine ⟨h.symm,Raw.fits a fun y => ?_⟩
  obtain ⟨c,hc⟩ := C.coords (u y)
  obtain ⟨b,hb⟩ := C.coords (v y)
  let c' := Units.map (u.stalkMap y).hom.toMonoidHom c
  let b' := Units.map (v.stalkMap y).hom.toMonoidHom b
  refine ⟨c' * b'⁻¹,fun l => ?_⟩
  obtain ⟨m,hm⟩ := match_test B.quotient d ((B.space.f ≫ₘ e) (u y)) l
  have ee : (B.space.f ≫ₘ e) (v y) = (B.space.f ≫ₘ e) (u y) :=
    congrArg (fun f : T ⟶ V => e (f y)) h.symm
  rw [same,← hm _ rfl,← hm _ ee,hc,hb,map_mul,map_mul]
  let z := (Raw.ofDirection A.quotient).value m
  have w : u.stalkMap y (C.r.stalkMap (u y) (z (C.r (u y)))) =
      v.stalkMap y (C.r.stalkMap (v y) (z (C.r (v y)))) := by
    have aux := congrArg (fun f : T ⟶ A.space.Y => f.stalkMap y (z (f y))) eq
    simp only [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply] at aux
    exact aux
  rw [w]
  change c'.val * _ = (c' * b'⁻¹).val * (b'.val * _)
  rw [Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]

#print axioms Image.ext

end H4.Stacks433.EulerGeometry.Spread
end
