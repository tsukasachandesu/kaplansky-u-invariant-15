import H4EulerEnvelopeMatrix

/-!
# 局所的に左逆を持つベクトル束を共通の射影空間で閉じる

底の開被覆上の行列 A と L と、線形写像の像を表現する普遍性だけを使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
variable {k : Type} [Field k] {m n r : ℕ} {X Y S T Z D : Scheme.{0}}
open H4.Work.T05.OnFiber.Compactification

structure Packet (K : Type) [Field K] (n : ℕ) where
  X : Scheme.{0}
  Y : Scheme.{0}
  field : Y ⟶ Spec (.of K)
  π : X ⟶ Y
  v : Fin n → Γ(X,⊤)
  noeth : AlgebraicGeometry.IsNoetherian X
  reduced : AlgebraicGeometry.IsReduced X

namespace Packet
attribute [local instance] Packet.noeth Packet.reduced MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] (z : Packet K n)

structure Chart (r : ℕ) (u : S ⟶ z.Y) where
  A : Matrix (Fin n) (Fin r) Γ(S,⊤)
  L : Matrix (Fin r) (Fin n) Γ(S,⊤)
  left : L * A = 1
  coords : ∀ {T : Scheme.{0}} (b : T ⟶ S) (x : T ⟶ z.X), x ≫ₘ z.π = b ≫ₘ u →
    ∃ w, (A.map b.appTop.hom) *ᵥ w = x.appTop.hom ∘ z.v
  realizes : ∀ {T : Scheme.{0}} (b : T ⟶ S) (w : Fin r → Γ(T,⊤)),
    ∃! x : T ⟶ z.X, x ≫ₘ z.π = b ≫ₘ u ∧ x.appTop.hom ∘ z.v = (A.map b.appTop.hom) *ᵥ w

abbrev incl (K : Type) [Field K] (j : Fin (n+1)) := Segre.chart (m:=n) K j
abbrev here {j : Fin (n+1)} (u : T ⟶ Spec (.of (Segre.RingAt (m:=n) K j))) :=
  Segre.coord (m:=n) (k:=K) (i:=j) u
abbrev pointAt := Segre.make (m:=n) (i:=0) (z.π ≫ₘ z.field) (Fin.cons 1 z.v) rfl
abbrev ambient := pullback.fst z.field (projectiveMap K n)
abbrev second := pullback.snd z.field (projectiveMap K n)
abbrev embed := pullback.lift z.π (pointAt z ≫ₘ incl (n:=n) K 0) (by
  rw [Category.assoc]; exact (Segre.make_base (m:=n) (i:=0) _ (Fin.cons 1 z.v) rfl).symm)
abbrev closure := (embed z).image
abbrev affine := (embed z).toImage
abbrev projective := (embed z).imageι ≫ₘ ambient z
abbrev homogeneous := (embed z).imageι ≫ₘ second z
abbrev O1 := H4.Work.T04.Hyperplane.bundle (homogeneous z)

theorem embed_fst : (embed z ≫ₘ ambient z) = z.π := pullback.lift_fst ..
theorem embed_snd : (embed z ≫ₘ second z) = pointAt z ≫ₘ incl (n:=n) K 0 := pullback.lift_snd ..
theorem point_read (u : T ⟶ z.X) (j : Fin n) :
    here (n:=n) (j:=0) (u ≫ₘ pointAt z) j.succ = u.appTop.hom (z.v j) := by
  rw [here,Segre.coord_comp,pointAt,Segre.coord_make,Fin.cons_succ]


theorem affine_base : affine z ≫ₘ projective z = z.π := by
  rw [affine,projective,← Category.assoc,Scheme.Hom.toImage_imageι,embed_fst]
theorem affine_right : affine z ≫ₘ homogeneous z = pointAt z ≫ₘ incl (n:=n) K 0 := by
  rw [affine,homogeneous,← Category.assoc,Scheme.Hom.toImage_imageι,embed_snd]

theorem proj_ext {u v : T ⟶ closure z} (h : u ≫ₘ projective z = v ≫ₘ projective z)
    (e : u ≫ₘ homogeneous z = v ≫ₘ homogeneous z) : u = v := by
  apply (cancel_mono (embed z).imageι).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]; exact h
  · rw [Category.assoc,Category.assoc]; exact e

theorem proj_base : homogeneous z ≫ₘ projectiveMap K n = projective z ≫ₘ z.field := by
  rw [homogeneous,projective,Category.assoc,Category.assoc,second,pullback.condition]
theorem dense_lift (f : T ⟶ z.Y) (g : T ⟶ projectiveSpace K n)
    (hg : g ≫ₘ projectiveMap K n = f ≫ₘ z.field)
    (j : S ⟶ T) [IsSchemeTheoreticallyDominant j] (v : S ⟶ z.X)
    (hv : v ≫ₘ z.π = j ≫ₘ f)
    (h : v ≫ₘ pointAt z ≫ₘ incl (n:=n) K 0 = j ≫ₘ g) :
    ∃ t : T ⟶ closure z, t ≫ₘ projective z = f ∧ t ≫ₘ homogeneous z = g := by
  let m := pullback.lift f g hg.symm
  have em : j ≫ₘ m = v ≫ₘ embed z := by
    apply pullback.hom_ext
    · change (j ≫ₘ m) ≫ₘ ambient z = (v ≫ₘ embed z) ≫ₘ ambient z
      rw [Category.assoc,Category.assoc v,embed_fst,hv]
      exact congrArg (j ≫ₘ ·) (pullback.lift_fst ..)
    · change (j ≫ₘ m) ≫ₘ second z = (v ≫ₘ embed z) ≫ₘ second z
      rw [Category.assoc,Category.assoc v,embed_snd,h]
      exact congrArg (j ≫ₘ ·) (pullback.lift_snd ..)
  have le : (embed z).imageι.ker ≤ m.ker := by
    have eq : (j ≫ₘ m).ker = m.ker := by
      rw [Scheme.Hom.ker_comp,j.ker_eq_bot,Scheme.IdealSheafData.map_bot]
    rw [← eq,em,show (embed z).imageι.ker = (embed z).ker from Scheme.IdealSheafData.ker_subschemeι _]
    exact Scheme.Hom.le_ker_comp _ _
  let t := IsClosedImmersion.lift (embed z).imageι m le
  have et : t ≫ₘ (embed z).imageι = m := IsClosedImmersion.lift_fac ..
  exact ⟨t,by rw [projective,← Category.assoc,et]; exact pullback.lift_fst ..,
    by rw [homogeneous,← Category.assoc,et]; exact pullback.lift_snd ..⟩
#print axioms dense_lift
end Packet

end H4.Stacks433.EulerGeometry.Envelope
end
