import H4EulerEnvelopePacket

/-! # 座標の復元式は無限遠でも成立する -/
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
namespace Packet
attribute [local instance] Packet.noeth Packet.reduced MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] (z : Packet K n)
variable {u : S ⟶ z.Y} (c : z.Chart r u)

theorem vector_fixed (b : T ⟶ S) (x : T ⟶ z.X) (e : x ≫ₘ z.π = b ≫ₘ u) :
    (c.A.map b.appTop.hom) *ᵥ ((c.L.map b.appTop.hom) *ᵥ (x.appTop.hom ∘ z.v)) =
      x.appTop.hom ∘ z.v := by
  obtain ⟨w,hw⟩ := c.coords b x e
  rw [← hw,Matrix.mulVec_mulVec w,
    ← Matrix.map_mul, c.left, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem read_vector (A : Matrix (Fin n) (Fin r) Γ(S,⊤)) (b : T ⟶ S)
    (a : D ⟶ T) (v : Fin r → Γ(T,⊤)) :
    a.appTop.hom ∘ ((A.map b.appTop.hom) *ᵥ v) =
      (A.map (a ≫ₘ b).appTop.hom) *ᵥ (a.appTop.hom ∘ v) := by
  funext j
  rw [Function.comp_apply,RingHom.map_mulVec,Matrix.map_map,Scheme.Hom.comp_appTop]
  rfl

theorem chart_vector {j : Fin (n+1)} (p : T ⟶ closure z) [IsOpenImmersion p]
    (v : T ⟶ Spec (.of (Segre.RingAt (m:=n) K j)))
    (e : v ≫ₘ incl K j = p ≫ₘ homogeneous z)
    (h : T ⟶ S) (hbase : p ≫ₘ projective z = h ≫ₘ u) :
    (c.A.map h.appTop.hom) *ᵥ ((c.L.map h.appTop.hom) *ᵥ
      (fun i : Fin n => here (j:=j) v i.succ)) = (fun i : Fin n => here (j:=j) v i.succ) := by
  have := image_dense (embed z)
  let a := pullback.fst p (affine z)
  let b := pullback.snd p (affine z)
  have ab : a ≫ₘ p = b ≫ₘ affine z := pullback.condition
  have ad : IsSchemeTheoreticallyDominant a :=
    IsSchemeTheoreticallyDominant.of_isPullback (IsPullback.of_hasPullback p (affine z)).flip
  have hv : (a ≫ₘ v) ≫ₘ incl K j = (b ≫ₘ pointAt z) ≫ₘ incl (n:=n) K 0 := by
    rw [Category.assoc,e,← Category.assoc,ab,Category.assoc,affine_right,Category.assoc b (pointAt z)]
  have eq : a.appTop.hom ∘ (fun i : Fin n => here (j:=j) v i.succ) =
      here (j:=j) (a ≫ₘ v) 0 • (b.appTop.hom ∘ z.v) := by
    funext i
    change a.appTop (here v i.succ) = here (j:=j) (a ≫ₘ v) 0 * b.appTop.hom (z.v i)
    rw [here,← Segre.coord_comp,← point_read]
    exact Segre.transition (m:=n) (k:=K) (i:=j) (j:=0) _ _ hv i.succ
  have ee : b ≫ₘ z.π = (a ≫ₘ h) ≫ₘ u := by
    rw [Category.assoc,← hbase,← Category.assoc,ab,Category.assoc,affine_base]
  apply Function.Injective.comp_left (a.app_injective ⊤)
  change a.appTop.hom ∘ _ = a.appTop.hom ∘ _
  rw [read_vector,read_vector,eq,Matrix.mulVec_smul,Matrix.mulVec_smul,vector_fixed z c _ _ ee]

#print axioms chart_vector


theorem recover (p : T ⟶ closure z) [IsOpenImmersion p]
    (x : T ⟶ S) (base : p ≫ₘ projective z = x ≫ₘ u) :
    Same (mix c.A x (mix c.L x (std (p ≫ₘ homogeneous z)))) (std (p ≫ₘ homogeneous z)) := by
  let f := p ≫ₘ homogeneous z
  let W (j : Fin (n+1)) := patch f j
  let 𝒰 := T.openCoverOfIsOpenCover W (by
    apply top_unique
    exact fun t _ => TopologicalSpace.Opens.mem_iSup.mpr (exists_chart f t))
  apply Same.localize 𝒰
  intro j
  let b := (W j).ι
  let v := H4.Work.T04.Hyperplane.lift f (show W j ≤ patch f j from le_rfl)
  have hv : v ≫ₘ incl K j = b ≫ₘ f := lift_chart ..
  have he : v ≫ₘ incl K j = (b ≫ₘ p) ≫ₘ homogeneous z := by rw [hv,Category.assoc]
  have fix := chart_vector z c (b ≫ₘ p) v he (b ≫ₘ x) (by rw [Category.assoc,base,Category.assoc])
  change Same (Homogeneous.read b (mix c.A x (mix c.L x (std f)))) (Homogeneous.read b (std f))
  rw [mix_read,mix_read,std_read,← hv]
  have a := chart_row (k:=K) (n:=n) (j:=j) v
  have w := mix_same c.A (b ≫ₘ x) (mix_same c.L (b ≫ₘ x) a)
  have row_eq : mix c.A (b ≫ₘ x) (mix c.L (b ≫ₘ x) (row (here (j:=j) v))) =
      row (here (j:=j) v) := by
    rw [mix_row,mix_row]
    simp only [Fin.cons_succ,Fin.cons_zero,fix]
    apply congrArg row
    funext i
    cases i using Fin.cases <;> simp
  rw [row_eq] at w
  exact w.trans a.symm

#print axioms recover

end Packet

end H4.Stacks433.EulerGeometry.Envelope
end
