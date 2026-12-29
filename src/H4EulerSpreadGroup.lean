import H4EulerSpreadCap
import H4EulerSpreadConstants
import H4BOperation

/-!
# 補正付き群を平坦な前埋め込みに沿って延長する

延長した源の強解消、余次元の保存、補正付き順像の基底変換を合わせる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open Low A3 H4.Work.T06
variable {ι : Type} [Fintype ι] {φ : k →+* K}
    (b : Parameters k φ ι) (dim : (ResidueHeight.tr (Spec.map (CommRingCat.ofHom φ))).toNat =
      Fintype.card ι) [CharZero k] [CharZero K]
    [IsIntegral P] [IsIntegral V] {s : P ⟶ Spec (.of k)} [Smooth s] {t : V ⟶ Spec (.of K)}
    [Smooth t] {j : V ⟶ P} [IsPreimmersion j] [Flat j]
    (w : j ≫ₘ s = t ≫ₘ Spec.map (CommRingCat.ofHom φ))

    [QuasiCompact s] (v : QuasiProjective s)
    (a : Spec (.of K) ⟶ X) [IsPreimmersion a] [Flat a]
    (r : X ⟶ Spec (.of k)) [Smooth r] (e : a ≫ₘ r = Spec.map (CommRingCat.ofHom φ))

include b dim w v e in
theorem group {d : ℤ} {x : Carrier V} (hx : x ∈ (corrected (B.canonical t)).M d) :
    ∃ y ∈ (corrected (B.canonical s)).M d, Work.T06.lift (openChow j 8) y = x := by
  let C := corrected (B.canonical s)
  let D := corrected (B.canonical t)
  let ρ := restrictAll (openChow j 8)
  have hρ : Corrected.Compatible C D j ρ :=
    compatible b dim w (Cotangent.models s) (Cotangent.models t)
  suffices D.M d ≤ (C.M d).map ρ from Submodule.mem_map.mp (this hx)
  apply Submodule.span_le.mpr
  rintro _ ⟨A,i,hi,he,rfl⟩
  obtain ⟨L,u,hu⟩ := source s v t j a r (by rw [e,w]) A
  refine Submodule.mem_map.mpr ⟨(C.v ^ i) (C.gen L),
    Submodule.subset_span ⟨L,i,hi,(codim s t j _ w A L u hu).trans he,rfl⟩,?_⟩
  clear hi he
  induction i with
  | zero => simpa using hρ.baseChange A L u hu
  | succ i ih => rw [pow_succ',pow_succ' D.v,Module.End.mul_apply,hρ.mul_v,ih]; rfl

#print axioms group

end H4.Stacks433.EulerGeometry.Spread
end
