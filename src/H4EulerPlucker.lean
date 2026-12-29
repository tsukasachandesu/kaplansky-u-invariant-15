import H4Work05Projective

/-!
# 通常の Gr(6,15) の Plücker 埋め込み

零形式に対しては全ての六平面が全等方なので、既存の全等方部分空間の
表現性から、通常の Gr の閉埋め込みも得られる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.LM
namespace H4.Stacks433.Two.Plucker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Work.T05.Plucker

private theorem zero_form {T : Scheme.{0}} (s : T ⟶ Gr.base) (g : T ⟶ Gr.scheme) :
    Gr.orthogonal (diagAt (fun _ => 0) s) g := by
  intro X u e x _
  rw [← diagAt_comp]
  have h : (Segre.read (u ≫ₘ s)) ∘ (fun _ : V => 0) = fun _ => 0 := by funext _; exact map_zero _
  rw [diagAt,h,Matrix.diagonal_zero,Matrix.mul_zero,Matrix.zero_mul]

theorem represents : Represents (fun _ => (0 : ℚ)) Gr.structureMap (𝟙 Gr.scheme) where
  valid := zero_form _ _
  classify x v := by
    refine ⟨fun _ => ⟨v,⟨?_,Category.comp_id _⟩,?_⟩,fun _ => zero_form x v⟩
    · apply Segre.read_mono
      exact Subsingleton.elim _ _
    intro w hw
    simpa using hw.2

theorem closed {n : ℕ} (e : Gr.Index ≃ Fin (n+1)) :
    IsClosedImmersion (morphism e Gr.structureMap (𝟙 Gr.scheme)) :=
  H4.Work.T05.Plucker.closed e _ _ _ represents

theorem qp : QuasiProjective Gr.structureMap := quasi _ _ _ represents

theorem proper : IsProper Gr.structureMap := by
  classical
  let : Nonempty Gr.Index := ⟨finSumFinEquiv⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=Gr.Index)).ne'
  let e := Fintype.equivFinOfCardEq hn
  have := closed e
  have := properProjectiveMap ℚ n
  rw [← overBase e Gr.structureMap (𝟙 Gr.scheme)]
  infer_instance

#print axioms represents
#print axioms closed
#print axioms qp
#print axioms proper
end H4.Stacks433.Two.Plucker
end
