import H4SeedGrClosure
import H4Work05Projective
import H4Segre

/-! # 一般ファイバー上での各段とその相対射影閉包の準射影性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {i : I} {a : Level i.val} (z : StageOver a)

open H4.LM

theorem qp_closure (h : QuasiProjective (field i z)) :
    QuasiProjective (projective z ≫ field i z) := by
  obtain ⟨n,u,hu,eq⟩ := projectiveAmbient_of_qp (field i z) h 15
  exact ⟨n,(embed z).imageι ≫ u,inferInstance,by rw [Category.assoc,eq]; rfl⟩

theorem qp_total (h : QuasiProjective (field i z)) :
    QuasiProjective (q i z ≫ field i z) := by
  obtain ⟨n,u,hu,eq⟩ := qp_closure z h
  exact ⟨n,affine z ≫ u,inferInstance,by rw [Category.assoc,eq,← Category.assoc,over_stage]⟩

theorem qp_stage (n : ℕ) (hn : n ≤ 6) :
    QuasiProjective ((stage n hn).down ≫ fieldMap) := by
  induction n with
  | zero =>
    change QuasiProjective (𝟙 P ≫ fieldMap)
    rw [Category.id_comp]
    exact Plucker.fiber_qp
  | succ n ih =>
    let r : I := ⟨n, by omega⟩
    let w := stage n (show n ≤ 6 by omega)
    obtain ⟨d,u,hu,e⟩ := qp_total (i:=r) w (ih (by omega))
    change QuasiProjective (((j r w ≫ q r w) ≫ w.down) ≫ fieldMap)
    exact ⟨d,j r w ≫ u,inferInstance,by rw [Category.assoc,e,field]; simp only [Category.assoc]⟩

theorem qp_six (i : I) (hi : i.val < 6) :
    QuasiProjective (projective (i:=i) (stage i.val hi.le) ≫ field i (stage i.val hi.le)) :=
  qp_closure _ (qp_stage _ _)

#print axioms qp_six
end H4.Work.T05.OnFiber.Compactification
end
