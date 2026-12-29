import H4EulerPointFrame
import H4EulerPolarPlane

/-!
# ベクトルから射影束の直線を作る

射影閉包の先頭座標を零とし、グラフ上の六成分で射を復元する。
この構成では試験スキームの被約性を使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.Homogeneous H4.Stacks433.Two.Six.Local
open H4.Work.T17
variable {T : Scheme.{0}} {F : Type} [Field F] {f : K₀ →+* F}

def fullRow (v : V → Γ(T,⊤)) : Fin 16 → Γ(T,⊤) := Fin.cons 0 v

variable {chartIndex : Gr.Index}

theorem ray_on_ground (u : T ⟶ Gr.ground) (x : T ⟶ Gr.chart)
    (eq : u ≫ₘ Gr.groundPlane = x ≫ₘ Gr.ι chartIndex)
    (v : V → Γ(T,⊤)) (hv : Contains (x ≫ₘ Gr.ι chartIndex) v) {i : Col} (hi : IsUnit (v (chartIndex (.inl i)))) :
    ∃ t : T ⟶ space.Y, t ≫ₘ space.f = u ∧
      Homogeneous.Same (row v) (Split.planeVector (t ≫ₘ Ground.plane.edge)) := by
  let w := fullRow v
  have unit : IsUnit ((w ∘ index chartIndex) i.succ) := by
    simp only [Function.comp_apply,w,fullRow,index,Fin.cons_succ]
    exact hi
  have recov : Six.Local.extend chartIndex x (pick chartIndex (row w)) = row w := by
    apply row_recovery
    rw [show (fun j : V => w j.succ) = v by funext j; simp [w,fullRow]]
    exact @hv
  obtain ⟨l,hl,cl⟩ := realize_row (u ≫ₘ Gr.groundMap) (w ∘ index chartIndex) unit
  let b := pullback.fst (projectiveMap K₀ 6) (u ≫ₘ Gr.groundMap)
  let d := pullback.snd (projectiveMap K₀ 6) (u ≫ₘ Gr.groundMap)
  obtain ⟨t,ht,ct⟩ := Ground.plane.make chartIndex u x eq
  let j := pullback.lift l (𝟙 T) (hl.trans (Category.id_comp _).symm)
  have jb : j ≫ₘ b = l := pullback.lift_fst ..
  have jd : j ≫ₘ d = 𝟙 T := pullback.lift_snd ..
  have ef : (j ≫ₘ t) ≫ₘ closure.f = u := by
    change (j ≫ₘ t) ≫ₘ Ground.plane.projective = _
    rw [Category.assoc,ht,← Category.assoc]
    exact (congrArg (· ≫ₘ u) jd).trans (Category.id_comp _)
  have full : Homogeneous.Same (row w) (std ((j ≫ₘ t) ≫ₘ Ground.plane.homogeneous)) := by
    have h := ct.base j
    change Homogeneous.Same (Homogeneous.read j (Six.Local.extend chartIndex (d ≫ₘ x) (std b))) _ at h
    rw [extend_read,std_read,jb,← Category.assoc,jd,Category.id_comp,std_read] at h
    rw [Category.assoc]
    have k := extend_same chartIndex x (show Homogeneous.Same (pick chartIndex (row w)) (std l) from cl)
    rw [recov] at k
    exact k.trans h
  have zero : std ((j ≫ₘ t) ≫ₘ Ground.plane.homogeneous) 0 = 0 := by
    funext z
    obtain ⟨c,h⟩ := full.symm z
    rw [h]
    change _ * T.presheaf.germ ⊤ z trivial 0 = 0
    rw [map_zero,mul_zero]
  obtain ⟨a,ha⟩ := (Ground.plane.at_infinity _).mp zero
  refine ⟨a,?_,?_⟩
  · change a ≫ₘ Ground.plane.edge ≫ₘ closure.f = _
    rw [← Category.assoc,ha,ef]
  change Homogeneous.Same _ (Split.planeVector (a ≫ₘ Ground.plane.edge))
  rw [ha]
  intro z
  obtain ⟨c,h⟩ := full z
  refine ⟨c,fun k => ?_⟩
  rw [Split.planeVector,std_read]
  simpa only [Homogeneous.row,w,fullRow,Fin.cons_succ] using h k.succ

#print axioms ray_on_ground

theorem ray_on_model (u : T ⟶ model f) (x : T ⟶ Gr.chart)
    (eq : u ≫ₘ toGrass f = x ≫ₘ Gr.ι chartIndex)
    (v : V → Γ(T,⊤)) (hv : Contains (x ≫ₘ Gr.ι chartIndex) v) {i : Col} (hi : IsUnit (v (chartIndex (.inl i)))) :
    ∃ t : T ⟶ (bundle f).Y, t ≫ₘ (bundle f).f = u ∧
      Homogeneous.Same (row v) (Split.planeVector (t ≫ₘ Split.project f)) := by
  obtain ⟨a,h,k⟩ := ray_on_ground (chartIndex:=chartIndex) (u ≫ₘ groundProjection f) x
    (by rw [Category.assoc]; exact eq) v hv hi
  let t := (Ground.square f).lift a u h
  have ht : t ≫ₘ Ground.top f = a := (Ground.square f).lift_fst ..
  refine ⟨t,(Ground.square f).lift_snd ..,?_⟩
  rw [Split.project,← Category.assoc,ht]
  exact k

theorem same_ray_on_ground {a b : T ⟶ space.Y}
    (h : a ≫ₘ space.f = b ≫ₘ space.f)
    (e : Homogeneous.Same (Split.planeVector (a ≫ₘ Ground.plane.edge))
      (Split.planeVector (b ≫ₘ Ground.plane.edge))) : a = b := by
  let A := a ≫ₘ Ground.plane.edge
  let B := b ≫ₘ Ground.plane.edge
  have h₀ : A ≫ₘ Ground.plane.projective = B ≫ₘ Ground.plane.projective := by
    unfold A B
    rw [Category.assoc,Category.assoc]
    exact h
  apply (cancel_mono Ground.plane.edge).mp
  apply Ground.plane.proj_ext h₀
  apply Homogeneous.hom_ext
  · rw [Category.assoc A,Category.assoc B,Ground.plane.proj_base,← Category.assoc A,
      ← Category.assoc B,h₀]
  intro x
  obtain ⟨u,t⟩ := e x
  refine ⟨u,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    have ea := (Ground.plane.at_infinity A).mpr ⟨a,rfl⟩
    have eb := (Ground.plane.at_infinity B).mpr ⟨b,rfl⟩
    rw [ea,eb,Pi.zero_apply,mul_zero]
  | succ i =>
    have p := t i
    rw [Split.planeVector,Split.planeVector,std_read,std_read] at p
    exact p

theorem same_ray {a b : T ⟶ (bundle f).Y}
    (h : a ≫ₘ (bundle f).f = b ≫ₘ (bundle f).f)
    (e : Homogeneous.Same (Split.planeVector (a ≫ₘ Split.project f))
      (Split.planeVector (b ≫ₘ Split.project f))) : a = b := by
  apply (Ground.square f).hom_ext _ h
  apply same_ray_on_ground
  · rw [Category.assoc,Category.assoc,(Ground.square f).w,← Category.assoc,← Category.assoc,h]
  rw [Category.assoc,Category.assoc]
  exact e

#print axioms ray_on_model
#print axioms same_ray

end H4.Stacks433.Two.Ground.PointCut
end
