import H4EulerAxisProjection

/-!
# 一つの直線と六平面の同時実現

六行の小行列が可逆なチャートを使う。非被約な試験環とその剰余体上で
同じ列を追跡できるようにする。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Homogeneous
open PointCut H4.Stacks433.EulerGeometry.LocalCut
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable (e : Adapted f)
open H4.LM.BaseChange
variable {K : Type} [Field K]

structure AtFlag (f : K₀ →+* F) (b : F →+* R) (A : Matrix V Col R) (v : V → R)
    (t : Spec (.of R) ⟶ (bundle f).Y) : Prop where
  fld : t ≫ₘ Split.scalar f = spec b
  plane : IsBasis ((t ≫ₘ (bundle f).f) ≫ₘ toGrass f) (A.map (gamma R))
  axis : Represents t (gamma R ∘ v)

variable {A : Matrix V Col R} {v : V → R} {t : Spec (.of R) ⟶ (bundle f).Y} {b : F →+* R}

theorem AtFlag.pull (h : AtFlag f b A v t) (g : R →+* S) :
    AtFlag f (g.comp b) (A.map g) (g ∘ v) (Spec.map (CommRingCat.ofHom g) ≫ₘ t) := by
  let j := Spec.map (CommRingCat.ofHom g)
  have eq (a : R) : j.appTop.hom (gamma R a) = gamma S (g a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)).symm) a
  constructor
  · rw [Category.assoc,h.fld,spec,spec,CommRingCat.ofHom_comp,Spec.map_comp]
  · have m : (A.map (gamma R)).map j.appTop.hom = (A.map g).map (gamma S) := by
      ext i l
      exact eq _
    have c : IsBasis (j ≫ₘ (t ≫ₘ (bundle f).f) ≫ₘ toGrass f)
        ((A.map (gamma R)).map j.appTop.hom) := Gr.basis_comp h.plane j
    rw [m,← Category.assoc,← Category.assoc] at c
    exact @c
  · have r := Homogeneous.Same.base h.axis j
    rw [Represents,Category.assoc,← read_vec]
    have m : Homogeneous.row (gamma S ∘ g ∘ v) =
        Homogeneous.read j (Homogeneous.row (gamma R ∘ v)) := by
      funext i x
      refine Eq.trans ?_ (read_global j (gamma R (v i)) x).symm
      exact congrArg (fun z => (Spec (.of S)).presheaf.germ ⊤ x trivial z) (eq (v i)).symm
    rw [m]
    exact r

theorem AtFlag.unique (h : AtFlag f b A v t) {w : Spec (.of R) ⟶ (bundle f).Y}
    (k : AtFlag f b A v w) : t = w := by
  apply same_ray _ (Homogeneous.Same.trans (Homogeneous.Same.symm h.axis) k.axis)
  let a := t ≫ₘ (bundle f).f
  let c := w ≫ₘ (bundle f).f
  have e : a ≫ₘ toGrass f = c ≫ₘ toGrass f := Gr.basis_unique h.plane k.plane
  have p : a ≫ₘ Family.proj f = c ≫ₘ Family.proj f := by
    dsimp only [a,c]
    rw [Category.assoc,Category.assoc]
    exact h.fld.trans k.fld.symm
  have z := (classify f _ (a ≫ₘ Family.proj f) (a ≫ₘ toGrass f)).mp (by
    rw [diag_model,Category.assoc,← projection_over,toGrass,← Category.assoc,← Category.assoc]
    exact @H4.Work.T17.universal _ (a ≫ₘ groundProjection f))
  exact z.unique ⟨rfl,rfl⟩ ⟨p.symm,e.symm⟩

theorem basis_vec {T : Scheme.{0}} {u : T ⟶ Gr.scheme} {M : Matrix V Col Γ(T,⊤)}
    (a : IsBasis u M) (w : Col → Γ(T,⊤)) : Contains u (M *ᵥ w) := by
  intro P j i x h
  obtain ⟨N,_,hn⟩ := a j i x h
  refine ⟨N *ᵥ (j.appTop.hom ∘ w),?_⟩
  rw [mulVec_mulVec,← hn]
  exact funext (RingHom.map_mulVec _ _ _)

theorem make (b : F →+* R) {j : Gr.Index} (rank : IsUnit (Gr.rows j A).det)
    (orth : ∀ i l, ∑ k, b (coeff f k) * A k i * A k l = 0)
    (hv : ∃ w, A *ᵥ w = v) (u : ∃ i, IsUnit (v (j (.inl i)))) :
    ∃ t, AtFlag f b A v t := by
  have h : IsUnit (Gr.rows j (matrixOf (fun i => gamma R ∘ A.col i))).det := by
    rw [← PointCut.det_map]
    exact rank.map _
  obtain ⟨p,hp,x,eq,bp⟩ := plane_point f (spec b) _ h (by
    intro i l
    have z := congrArg (gamma R) (orth i l)
    simp only [map_sum,map_mul,map_zero] at z
    simp only [spec_read,Function.comp_apply]
    exact z)
  have bv : IsBasis (x ≫ₘ Gr.ι j) (A.map (gamma R)) := @bp
  have mem : Contains (x ≫ₘ Gr.ι j) (gamma R ∘ v) := by
    obtain ⟨w,rfl⟩ := hv
    rw [show gamma R ∘ (A *ᵥ w) = _ from funext (RingHom.map_mulVec (gamma R) A w)]
    exact basis_vec bv _
  obtain ⟨i,hi⟩ := u
  obtain ⟨a,ha,r⟩ := ray_on_model p x eq _ mem (i:=i) (hi.map _)
  refine ⟨a,⟨?_,?_,r⟩⟩
  · rw [Split.scalar,← Category.assoc,ha,hp]
  · rw [ha,eq]
    exact @bv

#print axioms AtFlag.pull
#print axioms AtFlag.unique
#print axioms make

theorem flag_of_field {b : F →+* K} {t : Spec (.of K) ⟶ (bundle f).Y}
    (h : t ≫ₘ Split.scalar f = spec b) (ht : t (ptOf _) ∈ zeroSet e) :
    ∃ j : Gr.Index, ∃ A : Matrix V Col K, AtFlag f b A (b ∘ direction e) t ∧ Gr.rows j A = 1 ∧
      (∀ w, quadratic f b (A *ᵥ w) = 0) ∧
      (∃ w, A *ᵥ w = b ∘ direction e) ∧ (∃ i, (b ∘ direction e) (j (.inl i)) ≠ 0) := by
  let p := t ≫ₘ (bundle f).f
  obtain ⟨j,x,hx⟩ := on_chart (p ≫ₘ toGrass f)
  have r := (field_zero e t h).mp ht
  have mem := member_of_ray t (axis_ne e b) r
  rw [show (t ≫ₘ (bundle f).f) ≫ₘ toGrass f = _ from hx] at mem
  have ne := pivot_ne j x (axis_ne e b) mem
  rw [space_chart] at mem
  refine ⟨j,Work.T17.columns j x,⟨h,?_,r⟩,?_,?_,mem,ne⟩
  · rw [gamma_matrix,hx]
    exact Gr.basis_frame j x
  · change (Gr.rows j (Gr.frame j x)).map (evalK K) = _
    rw [Gr.rows_self,Matrix.map_one _ (map_zero _) (map_one _)]
  intro w
  have a : (p ≫ₘ groundProjection f) ≫ₘ Gr.groundMap = spec (b.comp f) := by
    have hp : p ≫ₘ Family.proj f = spec b := by unfold p; rw [Category.assoc]; exact h
    rw [Category.assoc,projection_over,← Category.assoc,hp,spec,spec,CommRingCat.ofHom_comp,
      Spec.map_comp]

  have q := space_isotropic (p ≫ₘ groundProjection f) (b.comp f) a
  rw [Category.assoc,← toGrass,hx,space_chart] at q
  exact q _ ⟨w,rfl⟩

#print axioms flag_of_field

end H4.Stacks433.Two.Ground.AxisCut
end
