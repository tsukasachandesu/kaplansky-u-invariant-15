import H4EulerSquare

/-!
# 中間の底で補正順像を持ち上げる

中間の底 W は源なので準射影的である。通常の Chow 類の持ち上げには
W 上の解消だけを用いる。全体の底で解消を選ぶ必要はない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 880000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open B Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]
    (W : Source p)

abbrev data (p : P ⟶ Spec (.of k)) [Smooth p] := chernData (models p)

/-- 底 W で任意の直線束列を作用させてから P に送ることができる類。 -/
def localM (i : ℤ) : AddSubgroup (Carrier W.Y) where
  carrier := {z | ∀ ls : List (Line W.Y), Work.T06.send (data p) W (Work.T06.act W ls z) ∈
    (corrected (canonical p)).M (Corrected.codim W + i + ls.length)}
  zero_mem' := by intro ls; rw [map_zero,map_zero]; exact Submodule.zero_mem _
  add_mem' := by
    intro z w hz hw ls
    rw [map_add,map_add]
    exact Submodule.add_mem _ (hz ls) (hw ls)
  neg_mem' := by
    intro z hz ls
    rw [map_neg,map_neg]
    exact Submodule.neg_mem _ (hz ls)

theorem local_basic : fundamental (data p) W ∈ localM W 0 := by
  intro ls
  rw [add_zero]
  exact Work.T06.closed (data p) (Work.T06.whitney (models p) projections
    (fun U => Work.T03.norm_formula p U.f) (Work.T03.curve_degree p)
    (A5.normal_whitney (models p))) W ls

theorem local_line {i : ℤ} {z : Carrier W.Y} (hz : z ∈ localM W i) (l : Line W.Y) :
    H (c₁ W 8 l) z ∈ localM W (i+1) := by
  intro ls
  rw [← act_swap,show Corrected.codim W + (i+1) + ls.length =
    Corrected.codim W + i + (↑(l::ls).length : ℤ) by simp; omega]
  exact hz _

variable (V : Source (W.f ≫ₘ p))

omit [CharZero k] [Smooth p] in
theorem codim_comp : Corrected.codim (composite W V) =
    Corrected.codim W + Corrected.codim V := by
  change _ - (V.dim : ℤ) = _ - (W.dim : ℤ) + ((W.dim : ℤ) - V.dim)
  omega

theorem local_push {i : ℤ} {z : Carrier V.Y}
    (hz : z ∈ localM (composite W V) i) :
    Work.T06.lift (send V) z ∈ localM W (Corrected.codim V + i) := by
  intro ls
  have a := hz (ls.map (Line.pull V.f))
  rw [List.length_map,codim_comp,add_assoc (Corrected.codim W) (Corrected.codim V) i,
    send_pulled_lines (W:=W) (Y:=composite W V) V.f rfl (data p) (Work.T03.descend _ V)] at a
  exact a

theorem local_lift (i : ℤ) (y : CH W.Y 8) (hy : y ∈ chow W.Y i) :
    ∃ z ∈ localM W i, z.1 = y := by
  let q := W.f ≫ₘ p
  let s := IAS.resolution q W.qp
  unfold chow at hy
  induction hy using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨x,hx,rfl⟩ := h
    let T := s.model x
    have h := local_push W T (local_basic (composite W T))
    rw [add_zero,codim_model s x,hx] at h
    refine ⟨_,h,?_⟩
    have e : send T (prime 8 (genericPoint T.Y)) = T.degree • prime 8 T.image :=
      congrArg Prod.fst (basic (data q) T)
    rw [T.degree_eq_of_birational (s.dim x) (s.birational x),one_smul,s.image] at e
    exact e
  | zero => exact ⟨0,(localM W i).zero_mem,rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨z,hz,rfl⟩ := a
    obtain ⟨w,hw,rfl⟩ := b
    exact ⟨z+w,(localM W i).add_mem hz hw,rfl⟩
  | neg _ _ a =>
    obtain ⟨z,hz,rfl⟩ := a
    exact ⟨-z,(localM W i).neg_mem hz,rfl⟩

private theorem H_times {X : Scheme.{0}} (b : AddMonoid.End (CH X 8)) (z : Carrier X) :
    H b (timesV X z) = timesV X (H b z) := by
  change (b 0,b ((-2 : ℤ) • z.1) + (b^4) 0,
    b ((-2 : ℤ) • z.2.1) + (b^4) ((-2 : ℤ) • z.1) + 4 • (b^7) 0) =
    (0,(-2 : ℤ) • b z.1,(-2 : ℤ) • (b z.2.1 + (b^4) z.1))
  rw [map_zero,map_zero,map_zero,smul_zero,add_zero,add_zero,
    map_zsmul,map_zsmul,map_zsmul]
  exact Prod.ext rfl (Prod.ext rfl (smul_add (-2 : ℤ) (b z.2.1) ((b^4) z.1)).symm)

omit [IsIntegral P] [Smooth p] in
theorem act_times (ls : List (Line W.Y)) (z : Carrier W.Y) :
    Work.T06.act W ls (timesV W.Y z) = timesV W.Y (Work.T06.act W ls z) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact (congrArg (H (c₁ W 8 l)) ih).trans (H_times _ _)

theorem local_multiple {i : ℤ} {z : Carrier W.Y} (hz : z ∈ localM W (i+3))
    (ls : List (Line W.Y)) :
    Work.T06.send (data p) W (Work.T06.act W ls (timesV W.Y z)) ∈
      (corrected (canonical p)).multiples (Corrected.codim W + i + ls.length) := by
  have h := hz ls
  rw [show Corrected.codim W + (i+3) + ls.length =
    Corrected.codim W + i + ls.length + 3 by omega] at h
  rw [act_times]
  exact ⟨_,h,(lift_v _ _).symm⟩

theorem local_times {i : ℤ} {z : Carrier W.Y} (hz : z ∈ localM W (i+3)) :
    timesV W.Y z ∈ localM W i := by
  intro ls
  obtain ⟨y,hy,e⟩ := local_multiple W hz ls
  exact e ▸ (corrected (canonical p)).v_mem _ hy

/-- 一次項の一致と二次項の法 4 での一致から、同じ係数での持ち上げを作る。 -/
theorem lift_exact {i : ℤ} (z w : Carrier W.Y) (hw : w ∈ localM W (i+3))
    (h₀ : z.1 = 0) (h₁ : z.2.1 = (-2 : ℤ) • w.1)
    (h₂ : z.2.2 - (-2 : ℤ) • w.2.1 ∈ chow W.Y (i+6))
    (e : ∃ y, z.2.2 - (-2 : ℤ) • w.2.1 = (4 : ℤ) • y) :
    ∃ u ∈ localM W (i+3), z = timesV W.Y u := by
  have := source_noetherian p W
  obtain ⟨y,hy⟩ := e
  have eq := (residue_exact (W.f ≫ₘ p) 4 (by decide) _ _ h₂).mp
    (by rw [hy,residue_zero])
  obtain ⟨x,hx,ex⟩ := eq
  obtain ⟨a,ha,ea⟩ := local_lift W _ x hx
  rw [show i+6 = i+3+3 by omega] at ha
  refine ⟨w + timesV W.Y a,(localM W _).add_mem hw (local_times W ha),?_⟩
  rw [map_add,Truncated.square,ea]
  change z = ((0,(-2 : ℤ) • w.1,(-2 : ℤ) • w.2.1) : Carrier W.Y) + (0,0,(4 : ℤ) • x)
  rw [Prod.mk_add_mk,Prod.mk_add_mk,add_zero,add_zero]
  exact Prod.ext h₀ (Prod.ext h₁ (sub_eq_iff_eq_add'.mp ex))

#print axioms local_lift
#print axioms lift_exact

end H4.Stacks433.EulerGeometry
