import H4Work05Degree

/-!
# 全空間への切断を六回目の一点の計算へ帰着する

超平面切断が各素サイクルの上で台を保ち次元を一つ下げると仮定する。
0 から 5 回の切断の順像は射影閉包の次元から消える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000

open Compactification (closure projective whole center affine)
variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

section Pull
variable [Flat (projective z)] [LocallyOfFinitePresentation (projective z)]
  [GeometricallyIntegral (projective z)]

theorem whole_lift (hi : i.val < 6) (x : z.Y) :
    whole z hi x = liftPoint (projective z) x := by
  have := (rankTotal z hi).integral
  have le : whole z hi x ≤ liftPoint (projective z) x :=
    (le_lift _ _ _).mpr (Compactification.whole_over z hi x).le
  refine (Specializes.antisymm le ?_).eq.symm
  obtain ⟨u,hu⟩ := generalization_mem (affine z) (x:=liftPoint (q i z) x)
    (z:=liftPoint (projective z) x) le
  have eq : q i z u = x := by
    rw [← Compactification.over_stage,Scheme.Hom.comp_apply,hu,H4.Generic.Cycles.Flag.projection]
  rw [← hu,whole]
  exact Specializes.map ((le_lift (q i z) u x).mpr eq.le) (affine z).continuous

theorem whole_kills (hi : i.val < 6) : Kills (vertical z hi) := by
  let f := pullCH (projective z) (conditions_of_geometricallyReduced _) 0
  have e : linear (vertical z hi) = f.comp (cl 0) := by
    apply Finsupp.addHom_ext
    intro x n
    have he : f (prime 0 x) = vertical z hi x := by
      rw [vertical,whole_lift z hi]
      exact pull_prime _ _ _
    rw [linear_single,AddMonoidHom.comp_apply,cl_single,map_zsmul,he]
  intro c hc
  rw [e,AddMonoidHom.comp_apply,cl_principal _ hc,map_zero]
end Pull

/-- 超平面類の作用を点の閉包上の因子で表すことだけを要求する。 -/
def Divisors {X : Scheme.{0}} (H : AddMonoid.End (CH X 0)) : Prop :=
  ∀ y : X, H (prime 0 y) ∈ AddSubgroup.closure {u : CH X 0 |
    ∃ t : X, t ≤ y ∧ (Order.height t).toNat + 1 = (Order.height y).toNat ∧ u = prime 0 t}

def above (x : z.Y) (r : ℕ) := AddSubgroup.closure {u : CH (closure z) 0 |
  ∃ t : closure z, projective z t ≤ x ∧ (Order.height x).toNat + r = (Order.height t).toNat ∧
    u = prime 0 t}

variable {H : AddMonoid.End (CH (closure z) 0)}

theorem cut_above (div : Divisors H) (x : z.Y) (r : ℕ) :
    above z x (r+1) ≤ (above z x r).comap H := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨y,hy,h,rfl⟩
  refine (AddSubgroup.closure_le (above z x r)).mpr ?_ (div y)
  rintro _ ⟨t,ht,e,rfl⟩
  exact AddSubgroup.subset_closure ⟨t,le_trans (Specializes.map ht (projective z).continuous) hy,
    by omega,rfl⟩

theorem above_drops (x : z.Y) (r : ℕ) (hr : 0 < r) : above z x r ≤ dropped z := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨t,ht,h,rfl⟩
  refine AddSubgroup.subset_closure ⟨t,?_,rfl⟩
  intro e
  have le := Order.height_mono ht
  rw [e] at le
  rw [ResidueHeight.tr_point (Compactification.field i z) x,
    ResidueHeight.tr_point (projective z ≫ Compactification.field i z) t] at le h
  simp only [ENat.toNat_natCast] at h
  have := Nat.cast_le.mp le
  omega

theorem whole_power (hi : i.val < 6) (div : Divisors H) (x : z.Y) (n : ℕ) (hn : n ≤ 6) :
    (H ^ n) (vertical z hi x) ∈ above z x (6-n) := by
  induction n with
  | zero =>
    rw [pow_zero,AddMonoid.End.one_apply]
    exact AddSubgroup.subset_closure ⟨whole z hi x,(Compactification.whole_over z hi x).le,
      (Compactification.whole_dim z hi x).symm,rfl⟩
  | succ n ih =>
    rw [pow_succ']
    change H ((H ^ n) (vertical z hi x)) ∈ _
    have h := ih (by omega)
    rw [show 6-n = 6-(n+1)+1 by omega] at h
    exact cut_above z div x _ h

theorem whole_lower (hi : i.val < 6) (div : Divisors H) (x : z.Y) (j : ℕ) (hj : j < 6) :
    (H ^ j) (vertical z hi x) ∈ dropped z :=
  above_drops z x _ (by omega : 0 < 6-j) (whole_power z hi div x j hj.le)

theorem center_degree (x : z.Y) : residueDegree (projective z) (center z x) = 1 := by
  have h := residueDegree_comp (center z) (projective z) x
  rw [Compactification.center_over,residueDegree_id,residueDegree_one (center z),mul_one] at h
  exact h.symm

theorem whole_cuts (hi : i.val < 6) (div : Divisors H) (x : z.Y)
    (six : (H ^ 6) (vertical z hi x) - prime 0 (center z x) ∈ dropped z) :
    Cuts z H x (whole z hi x) 6 := by
  intro j _ hj
  split
  · rename_i e
    subst j
    exact ⟨center z x,by rw [← Scheme.Hom.comp_apply,Compactification.center_over]; rfl,
      center_degree z x,six⟩
  · rename_i e; exact whole_lower z hi div x j (by omega)

#print axioms whole_kills
#print axioms whole_cuts
end H4.Work.T05.OnFiber.Projective
end
