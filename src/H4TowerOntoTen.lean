import H4TowerTenKeep
import H4TowerOnto

/-! # 式 (8) の通常の余次元二の降下を旗の最後まで延長する

10 変数では最初の五係数と残った五係数を同時に使い、
11 変数以上には従来の任意の小さい斜体に対する保存を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.IncidenceChart
open H4.LM H4.LM.BaseChange H4Coordinates H4Coordinates.Cuts QuadricCycle.Chart
open H4.Work.T10 H4.Work.T10.Family
namespace H4.Tower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 530000
attribute [local instance] noethStage H4.Work.T09.Direct.integral_model

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (g : F →+* E)

open Kap15.H4Coordinates.Cuts.Pencil




theorem affine_two_ten [CharZero F] (a : Fin 10 → F) (h : Aniso a) (m : ℤ) :
    AffineTwoZeroAt m (firstAffine a) := by
  let K := Rational F 4
  let c := diagonalValue (a 0) (Ten.first a)
  let b := Ten.last a
  have ha := anisotropic_coeff_ne_zero a h
  have hb (i) : b i ≠ 0 := ha _
  have nz (i) : (algebraMap F K ∘ b) i ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F K).injective).mpr (hb i)
  obtain ⟨hd,hu,hn⟩ := Cone.ring_properties c _ nz
  apply affineTwo_of_equiv (chartEquiv a).toRingEquiv
  apply reduce_all (k:=4) _ (tail a) (fun i => ha _)
  apply affineTwo_of_equiv (Cone.modelEquiv c _ (nz 0))
  apply affine_two_resolved
  intro I _ M
  exact Cone.resolve (Cone.equation_split_for b hb (Ten.keep_ten h)) (Cone.diag_pure _) M

theorem onto_ten (a : Fin 10 → F) (ha : ∀ i, a i ≠ 0)
    [Fact (∀ t : ChartFrac F 7, t^2 ≠ radicand (m:=7) a + 0*t)]
    (m : ℤ) : Onto f (algebraMap F (Chart (m:=7) a)) m := by
  by_contra bad
  let := (Spec.preimage (parameter f)).hom.toAlgebra
  have := charZero_stage f
  have : CharZero (model f).functionField := charZero_of_injective_algebraMap
    (algebraMap F (model f).functionField).injective
  obtain ⟨hi,t,ht,hp,_⟩ := one_bad (n:=2) a ha m bad
  exact hp (affine_two_ten _ hi 2 t ht)

theorem onto_ten_path {f : K₀ →+* F} {g : F →+* E} {ds : List ℕ} (p : ChartPath F E g ds)
    (bound : ∀ d ∈ ds, 10 ≤ d) (m : ℤ) : Onto f g m := by
  induction p with
  | nil => exact onto_id _ m
  | @cons K L _ _ k a ha hn v ds rest ih =>
    have base : 7 ≤ k := by have := bound (k+3) (by simp); omega
    have here : Onto f (algebraMap K (Chart (m:=k) a)) m := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' base
      cases n with
      | zero => exact onto_ten f a ha m
      | succ n => exact onto_large f (k:=n) a ha m
    exact here.trans (ih (fun i hi => bound i (List.mem_cons_of_mem _ hi)))

#check onto_ten_path
#print axioms affine_two_ten
#print axioms onto_ten
#print axioms onto_ten_path
end H4.Tower
end
