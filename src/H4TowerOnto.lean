import H4TowerSlice
import H4TowerResolvedNull
import H4CodimTwoLaws

/-! # 式 (8) の通常の余次元二の降下

16 変数の一段で、整数係数を含む全係数について制限が全射になる。
五つの座標を残した切片の座標環で、有限自由分解と局所長によって
全ての高さ二の素サイクルを消す。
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


theorem affine_two_resolved {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [UniqueFactorizationMonoid S] [Algebra ℚ S] (h : Cone.AllResolved S) (m : ℤ) :
    AffineTwoZeroAt m (Spec (.of S)) := by
  intro x hx
  exact CodimTwo.prime_zero x hx
    ((CodimTwo.laws S).all h x.asIdeal (CodimTwo.primitive x hx)) m

theorem affine_two_slice {K : Type} [Field K] [Algebra F K] [CharZero F] [CharZero K]
    {c : K} (keep : PreservesSmall F c) (b : Fin 5 → F) (hb : ∀ i, b i ≠ 0) (m : ℤ) :
    AffineTwoZeroAt m (Spec (.of (Model c (algebraMap F K ∘ b)))) := by
  have nz (i) : (algebraMap F K ∘ b) i ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr (hb i)
  obtain ⟨hd,hu,hn⟩ := Cone.ring_properties c _ nz
  apply affineTwo_of_equiv (Cone.modelEquiv c _ (nz 0))
  exact affine_two_resolved (Cone.all_resolved keep b hb) m

theorem no_slice [CharZero F] {k : ℕ} (a : Fin (k+11) → F) : ¬ SliceObstruction a := by
  rintro ⟨keep,hb,x,hx,nx⟩
  exact nx (affine_two_slice keep _ hb 2 x hx)

theorem onto_sixteen (q : Fin 16 → F) (hq : Aniso q)
    [hn : Fact (∀ t : Rat14 F, t ^ 2 ≠ rad q + 0*t)] (m : ℤ) :
    Onto f (algebraMap F (Quad q)) m := by
  by_contra bad
  obtain ⟨_,h⟩ := slice_of_not_onto q hq bad
  let := (Spec.preimage (parameter f)).hom.toAlgebra
  have := charZero_stage f
  have : CharZero (model f).functionField := charZero_of_injective_algebraMap
    (algebraMap F (model f).functionField).injective
  exact no_slice _ h

/-- 全ての有限の到達体で、初期体からの制限が全射になる。 -/
theorem onto_reached {f : K₀ →+* F} (h : Reached F f) (m : ℤ) :
    Onto (RingHom.id K₀) f m := by
  induction h with
  | base => exact onto_id _ m
  | @extend L _ u hist q hq hn ih =>
    exact ih.trans (onto_sixteen u q hq m)

/-- 11 変数以上では、同じ五変数切片を使える。 -/
theorem onto_large {k : ℕ} (a : Fin (k+11) → F) (ha : ∀ i, a i ≠ 0)
    [Fact (∀ t : ChartFrac F (k+8), t^2 ≠ radicand (m:=k+8) a + 0*t)]
    (m : ℤ) : Onto f (algebraMap F (Chart (m:=k+8) a)) m := by
  by_contra bad
  let := (Spec.preimage (parameter f)).hom.toAlgebra
  have := charZero_stage f
  have : CharZero (model f).functionField := charZero_of_injective_algebraMap
    (algebraMap F (model f).functionField).injective
  obtain ⟨hi,t,ht,hp,_⟩ := one_bad (n:=k+3) a ha m bad
  exact no_slice _ (slice_obstruction _ (anisotropic_coeff_ne_zero _ hi) (fun h => hp (h t ht)))

theorem onto_path {f : K₀ →+* F} {g : F →+* E} {ds : List ℕ} (p : ChartPath F E g ds)
    (bound : ∀ d ∈ ds, 11 ≤ d) (m : ℤ) : Onto f g m := by
  induction p with
  | nil => exact onto_id _ m
  | @cons K L _ _ k a ha hn v ds rest ih =>
    have base : 8 ≤ k := by have := bound (k+3) (by simp); omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' base
    exact (onto_large f (k:=n) a ha m).trans
      (ih (fun i hi => bound i (List.mem_cons_of_mem _ hi)))

#print axioms onto_path
#print axioms onto_large
#print axioms onto_reached
#check onto_sixteen
#print axioms affine_two_resolved
#print axioms affine_two_slice
#print axioms no_slice
#print axioms onto_sixteen
end H4.Tower
end
