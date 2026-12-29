import H4StacksChow

/-! # 体上の Stacks の次元と H4 の高さ

H4 で証明した被覆関係の高さ公式で、体上局所有限型のスキームに対する
鎖条件を確認する。基礎体上での次元関数は Stacks の FieldSituation と同じ零関数。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow TopologicalSpace
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
open H4.Stacks433
namespace H4.Stacks433.A3
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y : Scheme.{0}}

open IrreducibleClosedsCodim

theorem catenary (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    IsCatenarySpace X := by
  let e : IrreducibleCloseds X ≃o X := irreducibleSetEquivPoints
  let d (A : IrreducibleCloseds X) := (Order.height (e A)).toNat
  have fin (x : X) : Order.height x ≠ ⊤ := by
    rw [ResidueHeight.tr_point p]
    simp
  have step {A B : IrreducibleCloseds X} (h : A < B) : d A + 1 ≤ d B := by
    have a := Order.height_add_one_le (e.strictMono h)
    exact_mod_cast (show (d A : ℕ∞) + 1 ≤ (d B : ℕ∞) by
      simpa only [d,ENat.natCast_toNat (fin _)] using a)
  have cov {A B : IrreducibleCloseds X} (h : A ⋖ B) : d A + 1 = d B := by
    have a := Work.T03.step_at p _ _ ((apply_covBy_apply_iff e).mpr h)
    exact_mod_cast (show (d A : ℕ∞) + 1 = (d B : ℕ∞) by
      simpa only [d,ENat.natCast_toNat (fin _)] using a)
  intro Y Z _
  have upper : topCodim Y Z ≤ ((d Z - d Y : ℕ) : ℕ∞) := by
    apply topCodim_le_iff.mpr
    rintro s rfl rfl
    have h (i : Fin (s.length+1)) : d s.head + i.val ≤ d (s i) := by
      induction i using Fin.induction with
      | zero => exact le_rfl
      | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (step (s.step i)))
    exact_mod_cast Nat.le_sub_of_add_le' (h (Fin.last _))
  refine ⟨ne_top_of_le_ne_top (by simp) upper,?_⟩
  rintro s ⟨rfl,rfl,hs⟩
  refine le_antisymm (length_le_topCodim _ _ s rfl rfl) (upper.trans ?_)
  have h (i : Fin (s.length+1)) : d s.head + i.val = d (s i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (congrArg Nat.succ ih).trans (cov (hs i))
  have hh : d s.head + s.length = d s.last := h (Fin.last _)
  rw [← hh,Nat.add_sub_cancel_left]

abbrev fieldBase (k : Type) [Field k] : ChowSituation.{0} where
  S := Spec (.of k)
  isUniversallyCatenary := fun _ p _ => catenary p
  dimensionFunction := {
    toFun := fun _ => 0
    strictAnti_specializes := fun _ _ _ ne => (ne (Subsingleton.elim _ _)).elim
    step_immediate := fun _ _ h => (h.2.1 (Subsingleton.elim _ _)).elim }

private theorem residue_base (y : Spec (.of k)) :
    fieldDegree (Spec.preimage ((Spec (.of k)).fromSpecResidueField y)).hom = 1 := by
  let S := Spec (.of k)
  obtain ⟨⟨x,i⟩,hi⟩ := (Scheme.SpecToEquivOfField k S).symm.surjective (𝟙 S)
  change Spec.map i ≫ₘ S.fromSpecResidueField x = 𝟙 S at hi
  rw [Subsingleton.elim y x]
  let j := Spec.preimage (S.fromSpecResidueField x)
  have e : i ≫ₘ j = 𝟙 _ := by
    rw [← Spec.map_inj,Spec.map_comp,Spec.map_preimage,Spec.map_id]
    exact (cancel_mono (S.fromSpecResidueField x)).mp (by rw [Category.assoc,hi,
      Category.comp_id,Category.id_comp])
  exact fieldDegree_one_of_surjective j.hom fun z => ⟨i z,congrArg (fun f => f.hom z) e⟩

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

abbrev dim (x : X) := relativeDimension (fieldBase k).dimensionFunction p x
abbrev group (d : ℤ) := chowGroup (fieldBase k) p d

theorem dim_height (x : X) : dim p x = ((Order.height x).toNat : ℤ) := by
  rw [ResidueHeight.tr_point p,ENat.toNat_natCast]
  let S := Spec (.of k)
  let f := Spec.preimage (S.fromSpecResidueField (p x))
  let g := p.residueFieldMap x
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ₘ g).hom.toAlgebra
  have : IsScalarTower k (S.residueField (p x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite k (S.residueField (p x)) :=
    Module.finite_of_finrank_pos (show 0 < fieldDegree f.hom from by unfold f; rw [residue_base]; decide)
  have eq := trdeg_add_eq k (S.residueField (p x)) (A := X.residueField x)
  rw [trdeg_eq_zero (R:=k) (A:=S.residueField (p x)),zero_add] at eq
  unfold dim relativeDimension ResidueHeight.tr
  rw [← p.SpecMap_residueFieldMap_fromSpecResidueField,Spec.preimage_comp,Spec.preimage_map]
  exact (zero_add _).trans (congrArg (fun a : Cardinal => (a.toNat : ℤ)) eq)

theorem dim_step {x y : X} (h : y ⋖ x) : dim p x = dim p y + 1 := by
  rw [dim_height,dim_height,← Work.T03.step_at p x y h,ResidueHeight.tr_point p y,
    ← ENat.natCast_one,← ENat.natCast_add,ENat.toNat_natCast,ENat.toNat_natCast,Nat.cast_add,Nat.cast_one]

#print axioms fieldBase
#print axioms dim_step
end H4.Stacks433.A3
end
