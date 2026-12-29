import H4D5
import H4D5Frames

/-! # D5　滑らかな基底上の補正生成元の体拡大
二つの射影化を各体上で独立に選んでよい。引き戻しの正方形と第一 Chern 作用の
一致は、商直線を表現するという性質から従う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open Kap15.H4Coordinates.Cuts.Pencil
open H4.Work.T10 H4.Stacks433.Cotangent
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Generic.IncidenceChart H4.Work.T06
namespace H4.Stacks433.D5
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

section
variable {W X V : Scheme.{0}} {K L : Type} [Field K] [Field L] [CharZero K] [Infinite L]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian V]
    {q : X ⟶ Spec (.of K)} {π : W ⟶ Spec (.of L)} {d : W ⟶ X} {u : K →+* L}
    [LocallyOfFiniteType q] [QuasiCompact q] [LocallyOfFiniteType π]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (i : V ⟶ W) [IsOpenImmersion i] [IsClosedImmersion i]

variable {v : V ⟶ Spec (.of L)} [LocallyOfFiniteType v]
include pb in
theorem chern_compare {P Q : Scheme.{0}} [IsIntegral P] [IsIntegral Q]
    {s : P ⟶ Spec (.of K)} {t : Q ⟶ Spec (.of L)} {f : X ⟶ P} {e : V ⟶ Q}
    (a : Projectivization s q f) (b : Projectivization t v e)
    (ma : PrincipalNorm a.space.f) (mb : PrincipalNorm b.space.f)
    (dim : Order.height (genericPoint Q) = Order.height (genericPoint P))
    {l : Q ⟶ P} (C : Comparison a b l (i ≫ₛ d)) (n : ℕ) (x : CH X 8) :
    onChow _ 8 (leaf_principal pb i 8) (chernT a ma n x) =
      chernT b mb n (onChow _ 8 (leaf_principal pb i 8) x) := by
  apply Todd.virtual_natural
  · intro j z
    exact map_zero _
  · intro j z
    have := source_noetherian v b.space
    obtain ⟨h⟩ := C.change
    have eq : c₁ b.space 8 b.hyperplane = c₁ b.space 8 (a.hyperplane.pull C.r) := by
      apply ext_prime
      intro y
      unfold c₁ Work.T06.first
      rw [Work.T04.first_prime,Work.T04.first_prime]
      exact (Frames.firstPrime_invariant _ h 8 y).symm
    unfold segreT
    rw [dim]
    refine (leaf_moment pb i a.space b.space C.square ma mb a.hyperplane _ _).trans ?_
    unfold moment
    rw [eq]

end

section
open H4.Work.T17
variable {W X V : Scheme.{0}} {K L : Type} [Field K] [Field L] [CharZero K] [Infinite L]
    [IsIntegral X] [IsIntegral V] [AlgebraicGeometry.IsNoetherian V]
    {q : X ⟶ Spec (.of K)} {π : V ⟶ Spec (.of L)} {d : V ⟶ X} {u : K →+* L}
    [Smooth q] [QuasiCompact q] [LocallyOfFiniteType π]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (A : Source q) {g : W ⟶ V} {r : W ⟶ A.Y} (sq : IsPullback r g A.f d)
    (M : Models q) (N : ∀ a : Source q, ProjectionNorm (a.f ≫ₛ q))
    (M' : Models π) (N' : ∀ b : Source π, ProjectionNorm (b.f ≫ₛ π))
include pb sq

theorem smooth_source_mem
    (D : ProjectionNorm q) (E : ProjectionNorm π)
    (hd : OnPrincipal d 8) :
    restrictAll (onChow d 8 hd) ((corrected ((tangentData M N).data D).terms).gen A) ∈
      (corrected ((tangentData M' N').data E).terms).M (H4.LM.Corrected.codim A) := by
  have outer := sq.paste_vert pb
  have : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have : AlgebraicGeometry.IsNoetherian W := Hironaka.isNoetherian_of_locallyOfFiniteType g
  have := source_noetherian q A
  refine source_mem pb A sq _ _ hd (Family.principal_of_field outer 8) ?_
  intro B i ho hc he n z
  have := source_noetherian π B
  have e : maximalIn Set.univ (i (genericPoint B.Y)) := by
    refine ⟨trivial,fun w _ h => ?_⟩
    obtain ⟨y,b,rfl⟩ := Flat.generalizingMap i h
    exact congrArg i (Specializes.antisymm b (genericPoint_specializes y)).eq
  have d1 := component_height outer _ e
  rw [closed_height] at d1
  have d2 := component_height pb (genericPoint V) ⟨trivial,fun w _ b =>
    (Specializes.antisymm b (genericPoint_specializes w)).eq⟩
  have hπ : i ≫ₛ g ≫ₛ π = B.f ≫ₛ π := by rw [← Category.assoc,he]
  have base : (i ≫ₛ r) ≫ₛ (A.f ≫ₛ q) = (B.f ≫ₛ π) ≫ₛ Spec.map (CommRingCat.ofHom u) := by
    rw [Category.assoc,outer.w,← Category.assoc,hπ]
  obtain ⟨s⟩ := compare_models (M A).1 (M' B).1 base
    (j:=i ≫ₛ r) (by rw [Category.id_comp,Category.comp_id]) (matched_open outer i hπ)
  have comm : B.f ≫ₛ d = (i ≫ₛ r) ≫ₛ A.f := by
    rw [Category.assoc,sq.w,← Category.assoc,he]
  obtain ⟨t⟩ := compare_models (M A).2 (M' B).2 pb.w comm (matched pb)
  rw [leaf_eq outer,leaf_eq outer]
  exact Todd.virtual_natural _ _ _ _ _
    (chern_compare outer i (M A).1 (M' B).1 ((N A).source _) ((N' B).source _) d1 s)
    (chern_compare outer i (M A).2 (M' B).2 ((N A).source _) ((N' B).source _) d2 t) n z

end

open Kap15 H4.Generic H4.Generic.Cycles.Diagonal Kap15.H4Coordinates
open H4.Work.T10.Family H4.Stacks433.A3
attribute [local instance] H4.Work.T10.Family.noethStage
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F} {g : F →+* E}
    {Y : Scheme.{0}} {q : Y ⟶ Spec (.of E)}
    (e : Y ≅ model (g.comp f)) (he : e.hom ≫ₛ proj (g.comp f) = q)

variable [CharZero F] [CharZero E] [IsIntegral (model f)] [IsIntegral Y]
    [LocallyOfFiniteType q] [QuasiCompact q] [AlgebraicGeometry.IsNoetherian Y]
    (M : Models (proj f)) (N : Models q)

include he in
theorem source_of_models (A : Source (proj f)) :
    restrictAll (CommonField.change e) ((corrected (chernData M).terms).gen A) ∈
      (corrected (chernData N).terms).M (Corrected.codim A) := by
  have pb := square e he
  have hd := principal_of_field pb 8
  rw [change_eq e hd]
  have : Smooth (proj f) := inferInstanceAs (Smooth (pullback.fst (toBase f) Gr.groundMap))
  exact smooth_source_mem pb A (IsPullback.of_hasPullback A.f (base e))
    M projections N projections (Work.T03.projection_norm _) (Work.T03.projection_norm _) hd

/- D5 の src。余次元にかかわらず成立し、各成分上の OverLeaf を仮定しない。 -/
include he in
theorem src_of_models :
    ∀ a : Source (proj f), Corrected.codim a = 2 ∨ Corrected.codim a = 5 ∨ Corrected.codim a = 8 →
    restrictAll (CommonField.change e) ((corrected (chernData M).terms).gen a) ∈
      (corrected (chernData N).terms).M (Corrected.codim a) :=
  fun a _ => source_of_models e he M N a

#print axioms chern_compare
#print axioms smooth_source_mem
#print axioms src_of_models
end H4.Stacks433.D5
end
