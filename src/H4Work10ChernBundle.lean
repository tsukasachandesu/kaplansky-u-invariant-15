import H4Work10ChernField
import H4Work10ChernSix
import H4Work06ToddFlag

/-! # 階数六の射影束上で Chern 作用の体拡大を証明する
移送元では EulerSix、移送先では既存の射影束関係を使う。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM (Source Line QuasiProjective source_noetherian Z)
open H4.LM.BaseChange H4.Work.T06
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

variable {K L : Type} [Field K] [Field L] [CharZero K] [Infinite L]
    {P T : Scheme.{0}} [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian T]
    {p : P ⟶ Spec (.of K)} [LocallyOfFiniteType p] [QuasiCompact p]
    {t : T ⟶ Spec (.of L)} [LocallyOfFiniteType t]
    {d : T ⟶ P} {f : K →+* L} (pb : IsPullback d t p (Spec.map (CommRingCat.ofHom f)))

omit [Infinite L] in
/-- 基本類は拡大後の全体が整なら重複度一。全ファイバーの既約性は使わない。 -/
theorem field_unit [IsIntegral P] [IsIntegral T] (m : ℤ) :
    onChow d m (principal_of_field pb m) (prime m (genericPoint P)) =
      prime m (genericPoint T) := by
  change cl m (pullCycle d (Finsupp.single (genericPoint P) 1)) = _
  have ge : IsGenericPoint (genericPoint T) (d ⁻¹' closure {genericPoint P}) := by
    rw [(genericPoint_spec P).def,Set.preimage_univ]
    exact genericPoint_spec T
  rw [pull_single,Flag.components_of_generic ge,one_zsmul]
  rfl

theorem field_line (a : QuasiProjective p) (b : QuasiProjective t)
    (h : Line P) (m : ℤ) (z : CH P m) :
    onChow d m (principal_of_field pb m) (first h a m z) =
      first (h.pull d) b m (onChow d m (principal_of_field pb m) z) := by
  have eq : first (h.pull d) b m = T04.first ((frames h).pull d) m b := by
    apply ext_prime
    intro x
    unfold T06.first
    rw [T04.first_prime,T04.first_prime]
    refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
    intro x y hx
    rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.pull_ratio,ratio,ratio]
    exact congrArg Units.val (map_div (Units.map (d.stalkMap x).hom.toMonoidHom)
      (h.frame (d x) (d x)) (h.frame (d y) (d x)))
  rw [eq]
  exact field_first pb a b (frames h) m z

variable (A : Source p) (B : Source t) [Smooth A.f] [Smooth B.f]
    [GeometricallyIntegral A.f] [GeometricallyIntegral B.f]
    {u : B.Y ⟶ A.Y} (sq : IsPullback u B.f A.f d) (h : Line A.Y)

include sq in
theorem field_chern {U : Op P} {V : Op T} {s : CH B.Y 0 →+ CH T 0}
    (src : EulerSix A h U)
    (tgt : ProjectiveRelation V (pullB B 0) s (c₁ B 0 (h.pull u))) :
    ∀ i x, onChow d 0 (principal_of_field pb 0) (quotientChern U i x) =
      quotientChern V i (onChow d 0 (principal_of_field pb 0) x) := by
  have := source_noetherian p A
  have := source_noetherian t B
  have outer := sq.paste_vert pb
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field f).1.2
  have : Flat u := MorphismProperty.of_isPullback sq.flip inferInstance
  let R := onChow u 0 (principal_of_field outer 0)
  refine chern_of_six _ R (l:=pullB A 0) (a:=c₁ A 0 h) src tgt ?_ ?_
  · intro x
    obtain ⟨z,rfl⟩ := cl_surj 0 x
    exact congrArg (cl 0) (pull_square u A.f B.f d sq.w z)
  · exact fun z => field_line outer A.qp B.qp h 0 z

#print axioms field_unit
#print axioms field_chern
end H4.Work.T10.Family
end
