import H4Work06ToddCut
import H4Work06ToddDifferential
import ResolutionCharZero.Derivations.SmoothDerivBaseChange
import ResolutionCharZero.Derivations.SheafOrderDrop

/-!
# 滑らかな零因子上の接完全列と法束

`ResolutionCharZero` の基礎体から茎への写像を使う。局所方程式の微分による
商写像は、切断の枠を替えたときに制限束の座標変換を満たす。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open Hironaka KaehlerDifferential

theorem stalk_comp {X Y : Scheme.{0}} (i : Y ⟶ X) (q : X ⟶ Spec (.of k)) (x : Y) :
    (i.stalkMap x).hom.comp (stalkAlgebraMap k q (i x)) = stalkAlgebraMap k (i ≫ q) x := by
  ext a
  rw [RingHom.comp_apply,← germ_sectionsAlgebraMap_apply k q ⊤ (i x) trivial]
  change i.stalkMap x (X.presheaf.germ ⊤ (i x) trivial _) = _
  rw [i.germ_stalkMap_apply, i.app_eq_appLE]
  exact (congrArg (Y.presheaf.germ (i ⁻¹ᵁ ⊤) x trivial).hom
    (sectionsAlgebraMap_appLE_apply k q i ⊤ _ le_rfl a)).trans
    (germ_sectionsAlgebraMap_apply k (i ≫ q) (i ⁻¹ᵁ ⊤) x trivial a)

variable (c : Component p W)

/-- 成分上の基礎体の作用を W 上の作用と比較する。 -/
theorem stalk_tower (x : c.D.Y) :
    letI := stalkAlgebra k (W.f ≫ p) (c.i x)
    letI := stalkAlgebra k (c.D.f ≫ p) x
    letI := (c.i.stalkMap x).hom.toAlgebra
    IsScalarTower k (LocalRing (c.i x)) (LocalRing x) := by
  let _ := stalkAlgebra k (W.f ≫ p) (c.i x)
  let _ := stalkAlgebra k (c.D.f ≫ p) x
  let _ := (c.i.stalkMap x).hom.toAlgebra
  have e := stalk_comp c.i (W.f ≫ p) x
  rw [← Category.assoc,c.overBase] at e
  exact IsScalarTower.of_algebraMap_eq' e.symm

/-- 法方向への写像を局所方程式で書いた接完全列と、その座標変換。 -/
def Normal (l : Line W.Y) (c : Component p W) : Prop :=
  ∃ t : (frames l).Section, ∀ x : c.D.Y,
    letI := stalkAlgebra k (W.f ≫ p) (c.i x)
    letI := stalkAlgebra k (c.D.f ≫ p) x
    letI := (c.i.stalkMap x).hom.toAlgebra
    letI := stalk_tower c x
    let q := mapBaseChange k (LocalRing (c.i x)) (LocalRing x)
    let d := fun (j : c.D.Y) (hj : c.i x ∈ l.chart (c.i j)) =>
      df k (LocalRing x) (W.Y.presheaf.germ (l.chart (c.i j)) (c.i x) hj (t.coord (c.i j)))
    let V := Module.Dual (LocalRing x) (Forms k (LocalRing (c.i x)) (LocalRing x))
    (∀ j hj, Function.Injective q.dualMap ∧
      Function.Exact q.dualMap (fun v : V => v (d j hj)) ∧
      Function.Surjective (fun v : V => v (d j hj))) ∧
    ∀ j r hj hr (v : V), v (d j hj) =
      ((l.pull c.i).frame r x / (l.pull c.i).frame j x).val * v (d r hr)

theorem normal {s : H4.LM.Bertini.Values W.Y} (hs : l.IsSection s)
    (hu : IsUnit (s (genericPoint W.Y)))
    (ker : ∀ x, RingHom.ker (c.i.stalkMap x).hom = Ideal.span {s (c.i x)}) :
    Normal l c := by
  obtain ⟨t,ht⟩ := coordinates l hs
  refine ⟨t,fun x => ?_⟩
  let _ := stalkAlgebra k (W.f ≫ p) (c.i x)
  let _ := stalkAlgebra k (c.D.f ≫ p) x
  let _ := (c.i.stalkMap x).hom.toAlgebra
  have := stalk_tower c x
  have := formallySmooth_stalk k (W.f ≫ p) (c.i x)
  have := formallySmooth_stalk k (c.D.f ≫ p) x
  have := c.closed
  let f (j : c.D.Y) (hj : c.i x ∈ l.chart (c.i j)) : LocalRing (c.i x) :=
    W.Y.presheaf.germ (l.chart (c.i j)) (c.i x) hj (t.coord (c.i j))
  have eq (j) (hj) : RingHom.ker (c.i.stalkMap x).hom = Ideal.span {f j hj} := by
    rw [ker,show f j hj = _ from ht (c.i j) (c.i x) hj,
      Ideal.span_singleton_mul_right_unit (Units.isUnit _)]
  constructor
  · intro j hj
    have ne : s (c.i x) ≠ 0 := by
      have u := T04.Moving.unit_germ hs (genericPoint_specializes (c.i x)) hu
      exact fun e => u.ne_zero (by rw [e,map_zero])
    have nf : f j hj ≠ 0 := by
      rw [show f j hj = _ from ht (c.i j) (c.i x) hj]
      exact mul_ne_zero ne (Units.ne_zero _)
    exact tangent k (B:=LocalRing x) (A:=LocalRing (c.i x)) (c.i.stalkMap_surjective x)
      (eq j hj) nf
  · intro j r hj hr v
    let u := l.frame (c.i r) (c.i x) / l.frame (c.i j) (c.i x)
    have rel : f j hj = f r hr * u.val := by
      rw [show f j hj = _ from ht _ _ hj,show f r hr = _ from ht _ _ hr]
      simp only [u,div_eq_mul_inv,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]
    have zero : algebraMap (LocalRing (c.i x)) (LocalRing x) (f r hr) = 0 := by
      apply RingHom.mem_ker.mp
      rw [show RingHom.ker (algebraMap (LocalRing (c.i x)) (LocalRing x)) = _ from eq r hr]
      exact Ideal.mem_span_singleton_self _
    have tr : ((l.pull c.i).frame r x / (l.pull c.i).frame j x).val =
        algebraMap (LocalRing (c.i x)) (LocalRing x) u.val :=
      congrArg Units.val (map_div (Units.map (c.i.stalkMap x).hom.toMonoidHom)
        (l.frame (c.i r) (c.i x)) (l.frame (c.i j) (c.i x))).symm
    change v (df k (LocalRing x) (f j hj)) = _ * v (df k (LocalRing x) (f r hr))
    rw [rel,df_mul k zero,map_smul,tr,smul_eq_mul]

/-- 同じ成分列に対する整数切断公式と法方向の同定。 -/
theorem smooth_cut [Infinite k] (m : ℤ) (h : Cut p W l ds) :
    ∃ cs : List (Component p W), ds = cs.map (fun c => ⟨c.D,Line.pull c.i⟩) ∧
      c₁ W m l (prime m (genericPoint W.Y)) = (cs.map fun c => prime m (point c)).sum ∧
      ∀ c ∈ cs, Normal l c := by
  have := source_noetherian p W
  obtain ⟨s,cs,hs,hu,hd,supp,ker,rfl⟩ := h
  refine ⟨cs,rfl,?_,fun c hc => normal c hs hu (ker c hc)⟩
  rw [section_class m hs hu,cut_cycle hs hu hd supp ker,AddMonoidHom.map_list_sum,List.map_map]
  rfl

#check @smooth_cut
#print axioms smooth_cut
end H4.Work.T06
end
