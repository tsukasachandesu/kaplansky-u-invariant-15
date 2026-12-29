import H4Work04Chern
import H4Moving
import H4NormalSection

/-! # LM の直線束と整数 Chow 群の局所枠の比較 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Scheme.{0}}

private theorem glue (U : X.Opens) (f : ∀ x : X, LocalRing x)
    (h : ∀ x ∈ U, H4.LM.GermAt x f) :
    ∃ a : Γ(X,U), ∀ x (hx : x ∈ U), X.presheaf.germ U x hx a = f x := by
  choose V hv s hs using fun x : U => h x.val x.property
  let W (x : U) := V x ⊓ U
  let t (x : U) : Γ(X,W x) := X.presheaf.map (homOfLE (inf_le_left : W x ≤ V x)).op (s x)
  have ht (x : U) (z : X) (hz : z ∈ W x) : X.presheaf.germ _ z hz (t x) = f z := by
    unfold t
    rw [TopCat.Presheaf.germ_res_apply,hs]
  have cover : U ≤ iSup W := by
    intro z hz
    exact (le_iSup W (⟨z,hz⟩ : U)) (show z ∈ W ⟨z,hz⟩ from ⟨hv _,hz⟩)
  have comp : TopCat.Presheaf.IsCompatible X.presheaf W t := by
    intro i j
    apply TopCat.Presheaf.section_ext X.sheaf
    intro z hz
    exact ((X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLELeft (W i) (W j))
      z hz (t i)).trans (ht i z hz.1)).trans
      ((X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLERight (W i) (W j))
        z hz (t j)).trans (ht j z hz.2)).symm
  obtain ⟨a,ha,_⟩ := X.sheaf.existsUnique_gluing' W U
    (fun _ => homOfLE inf_le_right) cover t comp
  refine ⟨a,fun z hz => ?_⟩
  let x : U := ⟨z,hz⟩
  have hm : z ∈ W x := ⟨hv x,hz⟩
  erw [← X.presheaf.germ_res_apply (homOfLE (inf_le_right : W x ≤ U)) z hm a,ha x,ht]

private theorem glueUnit (U : X.Opens) (f : H4.LM.Frames X)
    (h : ∀ x ∈ U, H4.LM.RegularUnit x f) :
    ∃ a : Γ(X,U)ˣ, ∀ x (hx : x ∈ U), X.presheaf.germ U x hx a.val = (f x).val := by
  obtain ⟨a,ha⟩ := glue U _ (fun x hx => (h x hx).1)
  obtain ⟨b,hb⟩ := glue U _ (fun x hx => (h x hx).2)
  have e : a * b = 1 := by
    apply TopCat.Presheaf.section_ext X.sheaf
    intro z hz
    erw [map_mul,ha,hb,Units.mul_inv,map_one]
  exact ⟨⟨a,b,e,(mul_comm b a).trans e⟩,ha⟩

variable (l : Line X)

private theorem transition (i j : X) :
    ∃ a : Γ(X,l.chart i ⊓ l.chart j)ˣ, ∀ z (hz : z ∈ l.chart i ⊓ l.chart j),
      X.presheaf.germ _ z hz a.val = (l.frame j z / l.frame i z).val :=
  glueUnit _ (l.frame j / l.frame i) (fun z hz => l.regular j i z hz.2 hz.1)

/-- 基底の変換と切断の座標変換は逆向き。 -/
def frames : Frames X where
  U := l.chart
  mem := l.mem
  transition i j := (transition l i j).choose
  cocycle i j k z hi hj hk := by
    rw [(transition l i j).choose_spec,(transition l j k).choose_spec,
      (transition l i k).choose_spec,← Units.val_mul,mul_comm,div_mul_div_cancel]

theorem ratio {x y : X} (h : x ⤳ y) :
    (frames l).ratioGerm h = (l.frame x x / l.frame y x).val :=
  (transition l y x).choose_spec _ _

/-- 局所的に正則な切断の方程式を各自明化の全域に貼り合わせる。 -/
theorem coordinates {s : H4.LM.Bertini.Values X} (hs : l.IsSection s) :
    ∃ t : (frames l).Section, ∀ i z (hz : z ∈ l.chart i),
      X.presheaf.germ _ z hz (t.coord i) = s z * ((l.frame i z)⁻¹).val := by
  have loc (i z : X) (hz : z ∈ l.chart i) :
      H4.LM.GermAt z (fun w => s w * ((l.frame i w)⁻¹).val) := by
    have e := (hs z).mul (l.regular z i z (l.mem z) hz).1
    simpa only [Pi.div_apply,div_eq_mul_inv,Units.val_mul,mul_assoc,
      Units.inv_mul_cancel_left] using e
  choose a ha using fun i => glue (l.chart i) _ (loc i)
  refine ⟨⟨a,?_⟩,ha⟩
  intro i j z hi hj
  change X.presheaf.germ (l.chart i) z hi (a i) =
    X.presheaf.germ _ z (show z ∈ l.chart i ⊓ l.chart j from ⟨hi,hj⟩)
      (transition l i j).choose.val * X.presheaf.germ (l.chart j) z hj (a j)
  rw [ha,ha,(transition l i j).choose_spec,mul_left_comm,← Units.val_mul,
    div_eq_mul_inv,mul_comm (l.frame j z),mul_assoc, mul_inv_cancel, mul_one]

variable {k : Type} [Field k] [Infinite k] [AlgebraicGeometry.IsNoetherian X]
  {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (qp : QuasiProjective p) (m : ℤ)

def first := T04.first (frames l) m qp

theorem first_tensor (b : Line X) :
    first (l.tensor b) qp m = first l qp m + first b qp m := by
  unfold first
  rw [← T04.first_tensor]
  apply ext_prime
  intro x
  rw [T04.first_prime,T04.first_prime]
  refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
  intro x y h
  rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.tensor_ratio,ratio,ratio,ratio]
  simp only [Line.tensor,Pi.mul_apply,mul_div_mul_comm,Units.val_mul]

theorem first_closed [AlgebraicGeometry.IsNoetherian Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (q : QuasiProjective (i ≫ p)) (z : CH Y m) :
    closedPush i m (first (l.pull i) q m z) = first l qp m (closedPush i m z) := by
  have eq : first (l.pull i) q m = T04.first ((frames l).pull i) m q := by
    apply ext_prime
    intro x
    unfold first
    rw [T04.first_prime,T04.first_prime]
    refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
    intro x y h
    rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.pull_ratio,ratio,ratio]
    exact congrArg Units.val (map_div (Units.map (i.stalkMap x).hom.toMonoidHom)
      (l.frame (i x) (i x)) (l.frame (i y) (i x)))
  rw [eq]
  exact T04.first_closedPush qp (frames l) m i q z

#print axioms coordinates
#print axioms first_closed
#print axioms first_tensor
end H4.Work.T06
end
