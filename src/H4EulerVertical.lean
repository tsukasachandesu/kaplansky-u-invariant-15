import H4EulerFrame
import H4EulerCenter

/-! # 垂直接空間の射影化と第一のグラフ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 商直線の座標部分空間

定数成分と底の微分成分をゼロにし、残る成分だけで垂直方向をパラメータ化する。
-/
section
open Homogeneous H4.LM.Bertini
namespace Rows
variable {T Z : Scheme.{0}} {m n : ℕ}

def pad (m : ℕ) (v : Family T n) : Family T (m+(n+1)) :=
  Fin.cons 0 (Fin.append (fun _ : Fin m => 0) v)

def tail (m : ℕ) (v : Family T (m+(n+1))) : Family T n :=
  fun i => v (Fin.natAdd m i).succ

theorem pad_zero (m : ℕ) (v : Family T n) : pad m v 0 = 0 := rfl

theorem pad_left (m : ℕ) (v : Family T n) (i : Fin m) : pad m v (Fin.castAdd (n+1) i).succ = 0 := by
  rw [pad,Fin.cons_succ,Fin.append_left]

theorem pad_right (m : ℕ) (v : Family T n) (i : Fin (n+1)) :
    pad m v (Fin.natAdd m i).succ = v i := by
  rw [pad,Fin.cons_succ,Fin.append_right]

theorem of_pad {v : Family T (m+(n+1))} (v₀ : v 0 = 0)
    (vh : ∀ i : Fin m, v (Fin.castAdd (n+1) i).succ = 0) :
    pad m (tail m v) = v := by
  funext j
  cases j using Fin.cases with
  | zero => rw [pad_zero,v₀]
  | succ j =>
    cases j using Fin.addCases with
    | left i => rw [pad_left,vh]
    | right i => rw [pad_right,tail]

theorem pad_regular {L : Line T} {v : Family T n} (e : ∀ j, L.IsSection (v j)) (m : ℕ) :
    ∀ i, L.IsSection (pad m v i) := by
  have zero : L.IsSection 0 := by
    intro y
    exact ⟨⊤,trivial,0,fun z _ => by simp⟩
  intro i
  cases i using Fin.cases with
  | zero => exact zero
  | succ j =>
    cases j using Fin.addCases with
    | left i => rw [pad_left]; exact zero
    | right i => rw [pad_right]; exact e i

theorem pad_spans {v : Family T n} (h : Spans v) (m : ℕ) : Spans (pad m v) := by
  intro t
  obtain ⟨i,hi⟩ := h t
  exact ⟨(Fin.natAdd m i).succ,by rw [pad_right]; exact hi⟩

theorem tail_spans {v : Family T (m+(n+1))} (e : pad m (tail m v) = v) (h : Spans v) :
    Spans (tail m v) := by
  intro t
  obtain ⟨i,hi⟩ := h t
  rw [← e] at hi
  cases i using Fin.cases with
  | zero => simp [pad_zero] at hi
  | succ j =>
    cases j using Fin.addCases with
    | left i => simp [pad_left] at hi
    | right i => rw [pad_right] at hi; exact ⟨i,hi⟩

theorem pad_same {v w : Family T n} (m : ℕ) (e : Same v w) : Same (pad m v) (pad m w) := by
  intro t
  obtain ⟨c,hc⟩ := e t
  refine ⟨c,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => simp [pad_zero]
  | succ j =>
    cases j using Fin.addCases with
    | left i => simp [pad_left]
    | right i => rw [pad_right,pad_right,hc]

theorem cancel_pad {v w : Family T n} (e : Same (pad m v) (pad m w)) : Same v w := by
  intro t
  obtain ⟨c,hc⟩ := e t
  refine ⟨c,fun i => ?_⟩
  simpa only [pad_right] using hc (Fin.natAdd m i).succ

theorem read_pad (f : Z ⟶ T) (m : ℕ) (v : Family T n) :
    Homogeneous.read f (pad m v) = pad m (Homogeneous.read f v) := by
  funext j z
  cases j using Fin.cases with
  | zero => simp [Homogeneous.read,pad_zero]
  | succ j =>
    cases j using Fin.addCases with
    | left i => simp [Homogeneous.read,pad_left]
    | right i => simp [Homogeneous.read,pad_right]

variable {k K : Type} [Field k] [Field K] {Y : Scheme.{0}} {p : Y ⟶ Spec (.of k)}
    {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    (D : Projectivization p q₀ ι) (F : Cotangent.Frame p (m+(n+1)))
    (g : Spec (.of K) ⟶ T₀) (a : ∀ s, ι (g s) ∈ F.V)

include a in
theorem embed :
    ∃ u : projectiveSpace K n ⟶ D.space.Y,
      (u ≫ₘ D.space.f) = projectiveMap K n ≫ₘ g ∧
      Same (pad m (std (𝟙 (projectiveSpace K n)))) (Homogeneous.read u (F.entries D.quotient)) := by
  obtain ⟨u,h,_⟩ := F.universal D (projectiveMap K n ≫ₘ g)
    (fun t => a (projectiveMap K n t))
    (pad_regular (std_regular (𝟙 (projectiveSpace K n))) m) (pad_spans (std_spans _) m)
  exact ⟨u,h⟩

variable {g} {u : projectiveSpace K n ⟶ D.space.Y}
    (base : (u ≫ₘ D.space.f) = projectiveMap K n ≫ₘ g)
    (eq : Same (pad m (std (𝟙 (projectiveSpace K n)))) (Homogeneous.read u (F.entries D.quotient)))

include eq in
theorem embed_read (v : T ⟶ projectiveSpace K n) :
    Same (pad m (std v)) (Homogeneous.read (v ≫ₘ u) (F.entries D.quotient)) := by
  have h := eq.base v
  rw [read_pad,std_read,Category.comp_id,← Homogeneous.read_comp] at h
  exact h

include base eq in
theorem mono [Mono g] : Mono u := by
  constructor
  intro T v w e
  apply Homogeneous.hom_ext
  · apply (cancel_mono g).mp
    rw [Category.assoc,Category.assoc,← base,← Category.assoc,e,Category.assoc]
  · have h := embed_read D F eq v
    rw [e] at h
    exact cancel_pad (h.trans (embed_read D F eq w).symm)

include base eq a in
theorem factor (t : T ⟶ D.space.Y) (v : T ⟶ Spec (.of K))
    (e : (t ≫ₘ D.space.f) = v ≫ₘ g)
    (z : Homogeneous.read t (F.entries D.quotient) 0 = 0)
    (h : ∀ i : Fin m, Homogeneous.read t (F.entries D.quotient) (Fin.castAdd (n+1) i).succ = 0) :
    ∃ b : T ⟶ projectiveSpace K n, (b ≫ₘ u) = t := by
  have mem (y : T) : (D.space.f ≫ₘ ι) (t y) ∈ F.V := by
    change ι ((t ≫ₘ D.space.f) y) ∈ F.V
    rw [e]
    exact a _
  let s := Homogeneous.read t (F.entries D.quotient)
  have reg := F.read_regular D.quotient t mem
  have spans := F.read_spans D.quotient t mem
  have ep : pad m (tail m s) = s := of_pad z h
  obtain ⟨b,⟨hb,same⟩,_⟩ := classify v
    (fun i => reg (Fin.natAdd m i).succ) (tail_spans ep spans)
  have w : Same s (Homogeneous.read (b ≫ₘ u) (F.entries D.quotient)) := by
    rw [← ep]
    exact (pad_same m same).trans (embed_read D F eq b)
  obtain ⟨c,_,un⟩ := F.universal D (v ≫ₘ g) (fun y => a (v y)) reg spans
  exact ⟨b,(un _ ⟨by rw [Category.assoc,base,← Category.assoc,hb],w⟩).trans
    (un t ⟨e,Same.refl _⟩).symm⟩

end Rows

end

/- ## ファイバー内の閉部分の一般点の高さ
-/
section
open ResidueHeight
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem tr_comp (f : Spec (.of L) ⟶ Spec (.of K)) (g : Spec (.of K) ⟶ Spec (.of k)) :
    tr (f ≫ₘ g) = tr g + tr f := by
  unfold tr
  rw [Spec.preimage_comp]
  let := (Spec.preimage g).hom.toAlgebra
  let := (Spec.preimage f).hom.toAlgebra
  let := (Spec.preimage g ≫ₘ Spec.preimage f).hom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (trdeg_add_eq k K (A := L)).symm

variable {X Y Z : Scheme.{0}}

theorem tr_point_finite (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : X) :
    tr (X.fromSpecResidueField x ≫ₘ p) < Cardinal.aleph0 := by
  obtain ⟨Z,i,hZ,hi,rfl⟩ := existsIntegralClosure x
  rw [← tr_map p i _ (by rw [residueDegree_one]; decide)]
  let t := Z.residue (genericPoint Z)
  have ht : fieldDegree t.hom = 1 := fieldDegree_one_of_surjective _ (Z.residue_surjective _)
  have eq : tr (Z.fromSpecResidueField (genericPoint Z) ≫ₘ i ≫ₘ p) =
      tr (eta Z ≫ₘ i ≫ₘ p) := by
    rw [Scheme.fromSpecResidueField,Category.assoc]
    exact tr_finite (K:=Z.functionField) (L:=Z.residueField (genericPoint Z))
      (eta Z ≫ₘ i ≫ₘ p) t (by rw [ht]; decide)
  rw [eq]
  exact (krullDim_trdeg (i ≫ₘ p)).2

theorem over_preimmersion (f : Y ⟶ X) [IsSeparated f] (x : X) (u : Z ⟶ Y) [Mono u]
    (q : Z ⟶ Spec (X.residueField x)) [IsProper q]
    (w : (u ≫ₘ f) = q ≫ₘ X.fromSpecResidueField x) : IsPreimmersion u := by
  let j := pullback.lift u q w
  let a := pullback.fst f (X.fromSpecResidueField x)
  let b := pullback.snd f (X.fromSpecResidueField x)
  have e : (j ≫ₘ a) = u := pullback.lift_fst ..
  have h : (j ≫ₘ b) = q := pullback.lift_snd ..
  have : IsProper (j ≫ₘ b) := by rw [h]; infer_instance
  have : IsClosedImmersion j :=
    (IsClosedImmersion.iff_isProper_and_mono j).2 ⟨IsProper.of_comp j b,mono_of_mono_fac e⟩
  rw [← e]
  infer_instance

theorem over_height (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : Y ⟶ X) [IsSeparated f] [LocallyOfFiniteType f] (x : X) (u : Z ⟶ Y) [Mono u]
    (q : Z ⟶ Spec (X.residueField x)) [IsProper q]
    (w : (u ≫ₘ f) = q ≫ₘ X.fromSpecResidueField x) (z : Z) :
    Order.height (u z) = Order.height x + Order.height z := by
  have := over_preimmersion f x u q w
  rw [tr_point (f ≫ₘ p),← tr_map (f ≫ₘ p) u z (by rw [residueDegree_one]; decide),
    ← Category.assoc u,w,Category.assoc,← Category.assoc,
    tr_comp,Cardinal.toNat_add (tr_point_finite p x) (tr_point_finite q z),
    Nat.cast_add,← tr_point,← tr_point]

theorem projective_height (K : Type) [Field K] (n : ℕ) :
    Order.height (genericPoint (projectiveSpace K n)) = n := by
  let x : Spec (.of K) := default
  have a : Fiber.Over (projectiveMap K n) x (𝟙 (projectiveSpace K n)) := by
    intro t
    exact ⟨fun _ => Subsingleton.elim _ _,fun _ => ⟨t,rfl⟩⟩
  have z : Order.height x = 0 :=
    Order.height_eq_zero.2 fun y _ => le_of_eq (Subsingleton.elim _ _)
  have h := Fiber.height (p:=𝟙 (Spec (.of K))) a (fun _ => rfl)
  rw [z,zero_add] at h
  exact h

end

/- ## 射影束の垂直接方向の幾何

底の関数の微分と定数成分が消える点を、垂直接空間の射影化に持ち上げる。
-/
section
open Cotangent Cotangent.ClosedLift
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    {D : Projectivization (f ≫ₘ p) q₀ ι}
    {A : Projectivization p q₀ (ι ≫ₘ f)} {m n : ℕ}

variable {l : Line Y}

theorem spec_field_unit {K : Type} [Field K] (t : Spec (.of K)) (a : LocalRing t) :
    IsUnit a ↔ a ≠ 0 := by
  revert a
  rw [Subsingleton.elim t (genericPoint _)]
  exact fun x : (Spec (.of K)).functionField => isUnit_iff_ne_zero

theorem read_zero_of_nonunit {Z : Scheme.{0}} {z : Z} (a : H4.LM.Bertini.Values Z)
    (h : ¬ IsUnit (a z)) : read (Z.fromSpecResidueField z) a = 0 := by
  funext t
  by_contra ht
  have e := (read_unit (Z.fromSpecResidueField z) a t).1 ((spec_field_unit _ _).2 ht)
  rw [Scheme.fromSpecResidueField_apply] at e
  exact h e

namespace Trivialization
variable {r : ℕ} (C : Trivialization p f l r) (i : Fin (r+1))

theorem left_value (j : Fin C.dim) (z : D.space.Y) (hz : ι (D.space.f z) ∈ C.W i) :
    (C.frame i).entries D.quotient (Fin.castAdd r j).succ z =
      horizontal f D (some ⟨C.U,C.coordinates.coord j⟩) z := by
  have h : f (ι (D.space.f z)) ∈ C.U := C.inside i hz
  rw [Cotangent.Frame.entry _ _ _ _ hz,horizontal,liftTest,
    Raw.eval (Raw.ofDirection D.quotient) _ z h]
  unfold evaluate
  rw [C.left i j]
  let := Hironaka.stalkAlgebra k (f ≫ₘ p) ((D.space.f ≫ₘ ι) z)
  let := ((D.space.f ≫ₘ ι).stalkMap z).hom.toAlgebra
  exact congrArg (fun a => D.quotient.d z (df k (LocalRing z) a))
    (Y.presheaf.germ_res_apply (homOfLE (C.inside i)) (ι (D.space.f z)) hz
      (f.app C.U (C.coordinates.coord j)))

theorem vertical_left (j : Fin C.dim) (z : D.space.Y) (hz : ι (D.space.f z) ∈ C.W i)
    (v : Vertical f D z) :
    ¬IsUnit ((C.frame i).entries D.quotient (Fin.castAdd r j).succ z) := by
  rw [C.left_value i j z hz]
  exact v _

theorem slope_unit (z : D.space.Y) (hz : ι (D.space.f z) ∈ C.W i) (v : Vertical f D z) :
    ∃ j : Fin r, IsUnit ((C.frame i).entries D.quotient (Fin.natAdd C.dim j).succ z) := by
  let t := D.space.Y.fromSpecResidueField z
  have a (w) : (D.space.f ≫ₘ ι) (t w) ∈ (C.frame i).V := by
    unfold t
    rw [Scheme.fromSpecResidueField_apply]
    exact hz
  obtain ⟨j,hj⟩ := (C.frame i).read_spans D.quotient t a default
  have u := (read_unit t ((C.frame i).entries D.quotient j) default).1 hj
  unfold t at u
  rw [Scheme.fromSpecResidueField_apply] at u
  cases j using Fin.cases with
  | zero => exact (v none u).elim
  | succ j =>
    cases j using Fin.addCases with
    | left j => exact (C.vertical_left i j z hz v u).elim
    | right j => exact ⟨j,u⟩

end Trivialization

/-- 垂直方向を含む部分空間の一般点を各ファイバーの中に選ぶ。 -/
theorem center_at [Smooth p] [LocallyOfFiniteType q₀]
    (c : Fiber.Charts p f (frames l) (n+1)) (D : Projectivization (f ≫ₘ p) q₀ ι)
    (x : T₀) :
    ∃ b : D.space.Y, D.space.f b = x ∧ Order.height b = Order.height x + n ∧
      ∀ w : D.space.Y, D.space.f w = x → Vertical f D w → w ≤ b := by
  obtain ⟨C,i,hx⟩ := Trivialization.frames_at c (ι x)
  let F := C.frame i
  let g := T₀.fromSpecResidueField x
  have a (s) : ι (g s) ∈ F.V := by
    unfold g
    rw [Scheme.fromSpecResidueField_apply]
    exact hx
  obtain ⟨u,e,eq⟩ := Rows.embed D F g a
  have : Mono u := Rows.mono D F e eq
  let Z := projectiveSpace (T₀.residueField x) n
  let t := genericPoint Z
  have lie : D.space.f (u t) = x := by
    rw [← Scheme.Hom.comp_apply,e,Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  have ht := over_height q₀ D.space.f x u (projectiveMap (T₀.residueField x) n) e t
  refine ⟨u t,lie,ht.trans (congrArg (Order.height x + ·) (projective_height _ n)),?_⟩
  intro w hw v
  let h := D.space.Y.fromSpecResidueField w
  obtain ⟨b,hb⟩ : ∃ b : Spec (D.space.Y.residueField w) ⟶ Spec (T₀.residueField x),
      (h ≫ₘ D.space.f) = b ≫ₘ g := by
    unfold g
    rw [← hw]
    exact ⟨_,(D.space.f.SpecMap_residueFieldMap_fromSpecResidueField w).symm⟩
  have wh : ι (D.space.f w) ∈ C.W i := by rw [hw]; exact hx
  obtain ⟨j,hj⟩ := Rows.factor D F a e eq h b hb
    (read_zero_of_nonunit _ (v none)) (fun k =>
      read_zero_of_nonunit _ (C.vertical_left i k w wh v))
  let r : Spec (D.space.Y.residueField w) := default
  have eh : u (j r) = w := by
    rw [← Scheme.Hom.comp_apply,hj,Scheme.fromSpecResidueField_apply]
  exact eh ▸ (genericPoint_specializes (j r)).map u.continuous

def verticalCenter [Smooth p] [LocallyOfFiniteType q₀]
    (c : Fiber.Charts p f (frames l) (n+1)) (D : Projectivization (f ≫ₘ p) q₀ ι) :
    Center D n where
  point x := (center_at c D x).choose
  lies x := (center_at c D x).choose_spec.1
  height x := (center_at c D x).choose_spec.2.1
  upper z := (center_at c D (D.space.f z)).choose_spec.2.2 z rfl

section
variable [IsIntegral X] [Smooth p] [IsIntegral Y] [Smooth (f ≫ₘ p)]

theorem total_dimension {r : ℕ} (c : Fiber.Charts p f (frames l) r) :
    (Order.height (genericPoint Y)).toNat = (Order.height (genericPoint X)).toNat + r := by
  let y := genericPoint Y
  obtain ⟨C,i,h⟩ := Trivialization.frames_at c y
  have e := Cotangent.etale_rank p C.coordinates C.affine (f y) (C.inside i h)
  rw [e]
  exact Cotangent.etale_rank (f ≫ₘ p) (C.etale i) (C.isAffine i) y h

theorem tangent_charts {r : ℕ} (c : Fiber.Charts p f (frames l) r)
    (D : Projectivization (f ≫ₘ p) q₀ ι) :
    Fiber.Charts q₀ D.space.f (frames D.hyperplane)
      ((Order.height (genericPoint X)).toNat + r) := by
  rw [← total_dimension c]
  exact (covered (f ≫ₘ p)).charts D

/-- 第一の射影の例外部分を、垂直接方向から実際に構成する。 -/
theorem first_graph [CharZero k] [LocallyOfFiniteType q₀] (c : Fiber.Charts p f (frames l) (n+1))
    (D : Projectivization (f ≫ₘ p) q₀ ι)
    (A : Projectivization p q₀ (ι ≫ₘ f)) (x : T₀) :
    Graph D.space A.space D.hyperplane A.hyperplane x
      (Flag.liftPoint (prod₁ D.space A.space) ((verticalCenter c D).point x)) :=
  horizontal_graph (verticalCenter c D) (tangent_charts c D) ((covered p).charts A) x

end

end

#print axioms first_graph

end H4.Stacks433.EulerGeometry
