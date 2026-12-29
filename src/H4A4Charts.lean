import H4A4Direction

/-! # 接束の射影化に対する局所座標と次元公式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open scoped Classical
variable {k : Type} [Field k] {X P Y Z T U : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)} (F : Frame p n)

section
variable {g : Y ⟶ X} {H : Line Y} (d : Direction p g H)

/-- 値は必ず V の逆像に制限して使う。 -/
def Frame.entries : Family Y n :=
  Fin.cons d.scalar (fun i y => if h : g y ∈ F.V then evaluate p g d.d F.V (F.a i) y h else 0)

theorem Frame.entry (i : Fin n) (y : Y) (h : g y ∈ F.V) :
    F.entries d i.succ y = evaluate p g d.d F.V (F.a i) y h := by
  simp only [Frame.entries,Fin.cons_succ,dif_pos h]

theorem Frame.read_regular (j : Z ⟶ Y) (h : ∀ z, g (j z) ∈ F.V) (i : Fin (n+1)) :
    (H.pull j).IsSection (Homogeneous.read j (F.entries d) i) := by
  cases i using Fin.cases with
  | zero => exact section_read d.regular j
  | succ i =>
    intro z
    obtain ⟨V,hv,e,b,hb⟩ := d.localForm F.V (F.a i) (j z) (h z)
    refine ⟨j ⁻¹ᵁ V,hv,j.app V b,fun t ht => ?_⟩
    change Z.presheaf.germ (j ⁻¹ᵁ V) t ht (j.app V b) =
      (j.stalkMap t).hom (F.entries d i.succ (j t)) * (((H.pull j).frame z t)⁻¹).val
    rw [← j.germ_stalkMap_apply V t ht, hb, F.entry d i (j t) (h t),map_mul]
    rfl

theorem Frame.read_spans (j : Z ⟶ Y) (h : ∀ z, g (j z) ∈ F.V) :
    Spans (Homogeneous.read j (F.entries d)) := by
  intro z
  rcases F.unit_at d (j z) (h z) with h0|⟨i,hi⟩
  · exact ⟨0,h0.map (j.stalkMap z).hom⟩
  · refine ⟨i.succ,?_⟩
    rw [Homogeneous.read,F.entry d i (j z) (h z)]
    exact hi.map _
end

section
variable {q : P ⟶ Spec (.of k)} {i : P ⟶ X} (A : Projectivization p q i)

/-- 商直線の普遍性を座標の単元倍までの一意性に直す。 -/
theorem Frame.universal (f : T ⟶ P) (h : ∀ t, i (f t) ∈ F.V)
    {L : Line T} {v : Family T n} (sec : ∀ a, L.IsSection (v a)) (gen : Spans v) :
    ∃! u : T ⟶ A.space.Y, u ≫ₘ A.space.f = f ∧ Same v (Homogeneous.read u (F.entries A.quotient)) := by
  obtain ⟨d,hd⟩ := F.make_direction (g:=f ≫ₘ i) h sec gen
  obtain ⟨u,⟨hu,eq⟩,unique⟩ := A.universal T f L d
  have hv (a : T ⟶ A.space.Y) (ha : a ≫ₘ A.space.f = f) (t : T) :
      (A.space.f ≫ₘ i) (a t) ∈ F.V := by
    change i ((a ≫ₘ A.space.f) t) ∈ F.V
    rw [ha]
    exact h t
  refine ⟨u,⟨hu,?_⟩,?_⟩
  · rw [← hd]
    intro t
    obtain ⟨c,hs,he⟩ := eq t
    refine ⟨c,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact hs
    | succ j =>
      simp only [Frame.values,Fin.cons_succ,Homogeneous.read,F.entry A.quotient j (u t) (hv _ hu t)]
      exact he _ (F.a j) (h t) (hv _ hu t)
  · rintro a ⟨ha,e⟩
    rw [← hd] at e
    refine unique a ⟨ha,fun t => ?_⟩
    obtain ⟨c,hc⟩ := e t
    refine ⟨c,hc 0,?_⟩
    apply F.transfer a (by rw [← Category.assoc,ha]) d.d A.quotient.d t (h t) (hv _ ha t) c
    intro j
    have w := hc j.succ
    simp only [Frame.values,Fin.cons_succ,Homogeneous.read,F.entry A.quotient j (a t) (hv _ ha t)] at w
    exact w

theorem Frame.in_frame (u : U ⟶ P) (h : ∀ x, i (u x) ∈ F.V) :
    InFrame (pullback.snd A.space.f u) (A.hyperplane.pull (pullback.fst A.space.f u)) n := by
  let a := pullback.fst A.space.f u
  let b := pullback.snd A.space.f u
  have hv (z : ↥(pullback A.space.f u)) : (A.space.f ≫ₘ i) (a z) ∈ F.V := by
    change i ((a ≫ₘ A.space.f) z) ∈ F.V
    rw [show a ≫ₘ A.space.f = b ≫ₘ u from pullback.condition]
    exact h (b z)
  refine ⟨Homogeneous.read a (F.entries A.quotient),F.read_regular A.quotient a hv,
    F.read_spans A.quotient a hv,?_⟩
  intro S f l v sec gen
  obtain ⟨g,⟨hg,hc⟩,he⟩ := F.universal A (f ≫ₘ u) (fun t => h (f t)) sec gen
  let m := pullback.lift g f hg
  refine ⟨m,⟨pullback.lift_snd ..,?_⟩,?_⟩
  · rw [← read_comp,show m ≫ₘ a = g from pullback.lift_fst ..]
    exact hc
  · rintro t ⟨ht,hs⟩
    rw [← read_comp] at hs
    apply pullback.hom_ext
    · rw [show m ≫ₘ pullback.fst A.space.f u = g from pullback.lift_fst ..]
      exact he (t ≫ₘ a) ⟨by rw [Category.assoc,pullback.condition,← Category.assoc,ht],hs⟩
    · exact ht.trans (pullback.lift_snd ..).symm

/-- 一つの基底上の微分の枠を、そこへの全ての射に対して再利用する。 -/
def Covered (p : X ⟶ Spec (.of k)) (n : ℕ) : Prop :=
  ∀ x : X, ∃ F : Frame p n, x ∈ F.V

theorem Covered.charts (c : Covered p n) :
    Fiber.Charts q A.space.f (frames A.hyperplane) n := by
  choose G hG using c
  let V := fun x : X => i ⁻¹ᵁ (G x).V
  let 𝒰 := P.openCoverOfIsOpenCover V (by
    apply top_unique
    exact fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨i x,hG (i x)⟩)
  exact Homogeneous.charts q _ _ 𝒰 fun x => (G x).in_frame A (V x).ι (fun t => t.property)

#print axioms Frame.universal
#print axioms Covered.charts
end

section
variable [CharZero k] {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [IsIntegral X]
theorem dimensions (M : Models p)
    (base : Covered p (Order.height (genericPoint X)).toNat)
    (src : ∀ W : Source p, Covered (W.f ≫ₘ p) (Order.height (genericPoint W.Y)).toNat) :
    A4.Dimensions M :=
  Fiber.dimensions M fun W => ⟨(src W).charts (M W).1,base.charts (M W).2⟩

#print axioms dimensions
end
end H4.Stacks433.Cotangent
end
