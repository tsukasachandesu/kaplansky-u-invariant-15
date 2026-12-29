import H4EighthBlock
import H4EighthColumn

/-! # 試験束の剰余体上の座標から第 8 列と終端を同時に得る
第一ブロックの直交条件と、主試験の普遍商の核を使う。
閉部分スキームの重複度や Chow 群における入射類の比較を要求しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Kap15
open H4.LM (projectiveSpace projectiveMap)
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
open H4.Work.T09.Direct H4.Work.T10 H4.Work.T17
open H4.Orthogonal.BigCell (atResidue)
namespace H4.CommonField.Eighth
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
attribute [local instance] integral_model model_noetherian

variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
  {a b : ℕ} {B : Trial (grading τ) E a b 7} (m : Motion B)

/-- 最後の鏡映を施す前のベクトル。係数体には先行する移動のパラメータも許す。 -/
structure Vectors (τ : Symmetric.F →+* ℂ) (F : Type) [Field F] where
  v : Axis τ → Slots → F
  ne : ∀ z, v z ≠ 0
  iso : ∀ z, norm2 (v z) = 0

abbrev groundAt (w : B.X) := atResidue B.q w

def belongs (w : B.X) (z : Axis τ) : Prop :=
  ((m.p.residueFieldMap w).hom.comp (atResidue (Family.proj (root τ)) (m.p w))) ∘ z.val ∈
    space (((B.X.fromSpecResidueField w ≫ₘ m.p) ≫ₘ groundProjection (root τ)) ≫ₘ
      Gr.groundPlane)

theorem mem_iff (w : B.X) (z : Axis τ) :
    m.p w ∈ locus (root τ) z.val ↔ belongs m w z := by
  rw [locus,Set.mem_ofPred_eq,quotient_member,← space_map (m.p.residueFieldMap w).hom]
  unfold belongs
  have hr : (Spec.map (CommRingCat.ofHom (m.p.residueFieldMap w).hom) ≫ₘ
      (Family.model (root τ)).fromSpecResidueField (m.p w)) =
      B.X.fromSpecResidueField w ≫ₘ m.p :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField m.p w
  rw [← Category.assoc _ _ Gr.groundPlane,← Category.assoc _ _ (groundProjection (root τ)),hr]
  rfl

/-- 小さい試験で必要な条件。第一因子の商 c とその核だけを参照する。 -/
def Small (P : Parameters B.k) (D : Vectors τ P.F) : Prop :=
  ∀ w : B.X, ∃ c : Fin 7 → B.X.residueField w, ∀ z, belongs m w z →
    (∑ i : Fin 7 with i.val ≤ a, groundAt (B:=B) w (P.x (D.v z) i) * c i = 0) ∧
    ∃ d, ∀ i : Fin 7, i.val ≤ a → groundAt (B:=B) w (P.y (D.v z) i) = d * c i

theorem empty_of_small {P : Parameters B.k} {D : Vectors τ P.F} (h : Small m P D)
    (z : Axis τ) : m.p ⁻¹' locus (root τ) z.val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨c,hc⟩ := h w
  obtain ⟨hx,d,hy⟩ := hc z ((mem_iff m w z).mp hw)
  exact P.exclude _ (D.ne z) a (groundAt (B:=B) w) c d hx hy

variable {C : Trial (grading τ) E 7 0 7} (u : Motion C)
  (P : Parameters C.k) (D : Vectors τ P.F)

/-- 主試験の底は [c : t]。最後の座標が非零なら点 [b : 1] と比較できる。
    その上の U を x ∈ K⁷ で書き、任意の非零方向 r を最後の基底ベクトルに
    取ったときの普遍商を ℓ と書く。 -/
structure Main where
  point : (Fin 7 → C.k) → (Spec (.of C.k) ⟶ prod C.k 7 0)
  section_eq : ∀ b, point b ≫ₘ baseP C.k 7 0 = 𝟙 _
  dual : ∀ w : C.X, ∃ (c : Fin 7 → C.X.residueField w) (t : C.X.residueField w),
    (∀ b : Fin 7 → C.k, t ≠ 0 → (∀ i, c i = t * groundAt (B:=C) w (b i)) →
      C.π w ∈ Set.range (point b)) ∧
    ∀ z, belongs u w z → ∃ d, (∀ i, groundAt (B:=C) w (P.y (D.v z) i) = d * c i) ∧
      groundAt (B:=C) w (P.t (D.v z)) = d * t
  quotient : ∀ b r : Fin 7 → C.k, r ≠ 0 → ∃ j : projectiveSpace C.k 6 ⟶ C.X,
    IsPullback j (projectiveMap C.k 6) C.π (point b) ∧
    first (C.line.pull j) 0 (qp C.k 6) = act C.k (bundle (𝟙 (projectiveSpace C.k 6))) ∧
    ∀ w : projectiveSpace C.k 6, ∃ ℓ : Fin 7 → C.X.residueField (j w),
      (w ∉ lastOpen C.k 5 ↔ ∑ i, groundAt (B:=C) (j w) (r i) * ℓ i = 0) ∧
      ∀ z, (∀ i, P.y (D.v z) i = P.t (D.v z) * b i) →
        (∑ i, P.x (D.v z) i * b i) + P.t (D.v z) = 0 →
        (belongs u (j w) z ↔ ∑ i, groundAt (B:=C) (j w) (P.x (D.v z) i) * ℓ i = 0)

variable {u P D}
theorem Main.slice (A : Main u P D) (z : Axis τ) : Slice z.val u := by
  let b := P.base (D.v z)
  have ht := P.t_ne _ (D.ne z)
  have hb : ∀ i, P.y (D.v z) i = P.t (D.v z) * b i :=
    fun i => (mul_div_cancel₀ _ ht).symm
  have hc := P.contains _ (D.ne z) (D.iso z)
  have hn : P.x (D.v z) ≠ 0 := by
    intro e
    simp [e,ht] at hc
  obtain ⟨j,sq,line,coord⟩ := A.quotient b _ hn
  have cut (w : projectiveSpace C.k 6) :
      u.p (j w) ∈ locus (root τ) z.val ↔ w ∉ lastOpen C.k 5 := by
    obtain ⟨ℓ,he,h⟩ := coord w
    exact ((mem_iff u (j w) z).trans (h z hb hc)).trans he.symm
  refine ⟨A.point b,j,A.section_eq _,sq,line,Set.ext fun w => ?_⟩
  constructor
  · intro h
    obtain ⟨c,t,base,hy⟩ := A.dual w
    obtain ⟨d,eq,et⟩ := hy z ((mem_iff u w z).mp h)
    obtain ⟨ne,ec⟩ := P.unique _ (D.ne z) (groundAt (B:=C) w) c t d eq et
    have mem : w ∈ Set.range (pullback.fst C.π (A.point b)) := by
      rw [Scheme.Pullback.range_fst]
      exact base b ne ec
    obtain ⟨y,rfl⟩ := mem
    have ej : j (sq.isoPullback.inv y) = pullback.fst C.π (A.point b) y := by
      rw [← Scheme.Hom.comp_apply,sq.isoPullback_inv_fst]
    have ho : sq.isoPullback.inv y ∉ lastOpen C.k 5 := (cut _).mp (by rw [ej]; exact h)
    obtain ⟨x,hx⟩ := outside C.k _ ho
    exact ⟨x,by rw [Scheme.Hom.comp_apply,hx,ej]⟩
  · rintro ⟨x,rfl⟩
    exact (cut _).mpr (avoid_last C.k 5 x)

/-- 唯一の試験束族から Moments と終端判定の共通入力を得る。 -/
def sweeps (rows : ∀ a b, Shape a b → Trial (grading τ) E a b 7)
    (small : ∀ a b (h : Shape a b), 2 ≤ a+b → a+b < 7 →
      ∃ (m : Motion (rows a b h)) (P : Parameters (rows a b h).k) (D : Vectors τ P.F),
        Small m P D)
    (main : let C := rows 7 0 (Or.inl ⟨rfl,le_rfl⟩)
      ∃ (m : Motion C) (P : Parameters C.k) (D : Vectors τ P.F), Nonempty (Main m P D)) :
    Sweeps τ E where
  row := rows
  miss a b h lo hi := by
    obtain ⟨m,P,D,h⟩ := small a b h lo hi
    exact ⟨m,empty_of_small m h⟩
  main := by
    obtain ⟨m,P,D,⟨h⟩⟩ := main
    exact ⟨m,h.slice⟩

#print axioms empty_of_small
#print axioms Main.slice
#print axioms sweeps
end H4.CommonField.Eighth
end
