import H4Eq9DirTangent

/-! # 式 (9)　34 本の切断の正則性

担当：Claude（`H4Eq9Split.md`）。監査書 §3.2。

固定した一つのチャートの上で各因子の正則性を示し、`jet_change` で値と照合する。
束は `超平面束 ⊗ (底の重み)` で、重みは `lines` が与える。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.LM H4.LM.Bertini H4.Work.T17 H4.Work.T06
open H4.Work.T10.Family H4.Work.T05.Plucker Kap15
open H4.Stacks433.EulerGeometry H4.Stacks433.Plane
open Hironaka
namespace H4.Stacks433.Eq9Dir
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [CharZero F] {f : K₀ →+* F}
variable {S T : Scheme.{0}} {r : S ⟶ model f} (D : Frames f r)
    (A : Projectivization (proj f) (proj f) (𝟙 (model f))) (u : T ⟶ A.space.Y) (g : T ⟶ S)
    (comm : CategoryStruct.comp u A.space.f = CategoryStruct.comp g r)

local notation "ρ" => CategoryStruct.comp u A.space.f

/-- 底の切断を引き戻した局所表示。 -/
theorem germ_base {L : Line S} {a : Values S} (ha : L.IsSection a) (t : T) :
    GermAt t (fun z => (g.stalkMap z).hom (a (g z)) * (((L.pull g).frame t z)⁻¹).val) := by
  have h := GermAt.pull g (ha (g t))
  refine germAt_congr ⊤ trivial h fun z _ => ?_
  rw [map_mul]
  rfl

/-- 基礎体の定数は大域切断。 -/
theorem germ_const_point {X : Scheme.{0}} (p : X ⟶ Spec (.of F)) (c : F) (t : X) :
    GermAt t (fun z => stalkAlgebraMap F p z c) :=
  ⟨⊤, trivial, sectionsAlgebraMap F p ⊤ c, fun _ _ => rfl⟩

/-- 固定チャートの外を零で埋めた微分。 -/
def movedOr (ch : GrChart f) (v : V) (i : Generic.IncidenceChart.U) : Values T :=
  open scoped Classical in
  fun z => if h : ρ z ∈ ch.dom then moved A u ch z h v i else 0

theorem movedOr_pos (ch : GrChart f) (v : V) (i : Generic.IncidenceChart.U) (z : T)
    (h : ρ z ∈ ch.dom) : movedOr A u ch v i z = moved A u ch z h v i := by
  unfold movedOr
  exact dif_pos h

/-- 標準枠の微分は超平面束の切断。 -/
theorem germ_moved (ch : GrChart f) (t : T) (ht : ρ t ∈ ch.dom) (v : V)
    (i : Generic.IncidenceChart.U) :
    GermAt t (fun z => movedOr A u ch v i z * (((A.hyperplane.pull u).frame t z)⁻¹).val) := by
  have hU : (CategoryStruct.comp A.space.f (𝟙 (model f))) (u t) ∈ ch.dom := ht
  obtain ⟨W, hW, m, b, hb⟩ := A.quotient.localForm ch.dom
    (ch.dom.topIso.hom (Gr.frame ch.e ch.y v i)) (u t) hU
  refine ⟨u ⁻¹ᵁ W, hW, u.app W b, fun z hz => ?_⟩
  have hv : u z ∈ W := hz
  have h : ρ z ∈ ch.dom := m hv
  have k : (u.stalkMap z).hom (A.space.Y.presheaf.germ W (u z) hv b) =
      moved A u ch z h v i * (((A.hyperplane.pull u).frame t z)⁻¹).val := by
    rw [hb (u z) hv, map_mul]
    rfl
  rw [u.germ_stalkMap_apply] at k
  change _ = movedOr A u ch v i z * (((A.hyperplane.pull u).frame t z)⁻¹).val
  rw [movedOr_pos A u ch v i z h]
  exact k

/-- 超平面束と底の二つの重みの積の枠。 -/
theorem frame_three (H : Line T) (L M : Line S) (x z : T) :
    (H.tensor ((L.tensor M).pull g)).frame x z =
      H.frame x z * ((L.pull g).frame x z * (M.pull g).frame x z) := by
  change H.frame x z * framePull g (L.frame (g x) * M.frame (g x)) z = _
  rw [map_mul]
  rfl

/-- `(dJ)_{ji}` と `(cJ)_{si}` に共通する展開。`row` は `d` か `c` の行。 -/
theorem germ_row {κ : Type} (row : ∀ z : T, κ → V → LocalRing z) (L : Line S) (k : κ)
    (i : Generic.IncidenceChart.U)
    (hrow : ∀ (t : T) (v : V),
      GermAt t (fun z => row z k v * (((L.pull g).frame t z)⁻¹).val))
    (value : Values T)
    (eq : ∀ (ch : GrChart f) (z : T) (h : ρ z ∈ ch.dom), value z =
      ∑ v, row z k v * jet D A u g ch z h v i) :
    ((A.hyperplane.pull u).tensor ((L.tensor (D.X i)).pull g)).IsSection value := by
  classical
  intro x
  let ch := chartAt A u x
  have hx : x ∈ (ρ) ⁻¹ᵁ ch.dom := chartAt_mem A u x
  have h : GermAt x (fun z => ∑ v, ∑ w, (row z k v * (((L.pull g).frame x z)⁻¹).val) *
      (movedOr A u ch v w z * (((A.hyperplane.pull u).frame x z)⁻¹).val) *
      ((g.stalkMap z).hom (D.a (ch.e (.inl w)) i (g z)) *
        ((((D.X i).pull g).frame x z)⁻¹).val)) := by
    refine germAt_sum _ _ fun v _ => germAt_sum _ _ fun w _ => ?_
    exact ((hrow x v).mul (germ_moved A u ch x (chartAt_mem A u x) v w)).mul
      (germ_base g (D.a_section (ch.e (.inl w)) i) x)
  refine germAt_congr ((ρ) ⁻¹ᵁ ch.dom) hx h fun z hz => ?_
  have hz' : ρ z ∈ ch.dom := hz
  rw [eq ch z hz', frame_three, mul_inv, mul_inv, Units.val_mul, Units.val_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [jet, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [movedOr_pos A u ch v w z hz']
  change _ = row z k v * (moved A u ch z hz' v w *
    (g.stalkMap z).hom (D.a (ch.e (.inl w)) i (g z))) * _
  ring

include comm in
/-- 監査書 §3.2。34 本は `超平面束 ⊗ 重み` の切断。 -/
theorem values_isSection (k : Index) :
    ((A.hyperplane.pull u).tensor ((lines D k).pull g)).IsSection (values D A u g k) := by
  rcases k with k | p | q
  · intro x
    have h := GermAt.pull u (A.quotient.regular (u x))
    refine germAt_congr ⊤ trivial h fun z _ => ?_
    have e : ((A.hyperplane.pull u).tensor ((lines D (.inl k)).pull g)).frame x z =
        (A.hyperplane.pull u).frame x z := by
      change (A.hyperplane.pull u).frame x z * framePull g 1 z = _
      rw [map_one]
      exact mul_one _
    rw [map_mul, e]
    rfl
  · refine germ_row D A u g (fun z j v => pairing D A u g z j v) (D.X p.val.1) p.val.1
      p.val.2 (fun t v => ?_) _ fun ch z h => ?_
    · have h := (germ_base g (D.a_section v p.val.1) t).mul
        (germ_const_point (CategoryStruct.comp ρ (proj f)) (coeff f v) t)
      refine germAt_congr ⊤ trivial h fun z _ => ?_
      rw [pairing, diag, Matrix.mul_diagonal, Matrix.transpose_apply]
      change _ = (g.stalkMap z).hom (D.a v p.val.1 (g z)) *
        stalkAlgebraMap F (CategoryStruct.comp ρ (proj f)) z (coeff f v) * _
      ring
    · change dJ D A u g z p.val.1 p.val.2 = _
      rw [dJ_eq D A u g comm ch z h]
      rfl
  · refine germ_row D A u g (fun z s v => rowsc D g z s v) (D.Y q.1) q.1 q.2
      (fun t v => germ_base g (D.c_section q.1 v) t) _ fun ch z h => ?_
    change cJ D A u g z q.1 q.2 = _
    rw [cJ_eq D A u g comm ch z h]
    rfl

#print axioms germ_moved
#print axioms germ_row
#print axioms values_isSection
end H4.Stacks433.Eq9Dir
end
