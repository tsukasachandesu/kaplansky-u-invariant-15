import H4A3Projective
import H4Work10ChernGround
import H4Work10DegreePush

/-! # A4・A7 の Segre 作用を D3 の座標に直接使う

固有順像と体拡大の交換から π_* h^j π^* を全次数で移す。
基底の正規化をこの作用で書けば、六次関係や旗を選ぶ必要はない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.BaseChange H4.LM.Truncated H4.Work.T06
open H4.Work.T10 H4.Work.T10.Family
namespace H4.Stacks433.Moments
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000

section
variable {K L : Type} [Field K] [Field L] [CharZero K] [Infinite L]
    {P T : Scheme.{0}} [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian T]
    {p : P ⟶ Spec (.of K)} [LocallyOfFiniteType p] [QuasiCompact p]
    {t : T ⟶ Spec (.of L)} [LocallyOfFiniteType t] [QuasiCompact t]
    {d : T ⟶ P} {f : K →+* L} (pb : IsPullback d t p (Spec.map (CommRingCat.ofHom f)))
    (A : Source p) (B : Source t) [Smooth A.f] [Smooth B.f]
    [GeometricallyIntegral A.f] [GeometricallyIntegral B.f]
    {u : B.Y ⟶ A.Y} (sq : IsPullback u B.f A.f d) (h : Line A.Y)

include sq in
theorem field_moments (m : ℤ) (j : ℕ) (x : CH P m) :
    onChow d m (principal_of_field pb m) (A4.moments A h m j x) =
      A4.moments B (h.pull u) m j (onChow d m (principal_of_field pb m) x) := by
  have := source_noetherian p A
  have := source_noetherian t B
  have outer := sq.paste_vert pb
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field f).1.2
  have : Flat u := MorphismProperty.of_isPullback sq.flip inferInstance
  let R := onChow u m (principal_of_field outer m)
  let S := onChow d m (principal_of_field pb m)
  have bot : R (pullB A m x) = pullB B m (S x) := by
    obtain ⟨z,rfl⟩ := cl_surj m x
    unfold pullB
    rw [Fiber.flatPull_cl]
    have s : S (cl m z) = cl m (pullCycle d z) := rfl
    rw [s,Fiber.flatPull_cl]
    exact congrArg (cl m) (pull_square u A.f B.f d sq.w z)
  have top (z : CH A.Y m) :
      S (properPush A.f (Work.T03.descend p A) m z) =
        properPush B.f (Work.T03.descend t B) m (R z) := by
    obtain ⟨w,rfl⟩ := cl_surj m z
    exact congrArg (cl m) (field_push pb sq w)
  have pow (r : ℕ) (z : CH A.Y m) :
      R ((c₁ A m h ^ r) z) = (c₁ B m (h.pull u) ^ r) (R z) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ',pow_succ']
      exact (field_line outer A.qp B.qp h m _).trans (congrArg (c₁ B m (h.pull u)) ih)
  simp only [A4.moments,A3.hyper_eq]
  exact (top _).trans (congrArg (properPush B.f (Work.T03.descend t B) m)
    ((pow j _).trans (congrArg (c₁ B m (h.pull u) ^ j) bot)))

#print axioms field_moments
end

attribute [local instance] noethStage stageIntegral rootsChar

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)
    (W : Source Gr.groundMap) [Smooth W.f] [GeometricallyIntegral W.f] (h : Line W.Y)

/-- A7.from_moments が使うのと同じ 5+i 次の整数順像。 -/
def Q : Op (splitModel f) :=
  fun i => A4.moments (splitBundle f W) (h.pull (splitBundleMap f W)) 0 (5+i)


/-- 通常の商束の類で正規化を与える場合、座標は基礎模型上で一度選ぶ。 -/
theorem Q_eq (c : Fiber.Charts Gr.groundMap W.f (frames h) 5)
    {U : Op (splitModel f)}
    (e : EulerSix (splitBundle f W) (h.pull (splitBundleMap f W)) U) :
    Q f W h = quotientChern U := by
  let B := splitBundle f W
  let l := h.pull (splitBundleMap f W)
  have := source_noetherian (splitProj f) B
  have fib : Fiber.Fibers (splitProj f) B.f (frames l) 5 :=
    c.base_change_line (splitProj f) (splitBundle_square f W)
  have rel : ProjectiveRelation U (pullB B 0)
      (properPush B.f (Work.T03.descend (splitProj f) B) 0) (c₁ B 0 l) :=
    ⟨fun j hj x => (Fiber.projection B.qp fib 0 j hj.le x).trans (if_neg hj.ne),
      fun x => (Fiber.projection B.qp fib 0 5 le_rfl x).trans (if_pos rfl),e⟩
  funext i
  apply AddMonoidHom.ext
  intro x
  rw [Q,A4.moments,A3.hyper_eq]
  exact Work.T06.segre _ _ _ _ rel i x

#print axioms Q_eq

theorem splitRes_Q (i : ℕ) (x : CH (splitModel f) 0) :
    splitRes f σ 0 (Q f W h i x) = Q (σ.comp f) W h i (splitRes f σ 0 x) := by
  obtain ⟨u,hu,sq⟩ := across_bundle f σ (splitBundle f W) (splitBundle (σ.comp f) W)
    (splitBundle_square f W) (splitBundle_square (σ.comp f) W)
  have e := field_moments (lift_square f σ).choose_spec.choose_spec.2.1
    (splitBundle f W) (splitBundle (σ.comp f) W) sq (h.pull (splitBundleMap f W)) 0 (5+i) x
  rw [← Line.pull_comp,hu] at e
  exact e

variable (D : ∀ {L : Type} [Field L] (g : K₀ →+* L), IntegralBasis (splitModel g))

def Normalized : Prop := normalized (D f) (Q f W h) (prime 0 (genericPoint (splitModel f)))

variable (hb : Normalized f W h @D) (hd : Normalized (σ.comp f) W h @D)
include hb hd

theorem columns (i : H4.Initial.Label) :
    splitRes f σ 0 (D f i) = D (σ.comp f) i :=
  integral_transport _ _ hb hd _ (splitRes_unit f σ 0) (splitRes_Q f σ W h) i

theorem after_field (x : Carrier (model f)) :
    Work.T09.after (ordinary (D (σ.comp f))) (restriction (σ.comp f) 8)
      (restrictAll (baseRes f σ 8) x) =
      Work.T09.after (ordinary (D f)) (restriction f 8) x := by
  apply Work.T09.compare _ _ _ _ _ (splitRes f σ 8) _ (field_square f σ 8)
  intro i
  rw [splitRes8,ordinary_apply,mod8_reduce,ordinary_apply,columns f σ W h @D hb hd]

open H4.LM.Corrected (codim)

theorem coordinates_from_ground
    (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (mem : ∀ a : Source (proj f), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll (baseRes f σ 8) ((corrected (terms f)).gen a) ∈
        (corrected (terms (σ.comp f))).M (codim a))
    (x : M₂ @terms f) :
    coordinates (σ.comp f) @terms @D (restrictTwo f σ @terms mem x) =
      coordinates f @terms @D x :=
  congrArg decode (after_field f σ W h @D hb hd x.val)

#print axioms splitRes_Q
#print axioms coordinates_from_ground
end H4.Stacks433.Moments
end
