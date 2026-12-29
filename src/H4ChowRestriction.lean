import H4LowDegrees

/-!
# 補正順像の定数項と一般ファイバーへの制限

既存の H4Cycles の剰余体次数、有限サイクルの延長、法 8 の Chow 群を使う。
引き戻し正方形があるとき、基本サイクルの係数も台も一致する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM.Corrected
open Generic Generic.Cycles Generic.Cycles.Product

variable {k : Type} [Field k] {P X V : Scheme.{0}} [IsIntegral X]
set_option backward.isDefEq.respectTransparency false

private theorem finite_height [IsIntegral P] (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (x : P) : Order.height x ≠ ⊤ := by
  have h := Order.height_le_krullDim x
  rw [(krullDim_trdeg p).1] at h
  exact ne_of_lt ((WithBot.coe_le_coe.mp h).trans_lt (by simp))

private theorem degree_by_codim [IsIntegral P] (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (a : Source p) :
    a.degree = if codim a = pointCodim a.image then
      (residueDegree a.f (genericPoint a.Y) : ℤ) else 0 := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (finite_height (a.f ≫ p) (genericPoint a.Y))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (finite_height p a.image)
  have he : Order.height (genericPoint a.Y) = Order.height a.image ↔
      codim a = pointCodim a.image := by
    rw [codim, pointCodim, Source.dim, ← hm, ← hn, ENat.toNat_natCast, ENat.toNat_natCast]
    simp
  simp only [Source.degree, he]
  rfl

variable (s : X ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [LocallyOfFiniteType v]
  [IsIntegral (total s v)] [IsIntegral (fiber s v)]

theorem pointCodim_incl (x : fiber s v) :
    pointCodim (incl s v x) = pointCodim x := by
  have h := Order.coheight_le_krullDim x
  rw [(krullDim_trdeg (pullback.fst (eta X ≫ s) v)).1] at h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (ne_of_lt ((WithBot.coe_le_coe.mp h).trans_lt (by simp)))
  exact ((Low.codim_iff (pullback.fst s v ≫ s) _ n).mpr
    ((Generic.Cycles.codim s v x).trans hn.symm)).trans
    ((Low.codim_iff (pullback.fst (eta X ≫ s) v) _ n).mpr hn.symm).symm

variable (a : Source (pullback.fst (eta X ≫ s) v)) (c : Source (pullback.fst s v ≫ s))
  (u : a.Y ⟶ c.Y) (h : IsPullback u a.f c.f (incl s v))

include h in
theorem image_degree : incl s v a.image = c.image ∧ c.degree = a.degree := by
  have hi := productSquare s v
  have : Flat (eta X) := flatStalk X (genericPoint X)
  have : Flat (incl s v) := by rw [← hi.isoPullback_hom_fst]; infer_instance
  have : Flat u := by rw [← h.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion u := by rw [← h.isoPullback_hom_fst]; infer_instance
  have := flatDominant u
  have e : incl s v a.image = c.image := by
    rw [Source.image, ← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply, generic_image]
    rfl
  have hd : residueDegree c.f (genericPoint c.Y) = residueDegree a.f (genericPoint a.Y) := by
    have w := congrArg (fun f => residueDegree f (genericPoint a.Y)) h.w
    simpa only [residueDegree_comp, residueDegree_one, generic_image, mul_one, one_mul] using w
  refine ⟨e, ?_⟩
  rw [degree_by_codim, degree_by_codim, hd, ← e, pointCodim_incl,
    codim_eq s _ _ _ hi a c u h]

include h in
/-- 解消で延長した生成元について、通常の順像の基底変換は追加仮定なしに成り立つ。 -/
theorem fundamental_resCH (m : ℤ) :
    resCH s v m (c.degree • prime m c.image) = a.degree • prime m a.image := by
  obtain ⟨e,hd⟩ := image_degree s v a c u h
  rw [hd, ← e, ← cl_single, ← cl_single, ← spread_single]
  exact (resCH_mk s v m _).trans (congrArg QuotientAddGroup.mk (restrict_spread s v _))

include h in
theorem reduction_baseChange {A B : Type*}
    [AddCommGroup A] [Module (ZMod 8) A] [AddCommGroup B] [Module (ZMod 8) B]
    {C : Corrected (pullback.fst s v ≫ s) A} {D : Corrected (pullback.fst (eta X ≫ s) v) B}
    (R : C.Reduction) (S : D.Reduction) :
    resCH s v 8 (R.red (C.gen c)) = S.red (D.gen a) := by
  rw [R.on_gen, S.on_gen, fundamental_resCH s v a c u h]

#print axioms fundamental_resCH
#print axioms reduction_baseChange
end H4.LM.Corrected
end
