import H4LowStep
import H4ChowRestriction
import H4SplitPoint

/-!
# 余次元 8 の通常のサイクルから終端の矛盾を得る

一般点の解消が与える持ち上げを二度 v 倍する。終端で次数 8 の (K) の
単射性は使わない。分裂後の係数を読むために対向 Schubert 類で検査する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Kap15.LowFlag.Reduction
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected
open H4.Orthogonal.BigCell H4.LM.BaseChange _root_.Kaplansky

variable {F : Type} [Field F] {V Y : Scheme.{0}} [IsIntegral Y]
    {q : Y ⟶ Spec (.of F)} [LocallyOfFiniteType q]
    {A E L : Type} [AddCommGroup A] [Module (ZMod 8) A]
    {M : Corrected q A} {base : E → Coeff} {red₀ : E → Two V} {coord : L → Coeff}
    {r : Two V →+ Two Y} (d : Reduction M base red₀ coord r)

/-- 通常の次数 8 の類を法 2 で検出すれば、次数 2 の条件 (H) が破れる。 -/
theorem point_of_ordinary (test : CH Y 8 →+ ZMod 8)
    (top : ∀ x : M.M 8, d.read (M.v (M.v x.val)) =
      (0,0,4 * test (d.constant.red x.val)))
    (y : degree Y 8 8) (hy : test y = 1) :
    ∃ x, same (coord x) ⟨0,0,1⟩ := by
  obtain ⟨model,_⟩ := d.formula
  have h : y.val ∈ chow Y 8 := by
    exact (Low.chow_eq q 8).ge y.property
  obtain ⟨z,hz⟩ := d.constant.surjective model 8 ⟨y.val,h⟩
  let w : M.M 2 := ⟨M.v (M.v z.val), M.v_mem 2 (M.v_mem 5 z.property)⟩
  refine ⟨d.identify.symm w,encode_eq.mp ?_⟩
  rw [← d.coords, d.identify.apply_symm_apply]
  change d.read (M.v (M.v z.val)) = _
  rw [top,hz]
  change (0,0,4 * test y.val) = _
  rw [hy,mul_one]
  decide

/-- 分裂後の一般点と同じ像を持つ点の条件から余次元と引き戻しを判定する。
    読み取り公式は双有理な生成元についてのみ使う。 -/
structure Endpoint where
  K : Type
  [field : Field K]
  W : Scheme.{0}
  [noeth : AlgebraicGeometry.IsNoetherian W]
  j : affine 5 K ⟶ W
  [chart : IsOpenImmersion j]
  geometry : Realization j 15
  π : W ⟶ Spec (.of K)
  baseChart : CategoryStruct.comp j π = chartBase K
  s : W ⟶ Y
  [flat : Flat s]
  [finiteFiber : LocallyQuasiFinite s]
  flags : ∀ w, s w = s (j (incidencePt 5 K)) →
    (geometry.frame w).line.val.submodule ≤ (geometry.plane w).U
  pair : CH W 8 →+ ZMod 8
  intersect : pair (prime 8 (j (incidencePt 5 K))) =
    ((pushCycle π (productCycle (𝟙 W) (𝟙 W)
      (Finsupp.single (j (incidencePt 5 K)) 1) (Finsupp.single (j (schubertPt 5 K)) 1))
      (π (j (originPt 5 K))) : ℤ) : ZMod 8)
  top : ∀ a : Source q, codim a = 8 → a.degree = 1 → d.read (M.v (M.v (M.gen a))) =
    (0,0,4 * pair (cl 8 (pullCycle s (Finsupp.single a.image 1))))

attribute [instance] Endpoint.field Endpoint.noeth Endpoint.chart
  Endpoint.flat Endpoint.finiteFiber

def Endpoint.y (h : d.Endpoint) : Y := h.s (h.j (incidencePt 5 h.K))

set_option maxHeartbeats 800000 in
theorem point (h : d.Endpoint) : ∃ x, same (coord x) ⟨0,0,1⟩ := by
  obtain ⟨ht,hp⟩ := h.geometry.split_point h.s h.flags
  change pullCycle h.s (Finsupp.single h.y 1) = _ at hp
  obtain ⟨model,_⟩ := d.formula
  have hd : codim (model.model h.y) = 8 :=
    (codim_model model h.y).trans ((Low.codim_iff q h.y 8).mpr ht)
  have hm : M.gen (model.model h.y) ∈ M.M 8 :=
    Submodule.subset_span ⟨model.model h.y,0,by decide,by simp [hd],by simp⟩
  let x : M.M 2 := ⟨_, M.v_mem 2 (M.v_mem 5 hm)⟩
  refine ⟨d.identify.symm x,encode_eq.mp ?_⟩
  rw [← d.coords,d.identify.apply_symm_apply]
  change d.read (M.v (M.v (M.gen (model.model h.y)))) = _
  have hb := (model.model h.y).degree_eq_of_birational (model.dim h.y) (model.birational h.y)
  have he := h.geometry.global_cycle 0
  rw [(intersection 5 h.K).2.2 0,one_smul] at he
  rw [h.top _ hd hb,model.image,hp]
  change (0,0,4 * h.pair (prime 8 (h.j (incidencePt 5 h.K)))) = _
  rw [h.intersect,he,pushCycle_single,origin_degree h.π h.baseChart,Finsupp.single_eq_same,
    Nat.cast_one,one_mul,Int.cast_one,mul_one]
  decide

#print axioms point_of_ordinary
#print axioms point
end Kap15.LowFlag.Reduction
end
