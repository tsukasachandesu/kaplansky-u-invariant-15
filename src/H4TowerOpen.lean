import H4TowerVertical
import H4OpenChow

/-! # 余次元 2 の各類に対する降下

AxiomMath/Stacks の Chow/AffineBundle/ClassLocalization.lean で使う開集合
への制限と閉補集合の分離を、二つの一般ファイバーに適用する。
基底 V の上での一般ファイバーに制限し、さらに Y の一般点を含む開集合に
制限する。この制限が消える一つの類について、Y 上の一般ファイバーに
制限した像を V 上の余次元 2 の類から作る。CH² 全体の生成は使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag Product
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {S V Y U : Scheme.{0}} [IsIntegral V] [IsIntegral Y]
    (v : V ⟶ S) (s : Y ⟶ S)

theorem away_of_open [AlgebraicGeometry.IsNoetherian (fiber v s)]
    (j : U ⟶ fiber v s) [IsOpenImmersion j]
    (cover : ∀ x, pullback.snd (eta V ≫ v) s x = genericPoint Y → x ∈ Set.range j)
    {m : ℤ} {b : CH (fiber v s) m} (hz : openChow j m b = 0) :
    ∃ c : Cycle (fiber v s), b = cl m c ∧
      ∀ x, c x ≠ 0 → pullback.snd (eta V ≫ v) s x ≠ genericPoint Y := by
  obtain ⟨z,rfl⟩ := cl_surj m b
  obtain ⟨w,hw,eq⟩ := lift_open_relation j m (onOpen j z) hz
  refine ⟨z - w,by rw [map_sub,hw,sub_zero],?_⟩
  intro x hx h
  obtain ⟨t,rfl⟩ := cover x h
  apply hx
  rw [Finsupp.sub_apply,sub_eq_zero]
  exact DFunLike.congr_fun eq.symm t

theorem open_mem_degree {X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {m : ℤ} {k : ℕ} {z : CH X m} (hz : z ∈ degree X m k) :
    openChow j m z ∈ degree U m k := by
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨onOpen j w,fun x hx => ?_,rfl⟩
  have h := hw (j x) hx
  rwa [coheight_eq_of_isOpenImmersion] at h

variable [AlgebraicGeometry.IsNoetherian (fiber v s)]
    [AlgebraicGeometry.IsNoetherian (total v s)]
    [∀ x, IrreducibleSpace ((pullback.fst v s).fiber x)]
    [Flat (pullback.fst v s)] [LocallyOfFinitePresentation (pullback.fst v s)]
    (a : FiberConditions (pullback.fst v s)) (g : Graded (total v s))

/-- The same affine class tests every multiple, for any coefficient ring ℤ/m. -/
theorem test_on_open {m : ℤ}
    (linear : ∀ {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ V) [IsClosedImmersion i],
      Order.coheight (i (genericPoint D)) = 1 → Generated (i ≫ v) s 1)
    (j : U ⟶ fiber v s) [IsOpenImmersion j]
    (cover : ∀ x, pullback.snd (eta V ≫ v) s x = genericPoint Y → x ∈ Set.range j)
    (y : degree (fiber s v) m 2) :
    ∃ z : degree U m 2, ∀ n : ℤ, n • z.val = 0 →
      ∃ x : degree V m 2, resTwo v s a g m x = n • y := by
  obtain ⟨b,hb,hby⟩ := other_onto v s m 2 y
  let u := resDegree v s m 2 ⟨b,hb⟩
  refine ⟨⟨_,open_mem_degree j u.property⟩,?_⟩
  intro n hn
  have eq : openChow j m (resCH v s m (n • b)) = 0 := by
    rw [map_zsmul,map_zsmul]
    exact hn
  obtain ⟨c,hc,hs⟩ := away_of_open v s j cover eq
  obtain ⟨x,hx⟩ := other_descends v s a g linear ((degree _ m 2).zsmul_mem hb n) hc hs
  exact ⟨x,Subtype.ext (hx.trans (by rw [map_zsmul,hby]; rfl))⟩

#print axioms away_of_open
#print axioms test_on_open
end H4.Generic.Cycles.Low
end
