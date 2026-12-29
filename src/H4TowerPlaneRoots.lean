import H4TowerPlaneIncidence

/-! # H4 の有限分裂体で実際の七双曲対と入射切断を構成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Rational
namespace H4.Stacks433.Two.Ground.Rational

/-- パラメータ体を取り直しても、分裂座標は同じ順で使用できる。 -/
def Pairs.map {F E : Type} [Field F] [Field E] {f : K₀ →+* F} {m n : ℕ}
    (p : Pairs (Kap15.coeff f) m n) (j : F →+* E) : Pairs (Kap15.coeff (j.comp f)) m n where
  d := j ∘ p.d
  hd i := (map_ne_zero_iff j j.injective).mpr (p.hd i)
  z i := extend j (p.z i)
  u i := extend j (p.u i)
  v i := extend j (p.v i)
  eqn x := by
    have := charZero_stage (j.comp f)
    exact (congrArg (fun q => q x) (p.diagonal j)).trans (p.over_apply j x)

#check Pairs.map
#print axioms Pairs.map
end H4.Stacks433.Two.Ground.Rational

namespace H4.Stacks433.Plane
local infixr:80 " ≫ᵣ₉ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F : Type} [Field F] (f : K₀ →+* F)

/-- 最後の対角係数を残し、残りを平方差にする。 -/
def rootPairs : Pairs (Kap15.coeff ((Family.inclusion f).comp f)) 0 7 := by
  let g := (Family.inclusion f).comp f
  let r (i) : fieldOfRoots f := ⟨Family.root f i,mem_root f i⟩
  have h (i) : r i ^ 2 = Family.inclusion f (weight f i) := by
    apply Subtype.ext
    exact root_sq f i
  have h₀ : r none ^ 2 = -1 := by
    rw [h,show weight f none = -1 from rfl,map_neg,map_one]
  have hs (i : Fin 15) : r (some i) ^ 2 = Kap15.coeff g i := h (some i)
  let e : (Fin 7 ⊕ Fin 7) ⊕ Unit ≃ Fin 15 := Fintype.equivOfCardEq (by decide)
  let a (i : Fin 7) := e (.inl (.inl i))
  let b (i : Fin 7) := e (.inl (.inr i))
  let z := e (.inr ())
  let l (i) : Lin (fieldOfRoots f) := r (some (a i)) • LinearMap.proj (a i)
  let m (i) : Lin (fieldOfRoots f) := (r none * r (some (b i))) • LinearMap.proj (b i)
  refine ⟨fun _ => Kap15.coeff g z,fun _ => Kap15.coeff_ne g z,fun _ => LinearMap.proj z,
    fun i => l i + m i,fun i => l i - m i,?_⟩
  intro x
  change Diag (Kap15.coeff g) x = _
  rw [Diag,QuadraticMap.weightedSumSquares_apply,← Equiv.sum_comp e,
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit),
    Fintype.sum_unique (ι:=Fin 1),← Finset.sum_add_distrib,add_comm]
  simp only [smul_eq_mul,← _root_.sq,LinearMap.proj_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.add_apply,LinearMap.sub_apply,← sq_sub_sq]
  simp only [l,m,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,mul_pow,h₀,hs,
    one_mul,neg_mul,sub_neg_eq_add,a,b]

/-- H4 で固定した分裂体の任意の滑らかな源から出発する。
基底変換、切断、基本類・二補正の移送は同一の源を使う。 -/
theorem split_incidence (W : Source (proj ((Family.inclusion f).comp f))) :
    let b := (Family.inclusion f).comp f
    let j := Axes.inclusion (fieldOfRoots f)
    let g := j.comp b
    letI := charZero_stage g
    ∃ (W' : Source (proj g)) (u : W'.Y ⟶ W.Y),
      IsPullback u W'.f W.f (modelMap b j rfl) ∧ W'.dim = W.dim ∧
      baseRes b j 0 (sendAt 0 W (prime 0 (genericPoint W.Y))) =
        sendAt 0 W' (prime 0 (genericPoint W'.Y)) ∧
      baseRes b j 0 (sendAt 0 W (TowerNine.firstClass b W)) =
        sendAt 0 W' (TowerNine.firstClass g W') ∧
      baseRes b j 0 (sendAt 0 W (TowerNine.secondClass b W)) =
        sendAt 0 W' (TowerNine.secondClass g W') ∧
      let V := composite W' (crossed (bundle g) W')
      let L := (hyperplane g).pull (EulerGeometry.across (bundle g) W')
      let h := c₁ V 0 L ^ 7
      Bertini.Generated L ∧
        (h = 0 ∨ ∃ (B : Source (proj g)) (i : B.Y ⟶ V.Y), ∃ _ : IsClosedImmersion i,
          i ≫ᵣ₉ V.f = B.f ∧ V.dim = B.dim + 7 ∧
          (2 : ℤ) • closedPush i 0 (prime 0 (genericPoint B.Y)) = h (prime 0 (genericPoint V.Y)) ∧
          ∃ z : CH V.Y 0, (2 : ℤ) • closedPush i 0 (TowerNine.firstClass g B) =
            h (TowerNine.firstClass g V) + (4 : ℤ) • z) := by
  let b := (Family.inclusion f).comp f
  let j := Axes.inclusion (fieldOfRoots f)
  obtain ⟨W',u,sq,hd⟩ := move_source b W
  exact ⟨W',u,sq,hd,move_top b j W W' sq,move_first b j W W' sq,move_second b j W W' sq,
    incidence b (rootPairs f) W W' sq⟩

#check rootPairs
#print axioms rootPairs
#check split_incidence
#print axioms split_incidence
end H4.Stacks433.Plane
end
