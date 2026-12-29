import H4EulerIndexLines
import ThreeFlags

/-!
# Clifford 指数の下界を保って双曲対を取り出す

各段で実際の二次曲面の関数体を選び、残余の対角式にだけ
次のチャートを適用する。既に得た線形形式は係数拡大する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
attribute [local instance] noethStage stageIntegral rootsChar
variable {F K : Type} [Field F] [Field K]

open QuadraticMap
variable {m n h : ℕ} {a : V → F}

def original (f : K₀ →+* F) : Pairs (coeff f) 14 0 where
  d := coeff f
  hd := coeff_ne f
  z := fun i => LinearMap.proj i
  u := Fin.elim0
  v := Fin.elim0
  eqn x := by simp [Diag,weightedSumSquares_apply,_root_.sq]

theorem Pairs.step (p : Pairs a (m+2) n) [CharZero K] (b : F →+* K)
    (c : Fin (m+1) → K) (hc : ∀ i, c i ≠ 0) (hs : SplitsOne (n:=m) (b ∘ p.d) c) :
    Nonempty (Pairs (b ∘ a) m (n+1)) := by
  obtain ⟨e⟩ := hs
  let w := LinearMap.pi (fun i => extend b (p.z i))
  let l := e.toLinearEquiv.toLinearMap.comp w
  let z : Fin (m+1) → Lin K := fun i =>
    (LinearMap.proj i).comp ((LinearMap.fst K _ _).comp l)
  let u : Lin K := (LinearMap.fst K K K).comp ((LinearMap.snd K _ _).comp l)
  let v : Lin K := (LinearMap.snd K K K).comp ((LinearMap.snd K _ _).comp l)
  refine ⟨c,hc,z,Matrix.vecCons u (fun i => extend b (p.u i)),
    Matrix.vecCons v (fun i => extend b (p.v i)),?_⟩
  intro x
  have hx : (∑ i, c i * z i x ^ 2) + u x * v x =
      ∑ i, b (p.d i) * extend b (p.z i) x ^ 2 := by
    simpa only [Kap15.addPlane,prod_apply,PfTenKNWittSplitting.hyperbolicPlane_apply,
      Diag,weightedSumSquares_apply,smul_eq_mul,Function.comp_apply,_root_.sq,
      l,w,z,u,v,LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.proj_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,LinearEquiv.coe_coe,IsometryEquiv.coe_toLinearEquiv]
      using e.map_app (w x)
  rw [p.diagonal b,p.over_apply,Fin.sum_univ_succ (n:=n),← hx,add_assoc]
  rfl

theorem add_pair {f : K₀ →+* F} (p : Pairs (coeff f) (m+2) n)
    (hi : IndexBound F h (EvenAlg (coeff f))) (le : 2*h ≤ m) :
    ∃ (K : Type) (_ : Field K) (b : F →+* K), IndexBound K h (EvenAlg (coeff (b.comp f))) ∧
      Nonempty (Pairs (coeff (b.comp f)) m (n+1)) := by
  have := charZero_stage f
  obtain ⟨K,_,b,c,hb,hc,e⟩ := chart_exists (m:=m) p.d p.hd
  have := charZero_stage (b.comp f)
  refine ⟨K,_,b,?_,p.step b c hc e⟩
  have d := hb.bound (n:=7) (coeff f) (coeff_ne f) hi
  rw [List.foldl_cons,List.foldl_nil,nextExponent,if_pos (by omega)] at d
  exact d

#print axioms original
#print axioms add_pair


theorem partial_split (f : K₀ →+* F) (hi : IndexBound F h (EvenAlg (coeff f)))
    (m n : ℕ) (dims : m + 2*n = 14) (le : 2*h ≤ m) :
    ∃ (K : Type) (_ : Field K) (b : F →+* K), IndexBound K h (EvenAlg (coeff (b.comp f))) ∧
      Nonempty (Pairs (coeff (b.comp f)) m n) := by
  induction n generalizing m with
  | zero =>
    have : m = 14 := by omega
    subst m
    exact ⟨F,_,RingHom.id F,hi,⟨original f⟩⟩
  | succ n ih =>
    obtain ⟨E,_,u,he,⟨p⟩⟩ := ih (m+2) (by omega) (by omega)
    obtain ⟨K,_,b,hk,hp⟩ := add_pair p he le
    exact ⟨K,_,b.comp u,hk,hp⟩

def EvenFrom (f : K₀ →+* F) (k : ℕ) : Prop :=
  ∀ i, k ≤ i → ∀ x, ∃ y, Q f i x = (2 : ℤ) • y

theorem retain (f : K₀ →+* F) (hi : IndexBound F h (EvenAlg (coeff f))) (le : h ≤ 6) :
    ∃ (K : Type) (_ : Field K) (b : F →+* K), IndexBound K h (EvenAlg (coeff (b.comp f))) ∧
      EvenFrom (b.comp f) (h+2) := by
  obtain ⟨K,_,b,hk,⟨p⟩⟩ := partial_split f hi (2*h) (6-h+1) (by omega) le_rfl
  refine ⟨K,_,b,hk,?_⟩
  intro i hi x
  exact (reduce_exact 2 _).mp (partial_even _ p i (by omega) x)

theorem tower_eighth {f : K₀ →+* F} (hist : Reached F f) :
    ∃ (K : Type) (_ : Field K) (b : F →+* K), IndexBound K 6 (EvenAlg (coeff (b.comp f))) ∧
      EvenFrom (b.comp f) 8 := by
  have := charZero_stage f
  exact retain f ((index_tower hist).bound (coeff_ne f)) le_rfl

#print axioms partial_split
#print axioms retain
#print axioms tower_eighth

end H4.Stacks433.Two.Ground.Rational
end
