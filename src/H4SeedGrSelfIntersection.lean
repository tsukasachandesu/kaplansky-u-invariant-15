import H4SeedGrEuler
import H4SeedGrChowLocal

/-!
# 零切断から各段の商の最高次作用を作る

全空間で主因子が消えれば、基底側の Euler 作用は閉部分束の順像を
零切断で戻して定まる。特に第 0 段では基底が P 自身なので比較は不要。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

def capTop (hi : i.val < 6) (h : Kills (atZero z hi)) : CH z.Y 0 →+ CH z.Y 0 :=
  descend (eulerAt z hi) (eulerAt_kills z hi h) (fun x => zero_zsmul x)

theorem capTop_formula (hi : i.val < 6) (h : Kills (atZero z hi)) (v : CH z.Y 0) :
    closedPush (b i z) 0 ((rankSub z).pull v) = (rankTotal z hi).pull (capTop z hi h v) := by
  obtain ⟨c,rfl⟩ := cl_surj 0 v
  exact eulerAt_cycles z hi c

theorem capTop_degree (hi : i.val < 6) (h : Kills (atZero z hi)) {n : ℕ} {v : CH z.Y 0}
    (hv : v ∈ degree z.Y 0 n) : capTop z hi h v ∈ degree z.Y 0 (n + codim i) := by
  obtain ⟨c,hc,rfl⟩ := hv
  have e : c = ∑ t ∈ c.support, Finsupp.single t (c t) := (Finsupp.sum_single c).symm
  change capTop z hi h (cl 0 c) ∈ _
  rw [e,map_sum,map_sum]
  apply AddSubgroup.sum_mem
  intro t ht
  rw [cl_single,map_zsmul,capTop,descend_prime]
  exact AddSubgroup.zsmul_mem _ (eulerAt_degree z hi t (hc _ (Finsupp.mem_support_iff.mp ht))) _

theorem capTop_unique (hi : i.val < 6) (h : Kills (atZero z hi)) (v y : CH z.Y 0)
    (e : closedPush (b i z) 0 ((rankSub z).pull v) = (rankTotal z hi).pull y) :
    capTop z hi h v = y := by
  obtain ⟨r,hr⟩ := (zero_descends_iff z hi).mp h
  apply (rankTotal z hi).injective r hr
  exact (capTop_formula z hi h v).symm.trans e

/-- 上で構成した各段の作用を一般ファイバー上の作用と比較する式。 -/
theorem top_iff (hi : i.val < 6) (h : Kills (atZero z hi)) (u : Op P) :
    Top z hi u ↔ (capTop z hi h).comp z.ρ = z.ρ.comp (u (codim i)) := by
  constructor
  · intro H
    exact ext_prime (fun x => capTop_unique z hi h _ _ (H x))
  · intro e x
    exact (capTop_formula z hi h _).trans (congrArg (rankTotal z hi).pull
      (DFunLike.congr_fun e (prime 0 x)))

/-- すべての主因子についての降下。各点の近傍への制限は zero_near で証明済み。 -/
def PrincipalDescent : Prop :=
  ∀ (k : I) (hk : k.val < 6), Kills (atZero (i:=k) (stage k.val hk.le) hk)

def sixth (h : PrincipalDescent) : CH P 0 →+ CH P 0 :=
  capTop (i:=0) firstStage (by decide) (h 0 (by decide))

def withSixth (h : PrincipalDescent) (u : Op P) : Op P :=
  fun n => if n = 6 then sixth h else u n

theorem first_top (h : PrincipalDescent) (u : Op P) :
    Top (i:=0) firstStage (by decide) (withSixth h u) := by
  intro x
  have e : withSixth h u (codim 0) = sixth h := if_pos rfl
  rw [e]
  exact capTop_formula (i:=0) firstStage (by decide) (h 0 (by decide)) (prime 0 x)

/-- 残り五段だけで比較を使う。 -/
theorem six_laws (h : PrincipalDescent) {u : Op P}
    (higher : ∀ (k : I) (hk : k.val < 6), 0 < k.val →
      Top (i:=k) (stage k.val hk.le) hk u) :
    Laws (withSixth h u) := by
  intro k hk
  refine ⟨(zero_descends_iff _ _).mp (h k hk),?_⟩
  by_cases h0 : k = 0
  · subst k
    exact first_top h u
  · have pos : 0 < k.val := Nat.pos_of_ne_zero (fun e => h0 (Fin.ext e))
    have ne : codim k ≠ 6 := by rw [Diagonal.codim,if_pos hk]; omega
    intro x
    rw [withSixth,if_neg ne]
    exact higher k hk pos x

#print axioms capTop_formula
#print axioms first_top
#print axioms six_laws
end H4.Work.T05.OnFiber
end
