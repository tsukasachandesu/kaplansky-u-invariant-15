import H4SeedGrGysin

/-!
# 従属な次の列のサイクルと、六段の Euler 式の代表

従属な次の列のサイクルの類を、各段の全空間と一般ファイバーの間で計算する。
零切断の降下や Chern 作用を仮定せず、次数つきの代表を取る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

theorem stage_onto (n : ℕ) (hn : n ≤ 6) {d : ℕ}
    {y : CH (stage n hn).Y 0} (hy : y ∈ degree (stage n hn).Y 0 d) :
    ∃ x ∈ degree P 0 d, (stage n hn).ρ x = y := by
  induction n with
  | zero => exact ⟨y,hy,rfl⟩
  | succ n ih =>
    let k : I := ⟨n,by omega⟩
    let r := stage n (by omega)
    obtain ⟨b,hb,rfl⟩ := open_onto (j k r) hy
    obtain ⟨a,ha,rfl⟩ := total_onto (i:=k) r hb hn
    obtain ⟨x,hx,rfl⟩ := ih (by omega) ha
    exact ⟨x,hx,rfl⟩

theorem stage_degree (n : ℕ) (hn : n ≤ 6) {d : ℕ}
    {x : CH P 0} (hx : x ∈ degree P 0 d) :
    (stage n hn).ρ x ∈ degree (stage n hn).Y 0 d := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    let k : I := ⟨n,by omega⟩
    let r := stage n (by omega)
    obtain ⟨v,hv,e⟩ := total_degree (i:=k) r (ih (by omega)) hn
    refine ⟨onOpen (j k r) v,?_,?_⟩
    · intro t ht
      rw [← flat_preimmersion_height (j k r) t]
      exact hv _ ht
    · exact congrArg (openChow (j k r) 0) e

/-- 順像の計算に使う閉部分束の一般点。 -/
def dependentPoint (x : z.Y) : totalSpace i z := by
  have := (rankSub z).integral
  exact b i z (liftPoint (w i z) x)

theorem dependent_class (x : z.Y) :
    closedPush (b i z) 0 ((rankSub z).pull (prime 0 x)) = prime 0 (dependentPoint z x) := by
  have := (rankSub z).integral
  have e : (rankSub z).pull (prime 0 x) = prime 0 (liftPoint (w i z) x) :=
    pull_prime _ (conditions_of_geometricallyReduced _) x
  rw [e]
  exact closedPush_single _ _ _ _

theorem dependent_height (hi : i.val < 6) (x : z.Y) {d : ℕ} (hx : Order.coheight x = d) :
    Order.coheight (dependentPoint z x) = ((d + codim i : ℕ) : ℕ∞) := by
  have he := rankTotal z hi
  have hb := rankSub z
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (w i z)
  let s := z.down ≫ fieldMap
  have e := lift_dim (w i z) (conditions_of_geometricallyReduced _)
    (graded_of_finiteType (w i z ≫ s)) hx
  rw [dependentPoint,he.shift s hb (b i z),e,Nat.cast_add]

def eulerAt (hi : i.val < 6) (x : z.Y) := atZero z hi (dependentPoint z x)

theorem eulerAt_degree (hi : i.val < 6) (x : z.Y) {d : ℕ} (hx : Order.coheight x = d) :
    eulerAt z hi x ∈ degree z.Y 0 (d + codim i) :=
  (zero_representative z hi _).choose_spec.2.1 _ (dependent_height z hi x hx)

theorem eulerAt_formula (hi : i.val < 6) (x : z.Y) :
    closedPush (b i z) 0 ((rankSub z).pull (prime 0 x)) =
    (rankTotal z hi).pull (eulerAt z hi x) :=
  (dependent_class z x).trans (atZero_pull z hi _).symm

theorem eulerAt_cycles (hi : i.val < 6) (c : H4.Generic.Cycles.Cycle z.Y) :
    closedPush (b i z) 0 ((rankSub z).pull (cl 0 c)) =
    (rankTotal z hi).pull (linear (eulerAt z hi) c) := by
  have e : (closedPush (b i z) 0).comp ((rankSub z).pull.comp (cl 0)) =
      (rankTotal z hi).pull.comp (linear (eulerAt z hi)) := by
    apply Finsupp.addHom_ext
    intro x n
    simp only [AddMonoidHom.comp_apply,cl_single,linear_single,map_zsmul]
    exact congrArg (fun v => n • v) (eulerAt_formula z hi x)
  exact DFunLike.congr_fun e c

theorem eulerAt_kills (hi : i.val < 6) (h : Kills (atZero z hi)) :
    Kills (eulerAt z hi) := by
  obtain ⟨back,inv⟩ := (zero_descends_iff z hi).mp h
  intro c hc
  apply (rankTotal z hi).injective back inv
  rw [← eulerAt_cycles,cl_principal 0 hc,map_zero,map_zero,map_zero]

theorem euler_representative (i : I) (hi : i.val < 6) (x : P) :
    let r := stage i.val hi.le
    ∃ c : CH P 0, (∀ d : ℕ, Order.coheight x = d → c ∈ degree P 0 (d + codim i)) ∧
      closedPush (b i r) 0 ((rankSub r).pull (r.ρ (prime 0 x))) =
        (rankTotal r hi).pull (r.ρ c) := by
  let r := stage i.val hi.le
  have he := rankTotal (i:=i) r hi
  have hb := rankSub (i:=i) r
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i r)
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (w i r)
  let s := r.down ≫ fieldMap
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height P x)
  have hx : prime 0 x ∈ degree P 0 d := ⟨_,single_hom hd.symm,rfl⟩
  have hv : hb.pull (r.ρ (prime 0 x)) ∈ degree (sub i r) 0 d :=
    pull_graded (w i r) (conditions_of_geometricallyReduced _) (graded_of_finiteType (w i r ≫ s))
      (stage_degree _ _ hx)
  have hl := closedPush_degree (f:=b i r) (he.shift s hb (b i r)) hv
  obtain ⟨w',hw,ew⟩ := total_onto (i:=i) r hl hi
  obtain ⟨c,hc,ec⟩ := stage_onto i.val hi.le hw
  refine ⟨c,?_,?_⟩
  · intro n hn
    rw [← Nat.cast_injective (R:=ℕ∞) (hd.trans hn)]
    exact hc
  · rw [ec]; exact ew.symm

#print axioms eulerAt_cycles
#print axioms euler_representative
#print axioms eulerAt_kills
end H4.Work.T05.OnFiber
end
