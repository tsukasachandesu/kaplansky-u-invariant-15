import H4Work05Parity

/-! # 支持の局所化と法 2 の六段帰納法 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Parity
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000


variable {i : I} {a : Level i.val} (z : StageOver a)
    (hi : i.val < 6) (u : Op P)

def Spans (u : Op P) (d : ℕ) : Prop :=
  ∀ x ∈ degree P 0 d, reduce 2 x ∈ (products u d).map (reduce 2)

theorem prime_as_push (prev : Onto z.ρ) (t : sub i z) (n : ℕ)
    (hn : (n : ℕ∞) = Order.coheight t) :
    ∃ x ∈ degree P 0 n, push i z x = prime 0 (b i z t) := by
  have hb := rankSub z
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (w i z)
  let s := z.down ≫ fieldMap
  have gb := graded_of_finiteType (w i z ≫ s)
  have ht : prime 0 t ∈ degree (sub i z) 0 n := ⟨_,single_hom hn.symm,rfl⟩
  obtain ⟨v,hv,ev⟩ : ∃ v ∈ degree z.Y 0 n, hb.pull v = prime 0 t :=
    pull_onto (w i z) (conditions_of_geometricallyReduced _) gb hb.affine ht
  obtain ⟨x,hx,rfl⟩ := prev.2 hv
  refine ⟨x,hx,?_⟩
  change closedPush (b i z) 0 (hb.pull (z.ρ x)) = _
  rw [ev]
  exact closedPush_single _ _ _ _

theorem push_image (bd : Boundary z hi u) (n : ℕ) (hd : n + codim i ≤ 8)
    (gen : Spans u n) (x : CH P 0) (hx : x ∈ degree P 0 n) :
    reduce 2 (push i z x) ∈ image u (n + codim i) (ambientPull i z hi) := by
  let N := image u (n + codim i) (ambientPull i z hi)
  have inc : products u n ≤ N.comap ((reduce 2).comp (push i z)) :=
    (AddSubgroup.closure_le _).mpr (fun y hy => bd n hd y hy)
  obtain ⟨r,hr,er⟩ := gen x hx
  rw [← mod_map (push i z) er]
  exact inc hr

theorem height_shift (hi : i.val < 6) (t : sub i z) :
    Order.coheight (b i z t) = Order.coheight t + (codim i : ℕ∞) := by
  have he := rankTotal z hi
  have hb := rankSub z
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (w i z)
  let s := z.down ≫ fieldMap
  exact he.shift s hb (b i z) t

private theorem add_equal {v w : ℕ∞} {n k d : ℕ}
    (e : v = w + (k : ℕ∞)) (a : (n : ℕ∞) = w) (b : v = d) : n+k=d := by
  rw [← a,← Nat.cast_add,b] at e
  exact_mod_cast e.symm

private theorem of_primes_mod {X : Scheme.{0}} (N : AddSubgroup (CH X 2))
    (c : H4.Generic.Cycles.Cycle X)
    (each : ∀ y, c y ≠ 0 → reduce 2 (prime 0 y) ∈ N) : reduce 2 (cl 0 c) ∈ N :=
  by
    have e : c = ∑ t ∈ c.support, Finsupp.single t (c t) := (Finsupp.sum_single c).symm
    rw [e,map_sum,map_sum]
    refine N.sum_mem fun t ht => ?_
    rw [cl_single,map_zsmul]
    exact N.zsmul_mem (each t (Finsupp.mem_support_iff.mp ht)) _

theorem supported_image (prev : Onto z.ρ) (bd : Boundary z hi u)
    (d : ℕ) (hd : d ≤ 8) (lower : ∀ n, n < d → Spans u n)
    (c : H4.Generic.Cycles.Cycle (totalSpace i z)) (hc : Homogeneous d c)
    (supp : ∀ t, c t ≠ 0 → t ∉ Set.range (j i z)) :
    reduce 2 (cl 0 c) ∈ image u d (ambientPull i z hi) := by
  apply of_primes_mod
  intro y hy
  obtain ⟨t,et⟩ := outside z _ (supp y hy)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (finite_height (sub i z) t)
  have et' : Order.coheight (b i z t) = (d : ℕ∞) := by rw [et]; exact hc y hy
  have nd : n + codim i = d := add_equal (height_shift z hi t) hn et'
  obtain ⟨x,hx,e⟩ := prime_as_push z prev t n hn
  have e' : push i z x = prime 0 y := by rw [e,et]
  have nd' : n < d := by rw [← nd]; exact Nat.lt_add_of_pos_right (codim_pos i)
  have mm := push_image z hi u bd n (nd.le.trans hd) (lower n nd') x hx
  rw [e',nd] at mm
  exact mm

def Controlled {X : Scheme.{0}} (u : Op P) (d : ℕ) (f : CH P 0 →+ CH X 0) : Prop :=
  ∀ x ∈ degree P 0 d, reduce 2 (f x) = 0 → reduce 2 x ∈ (products u d).map (reduce 2)

theorem step_control (prev : Onto z.ρ) (ker : Kernel z hi u) (bd : Boundary z hi u)
    (d : ℕ) (pos : 0 < d) (hd : d ≤ 8) (lower : ∀ n, n < d → Spans u n)
    (ih : Controlled u d z.ρ) : Controlled u d (nextPull z hi) := by
  intro x hx hnext
  let g := ambientPull i z hi x
  have hg : g ∈ degree (totalSpace i z) 0 d := total_degree z (prev.1 hx) hi
  have gn := uniform_of_dimension_formula (graded_of_finiteType ((advance z hi).down ≫ fieldMap))
  obtain ⟨v,hv,ev⟩ := (reduce_exact_degree gn 2 _ ((next_onto z hi prev).1 hx)).mp hnext
  obtain ⟨w,hw,ew⟩ := open_onto (j i z) hv
  have hopen : openChow (j i z) 0 (g - (2 : ℤ) • w) = 0 := by
    rw [map_sub,map_zsmul,ew]
    exact sub_eq_zero.mpr ev
  obtain ⟨c,hc,ec,supp⟩ := supported (total_graded z hi) (j i z)
    ((degree _ 0 d).sub_mem hg ((degree _ 0 d).zsmul_mem hw (2 : ℤ))) hopen
  have ha := supported_image z hi u prev bd d hd lower c hc supp
  rw [ec,map_sub,(reduce_exact 2 _).mpr ⟨w,rfl⟩,sub_zero] at ha
  obtain ⟨y,hy,ey⟩ := ha
  have hm := (degree P 0 d).sub_mem hx (products_degree u d hy)
  have hk : reduce 2 ((rankTotal z hi).pull (z.ρ (x-y))) = 0 := by
    change reduce 2 (ambientPull i z hi (x-y)) = 0
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr ey.symm
  obtain ⟨t,ht,et⟩ := ker d pos hd _ (prev.1 hm) hk
  have hh := (degree P 0 d).sub_mem hm (products_degree u d ht)
  have eq : reduce 2 (z.ρ ((x-y)-t)) = 0 := by
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr et.symm
  have hx' := ih _ hh eq
  let N := (products u d).map (reduce 2)
  have hy' : reduce 2 y ∈ N := ⟨_,hy,rfl⟩
  have ht' : reduce 2 t ∈ N := ⟨_,ht,rfl⟩
  rw [map_sub,map_sub] at hx'
  simpa only [sub_add_cancel] using N.add_mem (N.add_mem hx' ht') hy'

theorem mod_two (h : Tests u) (d : ℕ) (hd : d ≤ 8) : Spans u d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      intro x hx
      exact ⟨x,zero_degree _ hx,rfl⟩
    have lower : ∀ n, n < d → Spans u n := fun n hn => ih n hn (by omega)
    have allStages (n : ℕ) (hn : n ≤ 6) : Controlled u d (stage n hn).ρ := by
      induction n with
      | zero =>
        intro x _ hx
        change reduce 2 x = 0 at hx
        rw [hx]; exact AddSubgroup.zero_mem _
      | succ n prev =>
        let k : I := ⟨n,by omega⟩
        obtain ⟨ker,bd⟩ := h k hn
        exact step_control (i:=k) _ hn u (stage_surj n (by omega)) ker bd d (by omega)
          hd lower (prev (by omega))
    intro x hx
    apply allStages 6 le_rfl _ hx
    have hx' := stage_degree 6 le_rfl hx
    have van : ∀ y ∈ degree (stage 6 le_rfl).Y 0 d, reduce 2 y = 0 := by
      rw [terminal_vanishing d (by omega)]
      exact fun y hy => (congrArg (reduce 2) (AddSubgroup.mem_bot.mp hy)).trans (map_zero _)
    exact van _ hx'

theorem initial_span (h : Tests u) :
    H4.LM.Truncated.Operators.InitialSpan (quotientChern (chern u)) :=
  ⟨lift_eight u 2 (mod_two u h 2 (by decide)),lift_eight u 5 (mod_two u h 5 (by decide)),
    lift_eight u 8 (mod_two u h 8 le_rfl)⟩

#print axioms initial_span
end H4.Work.T05.OnFiber.Parity
end
