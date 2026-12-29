import H4Work05FiberCuts

/-!
# 六段の零切断をサイクル上で構成する

各素サイクルを同じ余次元の類へ戻す。全ファイバーの閉包では元の
素サイクルを取るように正規化する。引き戻した有理同値は消える。
全空間の任意の主因子についての降下は別途必要になる。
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

theorem total_graded (hi : i.val < 6) : Graded (totalSpace i z) := by
  have := (rankTotal z hi).integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  exact graded_of_finiteType (q i z ≫ z.down ≫ fieldMap)

theorem total_onto {d : ℕ} {v : CH (totalSpace i z) 0}
    (h : v ∈ degree (totalSpace i z) 0 d) (hi : i.val < 6) :
    ∃ w ∈ degree z.Y 0 d, (rankTotal z hi).pull w = v := by
  have := (rankTotal z hi).integral
  exact pull_onto (q i z) (conditions_of_geometricallyReduced _) (total_graded z hi)
    (rankTotal z hi).affine h

theorem total_degree {d : ℕ} {v : CH z.Y 0}
    (h : v ∈ degree z.Y 0 d) (hi : i.val < 6) :
    (rankTotal z hi).pull v ∈ degree (totalSpace i z) 0 d := by
  have := (rankTotal z hi).integral
  exact pull_graded (q i z) (conditions_of_geometricallyReduced _) (total_graded z hi) h

theorem zero_representative (hi : i.val < 6) (t : totalSpace i z) :
    ∃ w : CH z.Y 0, (rankTotal z hi).pull w = prime 0 t ∧
      (∀ d : ℕ, Order.coheight t = d → w ∈ degree z.Y 0 d) ∧
      (∀ y : z.Y, (rankTotal z hi).pull (prime 0 y) = prime 0 t →
        q i z t = y → Order.coheight t = Order.coheight y → w = prime 0 y) := by
  classical
  let p := q i z
  have := (rankTotal z hi).integral
  by_cases h : (rankTotal z hi).pull (prime 0 (p t)) = prime 0 t ∧
      Order.coheight t = Order.coheight (p t)
  · exact ⟨_,h.1,fun _ hd => ⟨_,single_hom (h.2.symm.trans hd),rfl⟩,
      fun y _ e _ => congrArg (prime 0) e⟩
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height _ t)
  obtain ⟨w,hw,he⟩ := total_onto z (d:=d) (v:=prime 0 t) ⟨_,single_hom hd.symm,rfl⟩ hi
  refine ⟨w,he,?_,?_⟩
  · intro n hn
    rw [← Nat.cast_injective (R:=ℕ∞) (hd.trans hn)]
    exact hw
  · rintro y e rfl h'
    exact (h ⟨e,h'⟩).elim

def atZero (hi : i.val < 6) (t : totalSpace i z) : CH z.Y 0 :=
  (zero_representative z hi t).choose

theorem atZero_pull (hi : i.val < 6) (t : totalSpace i z) :
    (rankTotal z hi).pull (atZero z hi t) = prime 0 t :=
  (zero_representative z hi t).choose_spec.1

theorem atZero_full (hi : i.val < 6) (y : z.Y) :
    have := (rankTotal z hi).integral
    atZero z hi (liftPoint (q i z) y) = prime 0 y := by
  have := (rankTotal z hi).integral
  refine (zero_representative z hi _).choose_spec.2.2 y
    (pull_prime (q i z) (conditions_of_geometricallyReduced _) y) (projection _ _) ?_
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height _ y)
  rw [← hd]
  exact lift_dim (q i z) (conditions_of_geometricallyReduced _) (total_graded z hi) hd.symm

theorem atZero_cycles (hi : i.val < 6) (c : H4.Generic.Cycles.Cycle (totalSpace i z)) :
    (rankTotal z hi).pull (linear (atZero z hi) c) = cl 0 c := by
  have e : (rankTotal z hi).pull.comp (linear (atZero z hi)) = cl 0 := by
    apply Finsupp.addHom_ext
    intro x n
    rw [AddMonoidHom.comp_apply,linear_single,map_zsmul,atZero_pull,cl_single]
  exact DFunLike.congr_fun e c

theorem zero_on_pullback (hi : i.val < 6) (c : H4.Generic.Cycles.Cycle z.Y) :
    have := (rankTotal z hi).integral
    linear (atZero z hi) (H4.LM.BaseChange.pullCycle (q i z) c) = cl 0 c := by
  have := (rankTotal z hi).integral
  have e : (linear (atZero z hi)).comp (H4.LM.BaseChange.pullCycle (q i z)) = cl 0 := by
    rw [pull_eq]
    apply Finsupp.addHom_ext
    intro x n
    change linear _ (Finsupp.mapDomain _ _) = _
    rw [Finsupp.mapDomain_single,linear_single,atZero_full,cl_single]
  exact DFunLike.congr_fun e c

theorem zero_principal_pullback (hi : i.val < 6) {c : H4.Generic.Cycles.Cycle z.Y}
    (hc : Principal c) :
    have := (rankTotal z hi).integral
    linear (atZero z hi) (H4.LM.BaseChange.pullCycle (q i z) c) = 0 :=
  (zero_on_pullback z hi c).trans (cl_principal _ hc)

theorem zero_descends_iff (hi : i.val < 6) :
    Kills (atZero z hi) ↔ LeftInverse z hi := by
  have := (rankTotal z hi).integral
  constructor
  · intro h
    refine ⟨descend _ h (fun x => zero_zsmul x),fun y => ?_⟩
    have e : (rankTotal z hi).pull (prime 0 y) = prime 0 (liftPoint (q i z) y) :=
      pull_prime _ (conditions_of_geometricallyReduced _) y
    rw [e,descend_prime,atZero_full]
  · rintro ⟨r,hr⟩ c hc
    apply (rankTotal z hi).injective r hr
    rw [map_zero,atZero_cycles,cl_principal _ hc]

#print axioms zero_on_pullback
#print axioms atZero_cycles
#print axioms zero_descends_iff
end H4.Work.T05.OnFiber
end
