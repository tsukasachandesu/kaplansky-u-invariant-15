import H4LowDimension

/-!
# 開集合で消えるサイクルの次数付き局所化

H4Cycles の主因子の定義と有限性を用いる。開部分での位数の比較には
AxiomMath/Stacks の LocalizationSequence.lean の方法を使う。
平坦な前埋め込みを扱うため、局所化による一般ファイバーにも適用できる。
余次元を固定するため、主因子の閉包を取ってから次数成分を選び出す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
namespace H4.Generic.Cycles.Low
open Product
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsPreimmersion j] [Flat j]
set_option maxHeartbeats 500000

omit [IsPreimmersion j] in
theorem generalization_mem {x : U} {z : X} (h : z ⤳ j x) : z ∈ Set.range j := by
  obtain ⟨t,_,e⟩ := Flat.generalizingMap j h
  exact ⟨t,e⟩

theorem flat_preimmersion_height (x : U) : Order.coheight (j x) = Order.coheight x := by
  have lt {a b : U} : j a < j b ↔ a < b :=
    and_congr j.isEmbedding.toIsInducing.specializes_iff
      (not_congr j.isEmbedding.toIsInducing.specializes_iff)
  refine (Order.coheight_eq_of_strictMono j (fun _ _ h => lt.mpr h) ?_ x).symm
  intro a b h
  obtain ⟨t,rfl⟩ := generalization_mem j (x := a) h.le
  exact ⟨t,lt.mp h,rfl⟩

theorem open_covBy {x y : U} : j y ⋖ j x ↔ y ⋖ x := by
  have lt {a b : U} : j a < j b ↔ a < b :=
    and_congr j.isEmbedding.toIsInducing.specializes_iff
      (not_congr j.isEmbedding.toIsInducing.specializes_iff)
  constructor
  · intro h
    exact ⟨lt.mp h.1,fun _ i k => h.2 (lt.mpr i) (lt.mpr k)⟩
  · intro h
    refine ⟨lt.mpr h.1,fun z i k => ?_⟩
    have mem : z ∈ Set.range j :=
      generalization_mem j (x := y) i.le
    obtain ⟨w,rfl⟩ := mem
    exact h.2 (lt.mp i) (lt.mp k)

omit [Flat j] in
theorem open_colength {x y : U} (h : x ⤳ y) (a : LocalRing (j y)) :
    colength h (closedStalk j y a) = colength (h.map j.continuous) a := by
  have hs : Function.Surjective (closedStalk j y) := j.stalkMap_surjective y
  unfold colength
  rw [← closed_vanishing j h, ← closed_coheight_comap _ hs]
  have hc := Ideal.comap_map_of_surjective (closedStalk j y) hs
    (Ideal.comap (closedStalk j y) (vanishing h) ⊔ Ideal.span {a})
  rw [Ideal.map_sup,Ideal.map_comap_of_surjective _ hs,Ideal.map_span,Set.image_singleton,
    sup_eq_left.mpr (le_trans (Ideal.comap_mono bot_le) le_sup_left :
      Ideal.comap (closedStalk j y) ⊥ ≤
        Ideal.comap (closedStalk j y) (vanishing h) ⊔ Ideal.span {a})] at hc
  exact congrArg Order.coheight hc

omit [Flat j] in
theorem open_order {x y : U} (h : x ⤳ y) (u : LocalRing (j x)) (r : ℤ) :
    HasOrder (h.map j.continuous) u r ↔ HasOrder h (closedStalk j x u) r := by
  constructor
  · rintro ⟨a,b,m,n,ha,hb,he,hm,hn,er⟩
    refine ⟨closedStalk j y a,closedStalk j y b,m,n,?_,?_,?_,
      (open_colength j h a).trans hm,(open_colength j h b).trans hn,er⟩
    · rw [← closed_natural]; exact ha.map _
    · rw [← closed_natural]; exact hb.map _
    · rw [← closed_natural, ← closed_natural, ← map_mul, ← map_sub]
      change ¬ IsUnit _
      rw [isUnit_map_iff]
      exact he
  · rintro ⟨a,b,m,n,ha,hb,he,hm,hn,er⟩
    have hs : Function.Surjective (closedStalk j y) := j.stalkMap_surjective y
    obtain ⟨a,rfl⟩ := hs a
    obtain ⟨b,rfl⟩ := hs b
    refine ⟨a,b,m,n,?_,?_,?_,(open_colength j h a).symm.trans hm,
      (open_colength j h b).symm.trans hn,er⟩
    · rw [← isUnit_map_iff (closedStalk j x),closed_natural]; exact ha
    · rw [← isUnit_map_iff (closedStalk j x),closed_natural]; exact hb
    · change ¬ IsUnit _
      rw [← isUnit_map_iff (closedStalk j x),map_sub,map_mul,closed_natural,closed_natural]
      exact he

def onOpen : Cycle X →+ Cycle U :=
  Finsupp.comapDomain.addMonoidHom j.isEmbedding.injective

theorem open_principal (z : Cycle X) (hz : Principal z) :
    onOpen j z = 0 ∨ Principal (onOpen j z) := by
  obtain ⟨x,u,hu,hs,he⟩ := hz
  by_cases hx : x ∈ Set.range j
  · obtain ⟨x,rfl⟩ := hx
    exact Or.inr ⟨x,closedStalk j x u,hu.map _,fun y hy => (open_covBy j).mp (hs (j y) hy),
      fun y h => (open_order j h.1.le _ _).mp (he (j y) ((open_covBy j).mpr h))⟩
  · left
    ext y
    by_contra h
    exact hx (generalization_mem j (x := y) (hs (j y) h).1.le)

omit [Flat j] in
theorem onOpen_single (x : U) (n : ℤ) :
    onOpen j (Finsupp.single (j x) n) = Finsupp.single x n := by
  classical
  ext y
  change Finsupp.single (j x) n (j y) = _
  simp [Finsupp.single_apply,j.isEmbedding.injective.eq_iff]

omit [Flat j] in
theorem onOpen_outside {x : X} (h : x ∉ Set.range j) (n : ℤ) :
    onOpen j (Finsupp.single x n) = 0 := by
  ext y
  exact Finsupp.single_eq_of_ne (show j y ≠ x from fun e => h ⟨y,e⟩)

def openChow (m : ℤ) : CH X m →+ CH U m :=
  QuotientAddGroup.map _ _ (onOpen j) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change onOpen j z ∈ relations U m
    rcases hz with hp | ⟨w,rfl⟩
    · rcases open_principal j z hp with e | h
      · rw [e]; exact (relations _ _).zero_mem
      · exact AddSubgroup.subset_closure (Or.inl h)
    · exact AddSubgroup.subset_closure (Or.inr ⟨onOpen j w,map_zsmul _ _ _⟩))

theorem openChow_cl (m : ℤ) (z : Cycle X) :
    openChow j m (cl m z) = cl m (onOpen j z) := rfl

theorem openChow_prime (m : ℤ) (y : U) :
    openChow j m (prime m (j y)) = prime m y := by
  rw [prime,openChow_cl,onOpen_single]; rfl

theorem openChow_boundary (m : ℤ) {x : X} (h : x ∉ Set.range j) :
    openChow j m (prime m x) = 0 := by
  rw [prime,openChow_cl,onOpen_outside _ h,map_zero]

variable [AlgebraicGeometry.IsNoetherian X]

theorem lift_open_principal (z : Cycle U) (hz : Principal z) :
    ∃ w : Cycle X, Principal w ∧ onOpen j w = z := by
  obtain ⟨x,u,hu,hs,he⟩ := hz
  obtain ⟨a,rfl⟩ := (show Function.Surjective (closedStalk j x) from j.stalkMap_surjective x) u
  have ha := (isUnit_map_iff (closedStalk j x) a).mp hu
  obtain ⟨w,hw,ho⟩ := finiteDivisors_of_noetherian X _ _ ha
  refine ⟨w,⟨j x,a,ha,hw,ho⟩,?_⟩
  ext y
  change w (j y) = z y
  by_cases h : y ⋖ x
  · exact order_unique h.1.le ((open_order j h.1.le _ _).mp (ho _ ((open_covBy j).mpr h))) (he y h)
  · rw [not_ne_iff.mp (fun hn => h ((open_covBy j).mp (hw (j y) hn))),
      not_ne_iff.mp (fun hn => h (hs y hn))]

theorem lift_open_relation (m : ℤ) (z : Cycle U) (hz : cl m z = 0) :
    ∃ w : Cycle X, cl m w = 0 ∧ onOpen j w = z := by
  have h : relations U m ≤ (relations X m).map (onOpen j) := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro t (hp | ⟨e,rfl⟩)
    · obtain ⟨d,hd,h⟩ := lift_open_principal j _ hp
      exact ⟨d,AddSubgroup.subset_closure (Or.inl hd),h⟩
    · refine ⟨m • closedCycle j e,AddSubgroup.subset_closure (Or.inr ⟨_,rfl⟩),?_⟩
      rw [map_zsmul]
      congr 1
      ext x
      exact Finsupp.mapDomain_apply j.isEmbedding.injective e x
  obtain ⟨w,hw,he⟩ := h ((QuotientAddGroup.eq_zero_iff _).mp hz)
  exact ⟨w,(QuotientAddGroup.eq_zero_iff _).mpr hw,he⟩

/-- 各素サイクルに対する次数付き局所化。境界上の計算を部分群 P にまとめる。 -/
theorem prime_mem_of_restriction (g : Graded X) {k : ℕ} {m : ℤ} (P : AddSubgroup (CH X m))
    (boundary : ∀ y : X, Order.coheight y = k → y ∉ Set.range j → prime m y ∈ P)
    (y : X) (hy : Order.coheight y = k)
    (vanish : ∀ t : U, j t = y → Order.coheight t = k → prime m t = 0) : prime m y ∈ P := by
  by_cases e : y ∈ Set.range j
  · obtain ⟨t,rfl⟩ := e
    obtain ⟨w,hw,he⟩ := lift_open_relation j m _ (vanish t rfl (by
      rwa [flat_preimmersion_height] at hy))
    let z := Finsupp.single (j t) (1 : ℤ) - part k w
    have hz : cl m z = prime m (j t) := by
      have hpart : cl m (part k w) = 0 := by
        change projectCH (uniform_of_dimension_formula g) m k (cl m w) = _
        rw [hw,map_zero]
      unfold z
      rw [map_sub,hpart,sub_zero]; rfl
    rw [← hz]
    refine of_primes _ _ fun x hx => boundary x ?_ ?_
    · by_contra h
      have ne : x ≠ j t := fun eq => h (eq.symm ▸ hy)
      exact hx (by simp [z,Finsupp.single_eq_of_ne ne,part_apply,h])
    · rintro ⟨x,rfl⟩
      have eq := DFunLike.congr_fun (he.trans (onOpen_single j t 1).symm) x
      change w (j x) = Finsupp.single (j t) 1 (j x) at eq
      apply hx
      simp only [z,Finsupp.sub_apply,part_apply,eq]
      split
      · exact sub_self _
      · next h =>
        have ne : j x ≠ j t := fun e => h (e.symm ▸ hy)
        rw [Finsupp.single_eq_of_ne ne,sub_zero]
  · exact boundary y hy e

theorem prime_mem_of_open (g : Graded X) {k : ℕ} {m : ℤ} (P : AddSubgroup (CH X m))
    (boundary : ∀ y : X, Order.coheight y = k → y ∉ Set.range j → prime m y ∈ P)
    (vanish : ∀ t : U, Order.coheight t = k → prime m t = 0)
    (y : X) (hy : Order.coheight y = k) : prime m y ∈ P :=
  prime_mem_of_restriction j g P boundary y hy (fun t _ => vanish t)

#print axioms prime_mem_of_open
end H4.Generic.Cycles.Low
end
