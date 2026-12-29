import H4Work06ToddLine

/-!
# 滑らかな切断を多重度つきサイクルで計算する

各成分の一般点で局所方程式が極大イデアルを生成する。
型 `Cut` に記録される互いに交わらない成分をすべて足す。空の切断も含む。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

abbrev point (c : Component p W) := c.i (genericPoint c.D.Y)

theorem cover (c : Component p W) : point c ⋖ genericPoint W.Y := by
  have := c.closed
  have e : Order.height (point c) + 1 = Order.height (genericPoint W.Y) := by
    rw [point,← H4.LM.height_closed,← ENat.natCast_toNat c.D.finiteDim,
      ← ENat.natCast_toNat W.finiteDim]
    exact_mod_cast c.codim
  have ne : point c ≠ genericPoint W.Y := by
    intro h
    rw [h] at e
    exact one_ne_zero (WithTop.add_left_cancel W.finiteDim (e.trans (add_zero _).symm))
  refine ⟨Low.strict_generic ne,fun z hz ht => ?_⟩
  have h := (add_le_add_left (Order.height_add_one_le hz) 1).trans (Order.height_add_one_le ht)
  rw [e] at h
  exact (not_lt_of_ge h) ((ENat.lt_add_one_iff W.finiteDim).mpr le_rfl)

private def primes (cs : List (Component p W)) : H4.Generic.Cycles.Cycle W.Y :=
  (cs.map fun c => Finsupp.single (point c) (1 : ℤ)).sum

private theorem outside (cs : List (Component p W)) (x : W.Y)
    (h : ∀ c ∈ cs, point c ≠ x) : primes cs x = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (Finsupp.single (point c) (1 : ℤ) + primes cs : H4.Generic.Cycles.Cycle W.Y) x = 0
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (h c (by simp)).symm,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),zero_add]

private theorem at_component {cs : List (Component p W)}
    (hd : cs.Pairwise (fun a b => Disjoint (Set.range a.i) (Set.range b.i)))
    {c : Component p W} (hc : c ∈ cs) : primes cs (point c) = 1 := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    obtain ⟨h,hd⟩ := List.pairwise_cons.mp hd
    change (Finsupp.single (point d) (1 : ℤ) + primes cs : H4.Generic.Cycles.Cycle W.Y) (point c) = 1
    rw [Finsupp.add_apply]
    have ne (b) (hb : b ∈ cs) : point b ≠ point d := by
      intro e
      exact Set.disjoint_left.mp (h b hb) (Set.mem_range_self _) (e ▸ Set.mem_range_self _ :
        point d ∈ Set.range b.i)
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [Finsupp.single_eq_same,outside cs _ ne,add_zero]
    · rw [Finsupp.single_eq_of_ne (ne _ hc),ih hd hc,zero_add]

theorem cut_cycle [AlgebraicGeometry.IsNoetherian W.Y]
    {s : H4.LM.Bertini.Values W.Y} (hs : l.IsSection s)
    (hu : IsUnit (s (genericPoint W.Y))) {cs : List (Component p W)}
    (hd : cs.Pairwise (fun a b => Disjoint (Set.range a.i) (Set.range b.i)))
    (supp : ∀ z, ¬IsUnit (s z) ↔ ∃ c ∈ cs, z ∈ Set.range c.i)
    (ker : ∀ c ∈ cs, ∀ x, RingHom.ker (c.i.stalkMap x).hom = Ideal.span {s (c.i x)}) :
    (T04.Surface.data hs _ hu).cycle =
      (cs.map fun c => Finsupp.single (point c) (1 : ℤ)).sum := by
  change _ = primes cs
  ext x
  by_cases hit : ∃ c ∈ cs, point c = x
  · obtain ⟨c,hc,rfl⟩ := hit
    have := c.closed
    have eq : Ideal.span {s (point c)} = IsLocalRing.maximalIdeal (LocalRing (point c)) :=
      (ker c hc _).symm.trans (IsLocalRing.ker_eq_maximalIdeal (K := c.D.Y.functionField)
        _ (c.i.stalkMap_surjective _))
    rw [CutData.atPoint _ (cover c),at_component hd hc]
    change ((colength (genericPoint_specializes (point c)) (s (point c))).toNat : ℤ) = 1
    rw [colength,Moving.vanishing_generic,sup_of_le_right bot_le,eq,Moving.maximal_colength]
    rfl
  rw [outside cs x (fun c hc e => hit ⟨c,hc,e⟩)]
  by_cases hx : x ⋖ genericPoint W.Y
  · have u : IsUnit (s x) := by
      by_contra bad
      obtain ⟨c,hc,y,rfl⟩ := (supp _).mp bad
      have le : c.i y ≤ point c := (genericPoint_specializes y).map c.i.continuous
      have back : point c ≤ c.i y := by
        by_contra hn
        exact hx.2 ⟨le,hn⟩ (cover c).1
      exact hit ⟨c,hc,(Specializes.antisymm le back).eq⟩
    have e : Ideal.span {(T04.Surface.data hs _ hu).eqn x} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr u
    rw [CutData.atPoint _ hx]
    simp [colength,e]
  · exact CutData.away _ hx

variable [Infinite k]

def c₁ (W : Source p) (m : ℤ) (l : Line W.Y) : AddMonoid.End (CH W.Y m) :=
  letI := source_noetherian p W
  first l W.qp m

theorem section_class (m : ℤ) {s : H4.LM.Bertini.Values W.Y} (hs : l.IsSection s)
    (hu : IsUnit (s (genericPoint W.Y))) :
    letI := source_noetherian p W
    c₁ W m l (prime m (genericPoint W.Y)) = cl m (T04.Surface.data hs _ hu).cycle := by
  have := source_noetherian p W
  obtain ⟨t,ht⟩ := coordinates l hs
  have e (z : W.Y) : t.eqn z = s z * ((l.frame z z)⁻¹).val := ht z z (l.mem z)
  have h : IsUnit (t.eqn (genericPoint W.Y)) := by rw [e]; exact hu.mul (Units.isUnit _)
  have eq : (t.data _ h).cycle = (T04.Surface.data hs _ hu).cycle := by
    apply CutData.change_equation
    intro z
    change Associated (t.eqn z) (s z)
    exact Associated.symm ⟨_,(e z).symm⟩
  unfold c₁ first
  rw [T04.first_prime,← (frames l).firstPrime_eq m t h,← eq]
  rfl

theorem section_sum (m : ℤ) (h : Cut p W l ds) :
    ∃ cs : List (Component p W), ds = cs.map (fun c => ⟨c.D,Line.pull c.i⟩) ∧
      c₁ W m l (prime m (genericPoint W.Y)) = (cs.map fun c => prime m (point c)).sum := by
  have := source_noetherian p W
  obtain ⟨s,cs,hs,hu,hd,supp,ker,rfl⟩ := h
  refine ⟨cs,rfl,?_⟩
  rw [section_class m hs hu,cut_cycle hs hu hd supp ker,AddMonoidHom.map_list_sum,List.map_map]
  rfl

theorem project (m : ℤ) (c : Component p W) (l : Line W.Y) (x : CH c.D.Y m) :
    letI := c.closed
    closedPush c.i m (c₁ c.D m (l.pull c.i) x) = c₁ W m l (closedPush c.i m x) := by
  have := c.closed
  have := source_noetherian p W
  have := source_noetherian p c.D
  have e : (c.i ≫ W.f ≫ p) = (c.D.f ≫ p) := by rw [← Category.assoc,c.overBase]
  have q : QuasiProjective (c.i ≫ W.f ≫ p) := e.symm ▸ c.D.qp
  have he : c₁ c.D m (l.pull c.i) = first (l.pull c.i) q m := by
    apply ext_prime
    intro t
    unfold c₁ first
    rw [T04.first_prime,T04.first_prime]
  rw [he]
  exact first_closed l W.qp m c.i q x

#print axioms cut_cycle
#print axioms section_sum
#print axioms project
end H4.Work.T06
end
