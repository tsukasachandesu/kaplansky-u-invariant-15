import H4EulerSpreadIdeal
import H4FlagCycles

/-! # 滑らかな零スキームの整数 Chow 類 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini IsLocalRing
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open LocalCut A5.Conormal Hironaka
open scoped Classical
variable {X Y : Scheme.{0}} {ι : Type} {L : Line X} {s : ι → Values X} {g : Y ⟶ X}
open Work.T06
variable {K : Type} [Field K] [Infinite K] [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] {p : X ⟶ Spec (.of K)} [Smooth p]

theorem IsZeroScheme.cycle [Fintype ι] [IsClosedImmersion g] (h : IsZeroScheme g s)
    (hs : ∀ i, L.IsSection (s i)) (u : QuasiProjective p) (q : Y ⟶ Spec (.of K))
    [Smooth q] (dim : (Order.height (genericPoint X)).toNat =
      (Order.height (genericPoint Y)).toNat + Fintype.card ι) (dg : DivisorCriterion g) (m : ℤ) :
    (first L u m ^ Fintype.card ι) (prime m (genericPoint X)) =
      properPush g dg m (prime m (genericPoint Y)) := by
  have hw (l : List ι) : Euler.word u (fun _ => L) m l = first L u m ^ l.length := by
    induction l with
    | nil => rw [List.length_nil,pow_zero]; rfl
    | cons i l ih => rw [Euler.word_cons,ih,List.length_cons,pow_succ']
  have hd (l : List ι) : (l.map fun _ => (1 : ℕ)).prod = 1 := by
    induction l <;> simp_all only [List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,one_mul]
  have hz : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  have hg := (genericPoint_spec Y).image g.continuous
  rw [Set.image_univ,hz.closure_eq] at hg
  have eq := (h.regular hs p q dim).formula u (fun _ => L) hs hz (fun _ => Nat.one_pos) m
  rw [hw,Finset.length_toList,Finset.card_univ,hd,Nat.cast_one,one_smul,
    Flag.components_of_generic hg] at eq
  rw [eq,show properPush g dg m (prime m (genericPoint Y)) =
    (residueDegree g (genericPoint Y) : ℤ) • prime m (g (genericPoint Y)) from
      properPush_single _ _ _ _,residueDegree_one,Nat.cast_one,one_zsmul]
  rfl

#print axioms IsZeroScheme.cycle

end H4.Stacks433.EulerGeometry.Spread
end
