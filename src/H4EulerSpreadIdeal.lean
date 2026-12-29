import H4EulerSpreadParameter
import H4EulerLocalComponents
import H4A5FiberIdeal
import H4A3LocalFrames

/-! # 任意の試験スキーム上の消滅条件から茎の定義イデアルを復元する -/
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

/-- 任意の射で引き戻した切断が零になることによる特徴付け。 -/
def IsZeroScheme (g : Y ⟶ X) (s : ι → Values X) : Prop :=
  ∀ ⦃T : Scheme.{0}⦄ (r : T ⟶ X),
    (∃ u : T ⟶ Y, u ≫ₘ g = r) ↔ ∀ i t, (r.stalkMap t).hom (s i (r t)) = 0

theorem IsZeroScheme.lies (h : IsZeroScheme g s) (hs : ∀ i, L.IsSection (s i))
    (x : X) (I : Ideal (LocalRing x)) (hI : I ≠ ⊤) (hz : ∀ i, s i x ∈ I) : Lies g x I := by
  let P := fun (w : X) (J : Ideal (LocalRing w)) => (∀ i, s i w ∈ J) → Lies g w J
  suffices ∀ (R : CommRingCat.{0}) [IsLocalRing R] (f : Spec R ⟶ X),
      P (f (center R)) (RingHom.ker (f.stalkMap (center R)).hom) from
    local_test P this x I hI hz
  intro R inst f hf
  have van : ∀ i t, (f.stalkMap t).hom (s i (f t)) = 0 := by
    intro i t
    have e := Work.T04.Surface.span_germ (Homogeneous.section_read (hs i) f)
      (show t ⤳ center R from specializes_closedPoint t)
    rw [RingHom.mem_ker.mp (hf i),map_zero,Ideal.span_singleton_eq_bot.mpr rfl] at e
    exact Ideal.span_singleton_eq_bot.mp e.symm
  obtain ⟨u,rfl⟩ := (h f).mpr van
  refine ⟨u (center R),rfl,?_⟩
  change RingHom.ker (g.stalkMap (u (center R))).hom ≤ _
  rw [Scheme.Hom.stalkMap_comp]
  intro a ha
  exact RingHom.mem_ker.mpr ((congrArg (u.stalkMap (center R)).hom (RingHom.mem_ker.mp ha)).trans
    (map_zero _))

theorem IsZeroScheme.zero (h : IsZeroScheme g s) (i : ι) (y : Y) :
    (g.stalkMap y).hom (s i (g y)) = 0 :=
  (h g).mp ⟨𝟙 _,Category.id_comp _⟩ i y

theorem IsZeroScheme.support (h : IsZeroScheme g s) (hs : ∀ i, L.IsSection (s i)) (x : X) :
    x ∈ Set.range g ↔ ∀ i, ¬ IsUnit (s i x) := by
  constructor
  · rintro ⟨y,rfl⟩ i u
    exact (u.map (g.stalkMap y).hom).ne_zero (h.zero i y)
  · intro z
    obtain ⟨y,e,-⟩ := h.lies hs x (maximalIdeal _) (maximalIdeal.isMaximal _).ne_top
      (fun i => (mem_maximalIdeal _).mpr (z i))
    exact ⟨y,e⟩

theorem IsZeroScheme.ideal [IsClosedImmersion g] (h : IsZeroScheme g s)
    (hs : ∀ i, L.IsSection (s i)) (y : Y) :
    RingHom.ker (g.stalkMap y).hom = Ideal.span (Set.range fun i => s i (g y)) := by
  have le : Ideal.span (Set.range fun i => s i (g y)) ≤ RingHom.ker (g.stalkMap y).hom := by
    rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (h.zero i y)
  exact le_antisymm (kernel_of_lies g y (h.lies hs _ _ (ne_top_of_le_ne_top
    (RingHom.ker_ne_top _) le) (fun i => Ideal.subset_span ⟨i,rfl⟩))) le

#print axioms IsZeroScheme.support
#print axioms IsZeroScheme.ideal

variable {K : Type} [Field K] [IsIntegral X] [IsIntegral Y]

private theorem rank_add (p : X ⟶ Spec (.of K)) [Smooth p] (x : X) :
    (Order.height x).toNat + (maximalIdeal (LocalRing x)).spanFinrank =
      (Order.height (genericPoint X)).toNat := by
  have := isRegularLocalRing_stalk_of_smooth p x
  have e : ((maximalIdeal (LocalRing x)).spanFinrank : ℕ∞) = Order.coheight x := by
    apply WithBot.coe_injective
    rw [← ringKrullDim_stalk_eq_coheight]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  have hn : Order.height x ≠ ⊤ := by rw [ResidueHeight.tr_point p]; simp
  rw [← Low.height_add p x,← e,ENat.toNat_add hn (by simp),ENat.toNat_natCast]

theorem IsZeroScheme.regular [Fintype ι] [IsClosedImmersion g] (h : IsZeroScheme g s)
    (hs : ∀ i, L.IsSection (s i)) (p : X ⟶ Spec (.of K)) [Smooth p] (q : Y ⟶ Spec (.of K))
    [Smooth q] (dim : (Order.height (genericPoint X)).toNat =
      (Order.height (genericPoint Y)).toNat + Fintype.card ι) :
    RegularCuts (s:=s) (Set.range g) (fun _ => 1) Finset.univ.toList := by
  refine ⟨fun x => by simpa using h.support hs x,?_⟩
  rintro _ ⟨y,rfl⟩
  have := isRegularLocalRing_stalk_of_smooth p (g y)
  have := isRegularLocalRing_stalk_of_smooth q y
  have hd : (maximalIdeal (LocalRing (g y))).spanFinrank =
      (maximalIdeal (LocalRing y)).spanFinrank + Fintype.card ι := by
    have hx := rank_add p (g y)
    have hy := rank_add q y
    rw [closed_height,dim] at hx
    omega
  exact ⟨inferInstance,_,along_once s (g y) _ (fun _ => rfl)
    (equations (g.stalkMap y).hom (g.stalkMap_surjective y) _ (h.ideal hs y) hd)
    Finset.univ.nodup_toList (fun _ _ => bot_le)⟩

#print axioms IsZeroScheme.regular

end H4.Stacks433.EulerGeometry.Spread
end
