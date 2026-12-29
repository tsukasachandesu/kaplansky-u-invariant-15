import H4LinesResidue
import H4SeedFrames

/-!
# 六直線の独立な開集合から積への延長

Totaro, The Chow ring of a classifying space, §1。開集合への制限の核を
境界上に移す。H4 の Frame.supported と Frame.open_onto を使うので
整数と法 8 が同じ証明で扱える。滑らかな源そのものの延長には IAS 解消を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.LM.Corrected
variable (A : Tuple 6)

abbrev D := (independent A).toScheme
abbrev j := (independent A).ι
abbrev baseD := j A ≫ₘ A.p

theorem generic_mem : genericPoint A.Y ∈ independent A := by
  by_contra h
  have hc := codimension A _ h
  have hg : Order.coheight (genericPoint A.Y) = 0 :=
    Order.coheight_eq_zero.mpr fun x _ => genericPoint_specializes x
  rw [hg] at hc
  norm_num at hc

instance inhabitedD : Nonempty (D A) := ⟨⟨_,generic_mem A⟩⟩
instance integralD : IsIntegral (D A) := isIntegral_of_isOpenImmersion (j A)
instance smoothD : Smooth (baseD A) := inferInstanceAs (Smooth (j A ≫ₘ A.p))
instance noetherianD : AlgebraicGeometry.IsNoetherian (D A) :=
  Diagonal.noeth (baseD A)

theorem qpD : QuasiProjective (baseD A) := by
  obtain ⟨n,f,hf,e⟩ := A.qp
  exact ⟨n,j A ≫ₘ f,inferInstance,by rw [Category.assoc,e]⟩

variable (m : ℤ) (d : ℕ)

def restriction : degree A.Y m d →+ degree (D A) m d :=
  ((openChow (j A) m).comp (degree A.Y m d).subtype).codRestrict _ (by
    rintro ⟨x,hx⟩
    change openChow (j A) m x ∈ degree (D A) m d
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨Low.onOpen (j A) z,?_,rfl⟩
    intro t ht
    rw [← flat_preimmersion_height (j A) t]
    exact hz _ ht)

theorem zero_of_restrict (hd : d < 10) {x : CH A.Y m} (hx : x ∈ degree A.Y m d)
    (h : openChow (j A) m x = 0) : x = 0 := by
  obtain ⟨z,hz,rfl,b⟩ := Frame.supported (Low.graded_of_finiteType A.p) (j A) hx h
  have e : z = 0 := by
    ext y
    by_contra hn
    change z y ≠ 0 at hn
    have hm : y ∉ independent A := by
      intro hy
      exact b y hn ⟨⟨y,hy⟩,rfl⟩
    have hc := codimension A y hm
    rw [hz y hn] at hc
    exact (not_le_of_gt (show (d : ℕ∞) < 10 by exact_mod_cast hd)) hc
  rw [e,map_zero]

theorem restriction_bijective (hd : d < 10) :
    Function.Bijective (restriction A m d) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact Subtype.ext (zero_of_restrict A m d hd x.property (congrArg Subtype.val h))
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,e⟩ := Frame.open_onto (j A) hy
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩

/-- 制限は余次元 0 から 9 まで同型。 -/
def comparison (hd : d < 10) : degree A.Y m d ≃+ degree (D A) m d :=
  AddEquiv.ofBijective _ (restriction_bijective A m d hd)

/-- 六直線の開集合上での一本の源を積の上に同じ余次元で延長する。 -/
theorem extend (S : Source (baseD A)) :
    ∃ (T : Source A.p) (u : S.Y ⟶ T.Y),
      IsPullback u S.f T.f (j A) ∧ codim T = codim S := by
  obtain ⟨T,u,hu⟩ := Spread.source A.p A.qp (baseD A) (j A)
    (𝟙 pt) (𝟙 pt) (over_rat _ _) S
  exact ⟨T,u,hu,Spread.codim A.p (baseD A) (j A) (𝟙 pt) (over_rat _ _) S T u hu⟩

#check comparison
#check extend
#print axioms comparison
#print axioms extend

end H4.Stacks433.EulerGeometry.Lines
end
