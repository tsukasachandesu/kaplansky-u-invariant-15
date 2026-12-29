import H4SurfaceBranches
import H4LogDivisor

/-!
# H4 の茎の単元と OpenAI の局所交点数を接続する

一般点の単元 g と切断 b の余次元 2 の点で計算する。
有理関数 g は切断の各余次元 1 成分で局所単元とする。
入力に分母の選択や整域の正規性を要求しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.LogModel
namespace H4.Work.T04.Surface
open OAI.AlgebraicGeometry.Divisors.LineBundles
open SurfaceRationalOrderIntersection.BundleCycles
open SurfaceIntersectionFormula.BundleCycles
open SurfaceProperCriterion.BundleCycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : Scheme.{0}} [IsIntegral X] {x y : X}

theorem generic_germ (h : x ⤳ y) (a : LocalRing y) :
    atGeneric x (germ h a) = atGeneric y a :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (X.presheaf.stalkSpecializes_comp (genericPoint_specializes x) h)) a

theorem unit_in_branch {u v : LocalRing y} {w : LocalRing x}
    (h : x ⤳ y) (hw : IsUnit w) (e : atGeneric y u = atGeneric x w * atGeneric y v) :
    RegularUnit u v (vanishing h) := by
  obtain ⟨r,s,hr,hs,eq⟩ := local_fraction h w hw
  have cross : s * u = v * r := by
    apply IsFractionRing.injective (LocalRing y) X.functionField
    change atGeneric y (s*u) = atGeneric y (v*r)
    rw [map_mul,map_mul,e,← generic_germ h r,eq,map_mul,generic_germ]
    ring
  let P := vanishing h
  let L := Localization.AtPrime P
  let q := algebraMap (LocalRing y) L
  have ar : IsUnit (q r) := (IsLocalization.AtPrime.isUnit_to_map_iff L P r).mpr
    (show r ∉ P from not_not.mpr hr)
  have ac : IsUnit (q s) := (IsLocalization.AtPrime.isUnit_to_map_iff L P s).mpr
    (show s ∉ P from not_not.mpr hs)
  refine ⟨ar.unit * ac.unit⁻¹,?_⟩
  change q u = q v * (q r * (↑(ac.unit⁻¹) : L))
  apply ac.mul_right_cancel
  rw [mul_comm (q u),← map_mul,cross,map_mul,mul_assoc, mul_assoc (q r)]
  rw [show (↑(ac.unit⁻¹) : L) * q s = 1 from ac.unit.inv_val,mul_one]

variable [IsLocallyNoetherian X]

def Avoids (g : (LocalRing (genericPoint X))ˣ) (b : LocalRing y) : Prop :=
  ∀ x : X, ∀ h : x ⤳ y, x ⋖ genericPoint X → b ∈ vanishing h →
    ∃ w : (LocalRing x)ˣ, atGeneric x w.val = g.val

theorem choose_ratio (hy : Order.coheight y = 2) {g : (LocalRing (genericPoint X))ˣ}
    {b : LocalRing y} (hb : b ≠ 0) (hu : ¬ IsUnit b) (avoid : Avoids g b) :
    ∃ a c : LocalRing y, atGeneric y a = g.val * atGeneric y c ∧
      a ≠ 0 ∧ c ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsUnit c ∧
      ∀ P ∈ (Ideal.span {b}).minimalPrimes, a ∉ P ∧ c ∉ P := by
  obtain ⟨u,v,_,hv,e⟩ := local_fraction (genericPoint_specializes y) g.val g.isUnit
  change atGeneric y u = g.val * atGeneric y v at e
  have nv : v ≠ 0 := fun h => hv.ne_zero (by rw [h,map_zero])
  have along : Along u v b := by
    intro P hP
    let := hP.isPrime
    obtain ⟨x,h,rfl⟩ := of_prime P
    obtain ⟨mem,_,hx⟩ := (minimal_iff hb hy h).mp hP
    obtain ⟨w,hw⟩ := avoid x h hx mem
    exact unit_in_branch h w.isUnit (by rw [hw,e])
  obtain ⟨a,c,eq,ha,hc,na,nc,ok⟩ := parameters nv hu (surface_dim hy) along
  refine ⟨a,c,?_,ha,hc,na,nc,ok⟩
  have he := congrArg (atGeneric y) eq
  rw [map_mul,map_mul,e] at he
  apply hv.mul_left_cancel
  change atGeneric y v * atGeneric y a = atGeneric y v * (g.val * atGeneric y c)
  rw [← he]
  ring

/-- 多重度付きで加える整数の各項は、H4 の被覆関係で計算した位数である。 -/
theorem order_on_branch {b a c : LocalRing y} (hb : b ≠ 0) (hy : Order.coheight y = 2)
    (h : x ⤳ y) (hp : vanishing h ∈ (Ideal.span {b}).minimalPrimes)
    (ha : a ∉ vanishing h) (hc : c ∉ vanishing h)
    {w : LocalRing x} (e : germ h a = w * germ h c) :
    HasOrder h w (surfacePrimeRationalOrder a c b hb (surface_dim hy) (vanishing h) hp) := by
  have ua : IsUnit (germ h a) := not_not.mp ha
  have uc : IsUnit (germ h c) := not_not.mp hc
  have hxy := ((minimal_iff hb hy h).mp hp).2.1
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (colength_finite hxy ua)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (colength_finite hxy uc)
  refine ⟨a,c,m,n,ua,uc,by rw [e,sub_self]; exact Ideal.zero_mem _,hm.symm,hn.symm,?_⟩
  rw [surfacePrimeRationalOrder_eq_difference _ _ _ _ _ _ _ ha hc,
    primeIntersectionQuotientLength_eq_ord,primeIntersectionQuotientLength_eq_ord,
    ← colength_ord,← colength_ord,← hm,← hn,ENat.toNat_natCast,ENat.toNat_natCast]

/-- 交点数と各枝での H4 の HasOrder を、同じ分子・分母で同時に満たす。 -/
theorem local_exchange (hy : Order.coheight y = 2) {g : (LocalRing (genericPoint X))ˣ}
    {b : LocalRing y} (hb : b ≠ 0) (hu : ¬ IsUnit b) (avoid : Avoids g b) :
    ∃ a c : LocalRing y, atGeneric y a = g.val * atGeneric y c ∧
      a ≠ 0 ∧ c ≠ 0 ∧
      (∀ (x : X) (h : x ⤳ y) (hp : vanishing h ∈ (Ideal.span {b}).minimalPrimes)
        (w : (LocalRing x)ˣ), atGeneric x w.val = g.val →
          HasOrder h w.val (surfacePrimeRationalOrder a c b hb (surface_dim hy) (vanishing h) hp)) ∧
      surfaceRationalIntersectionNumber a c b hb (surface_dim hy) =
        surfaceIntersectionNumber b a - surfaceIntersectionNumber b c := by
  obtain ⟨a,c,e,ha,hc,na,nc,good⟩ := choose_ratio hy hb hu avoid
  have ab := surfaceProperPair_radical a b hb (surface_dim hy) na hu (fun P h => (good P h).1)
  have cb := surfaceProperPair_radical c b hb (surface_dim hy) nc hu (fun P h => (good P h).2)
  refine ⟨a,c,e,ha,hc,?_,surfaceRationalIntersectionNumber_eq_opposite_sub
    a c b hb (surface_dim hy) ab cb ha hc⟩
  intro x h hp w hw
  apply order_on_branch hb hy h hp (good _ hp).1 (good _ hp).2
  have inj : Function.Injective (atGeneric x) :=
    IsFractionRing.injective (LocalRing x) X.functionField
  apply inj
  rw [map_mul,generic_germ,generic_germ,hw,e]

#print axioms local_exchange
#print axioms choose_ratio
#print axioms order_on_branch
end H4.Work.T04.Surface
end
