import H4FlagPlane
import H4Work04Chern
import H4SeedGrLength

/-! # 射影空間の座標切断を整数サイクルで計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM H4.LM.ProjectiveBaseChange H4.LM.Segre
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T04.Hyperplane
namespace H4.Work.FlagProbe.Plane
local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
open H4.Work.T05.OnFiber.Compactification.Faces
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

section
open Scheme.IdealSheafData
variable {X D : Scheme.{0}} (g : D ⟶ X) [IsClosedImmersion g]

theorem local_ideal (U : X.Opens) (ha : IsAffineOpen U) (f : Γ(U.toScheme, ⊤))
    (zero : (g ∣_ U).appTop.hom f = 0)
    (rep : ∀ {T : Scheme.{0}} (a : T ⟶ U.toScheme), a.appTop.hom f = 0 →
      ∃! b : T ⟶ (g ⁻¹ᵁ U).toScheme, b ≫ₘ (g ∣_ U) = a) :
    g.ker.ideal ⟨U,ha⟩ = Ideal.span {U.topIso.hom f} := by
  have : IsAffine U.toScheme := ha
  have ker : RingHom.ker (g ∣_ U).appTop.hom = Ideal.span {f} := by
    have e := congrArg (fun J : U.toScheme.IdealSheafData =>
      J.ideal ⟨⊤,isAffineOpen_top _⟩) (ker_eq (g ∣_ U) f zero rep)
    dsimp only at e
    rw [Scheme.Hom.ker_apply,ofIdealTop_ideal] at e
    simpa [Ideal.map_span] using! e
  have e : Ideal.comap U.topIso.hom.hom (g.ker.ideal ⟨U,ha⟩) = Ideal.span {f} := by
    rw [← ker,Scheme.Hom.ker_apply,RingHom.comap_ker,← CommRingCat.hom_comp,restrict_top]
    ext r
    rw [RingHom.mem_ker,RingHom.mem_ker,CommRingCat.hom_comp,RingHom.comp_apply]
    exact map_eq_zero_iff _ (g ⁻¹ᵁ U).topIso.commRingCatIsoToRingEquiv.injective
  have t := congrArg (Ideal.map U.topIso.hom.hom) e
  rwa [Ideal.map_comap_of_surjective U.topIso.hom.hom U.topIso.commRingCatIsoToRingEquiv.surjective,
    Ideal.map_span,Set.image_singleton] at t
end

variable (k : Type) [Field k] {n : ℕ}

theorem hyperplane_ideal {U : (projectiveSpace k (n+1)).Opens} (ha : IsAffineOpen U)
    {i : I n} (h : U ≤ patch (𝟙 (projectiveSpace k (n+1))) i.castSucc) :
    (incl k n).ker.ideal ⟨U,ha⟩ = Ideal.span {coeff (𝟙 _) h (Fin.last (n+1))} := by
  let g := incl k n
  let c := lift (𝟙 _) h
  apply local_ideal g U ha (coord c (Fin.last (n+1)))
  · change (g ∣_ U).appTop (coord c _) = 0
    rw [← coord_comp]
    apply vanishes k _ _ (g ⁻¹ᵁ U).ι
    rw [Category.assoc,show c ≫ₘ chart k i.castSucc = U.ι from lift_id k h,morphismRestrict_ι]
  · intro T a e
    have ez : coord (a ≫ₘ c) (Fin.last (n+1)) = 0 := (coord_comp ..).trans e
    let b := dropLast k i (a ≫ₘ c) ≫ₘ chart k i
    have eq : a ≫ₘ U.ι = b ≫ₘ g := by
      unfold b g
      rw [Category.assoc,chart_incl,← Category.assoc,back _ _ _ ez,Category.assoc,
        show c ≫ₘ chart k i.castSucc = U.ι from lift_id k h]
    let H := isPullback_morphismRestrict g U
    have he := H.lift_fst a b eq
    exact ⟨_,he,fun d hd => (cancel_mono (g ∣_ U)).mp (hd.trans he.symm)⟩

abbrev lastOpen (n : ℕ) := patch (𝟙 (projectiveSpace k (n+1))) (Fin.last (n+1))

theorem outside (x : projectiveSpace k (n+1)) (hx : x ∉ lastOpen k n) :
    x ∈ Set.range (incl k n) := by
  obtain ⟨j,hj⟩ := exists_chart (𝟙 (projectiveSpace k (n+1))) x
  cases j using Fin.lastCases with
  | last => exact (hx hj).elim
  | cast j =>
    obtain ⟨U,hU,hy,h⟩ := exists_isAffineOpen_mem_and_subset hj
    have he : x ∈ (incl k n).ker.support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U:=⟨U,hU⟩) hy,
        hyperplane_ideal k hU h, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton,basic]
      exact fun e => hx e.2
    change x ∈ ((incl k n).ker.support : Set (projectiveSpace k (n+1))) at he
    rwa [Scheme.Hom.support_ker, (incl k n).isClosedEmbedding.isClosed_range.closure_eq] at he

open IsLocalRing
abbrev eta (n : ℕ) := genericPoint (projectiveSpace k n)
abbrev edge (n : ℕ) := incl k n (eta k n)

theorem meets (n : ℕ) : eta k (n+1) ∈ lastOpen k n := by
  let i := Fin.last (n+1)
  let a := IsLocalRing.closedPoint (CommRingCat.of k)
  let v := make (i:=i) (𝟙 (Spec (.of k))) (fun _ => 1) rfl
  exact (genericPoint_specializes (α:=↥(projectiveSpace k (n+1)))
    (chart k i (v a))).mem_open (lastOpen k n).isOpen ⟨v a,rfl⟩

variable {L : H4.Generic.Cycles.Frames (projectiveSpace k (n+1))}
    (s : L.Section)
    (hs : ∀ x, ∃ j : I (n+1), ∃ h : L.U x ≤ patch (𝟙 (projectiveSpace k (n+1))) j,
      s.coord x = coeff (𝟙 _) h (Fin.last (n+1)))

include hs in
theorem unit_iff (x : projectiveSpace k (n+1)) :
    IsUnit (s.eqn x) ↔ x ∈ lastOpen k n := by
  obtain ⟨j,hj,e⟩ := hs x
  rw [H4.Generic.Cycles.Frames.Section.eqn,e,← Scheme.mem_basicOpen,basic]
  exact and_iff_right (L.mem x)

include hs in
theorem stalk_ideal (y : projectiveSpace k n) :
    RingHom.ker ((incl k n).stalkMap y).hom = Ideal.span {s.eqn (incl k n y)} := by
  obtain ⟨j,hj,e⟩ := hs (incl k n y)
  cases j using Fin.lastCases with
  | last => exact (avoid_last k n y (hj (L.mem _))).elim
  | cast j =>
    obtain ⟨U,hU,hy,h⟩ := exists_isAffineOpen_mem_and_subset (L.mem (incl k n y))
    rw [H4.LM.IAS.ker_germ (incl k n) y ⟨U,hU⟩ hy,hyperplane_ideal k hU (h.trans hj),
      Ideal.map_span,Set.image_singleton,H4.Generic.Cycles.Frames.Section.eqn,e]
    exact congrArg (fun t => Ideal.span {t}) (at_point (𝟙 _) hy hj h (Fin.last (n+1)))

include hs in
/-- 超平面の一般点での方程式は極大イデアルを生成する。 -/
theorem maximal :
    Ideal.span {s.eqn (edge k n)} = maximalIdeal (LocalRing (edge k n)) := by
  rw [← stalk_ideal k s hs (eta k n),RingHom.ker_eq_comap_bot]
  have e : (⊥ : Ideal (LocalRing (eta k n))) = maximalIdeal _ := by
    change (⊥ : Ideal (projectiveSpace k n).functionField) = maximalIdeal _
    exact maximalIdeal_eq_bot.symm
  rw [e,maximalIdeal_comap]

include hs in
theorem multiplicity :
    colength (genericPoint_specializes (edge k n)) (s.eqn (edge k n)) = 1 := by
  let R := LocalRing (edge k n)
  have pr : (vanishing (genericPoint_specializes (edge k n))).IsPrime := Ideal.comap_isPrime _ _
  rw [colength,maximal k s hs,sup_eq_right.mpr (le_maximalIdeal pr.ne_top),
    ← Module.length_quotient]
  have : IsSimpleModule R (R ⧸ maximalIdeal R) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal _,inferInstance,⟨LinearEquiv.refl _ _⟩⟩
  exact Module.length_eq_one (R:=R) (M:=R ⧸ maximalIdeal R)

include hs in
/-- 整数の交叉サイクル。台は一つの超平面、それ以外の係数は零。 -/
theorem coordinate_cycle (hη : IsUnit (s.eqn (eta k (n+1)))) :
    (s.data (eta k (n+1)) hη).cycle = Finsupp.single (edge k n) 1 := by
  let A := s.data (eta k (n+1)) hη
  have lt : edge k n < eta k (n+1) := by
    refine ⟨genericPoint_specializes _,fun h => ?_⟩
    exact avoid_last k n (eta k n) (h.mem_open (lastOpen k n).isOpen (meets k n))
  have adj : edge k n ⋖ eta k (n+1) := by
    apply H4.Generic.Cycles.Flag.cover_of_colength lt (a:=s.eqn (edge k n))
    · rw [← maximal k s hs]
      exact Ideal.subset_span (Set.mem_singleton _)
    · rw [multiplicity k s hs]; decide
  change A.cycle = _
  ext y
  by_cases e : y = edge k n
  · subst y
    rw [A.atPoint adj,Finsupp.single_eq_same]
    change ((colength adj.1.le (s.eqn (edge k n))).toNat : ℤ) = 1
    rw [multiplicity k s hs]; rfl
  rw [Finsupp.single_eq_of_ne e]
  by_cases hy : y ⋖ eta k (n+1)
  · have u : IsUnit (A.eqn y) := by
      apply (unit_iff k s hs y).mpr
      by_contra hn
      obtain ⟨b,rfl⟩ := outside k y hn
      have h : incl k n b ≤ edge k n :=
        (genericPoint_specializes b).map (incl k n).continuous
      exact hy.2 (show incl k n b < edge k n from ⟨h,fun r => e (Specializes.antisymm h r).eq.symm⟩) lt
    have one : Ideal.span {A.eqn y} = ⊤ := Ideal.span_singleton_eq_top.mpr u
    rw [A.atPoint hy]
    simp [colength,one]
  exact A.away hy

theorem slice (h : Standard k L) :
    L.firstPrime 0 (eta k (n+1)) = prime 0 (edge k n) := by
  obtain ⟨t,ht⟩ := h (Fin.last (n+1))
  have hu := (unit_iff k t ht _).mpr (meets k n)
  rw [← L.firstPrime_eq 0 t hu,CutData.classOf,coordinate_cycle k t ht hu]
  rfl

open H4.Work.T04 (first first_prime)

theorem zero_iso :
    ∃ j : Spec (.of k) ⟶ projectiveSpace k 0, j ≫ₘ projectiveMap k 0 = 𝟙 _ ∧
      projectiveMap k 0 ≫ₘ j = 𝟙 _ := by
  let u := make (i:=(0 : I 0)) (𝟙 (Spec (.of k))) (fun _ => 1) rfl
  let j := u ≫ₘ chart k (0 : I 0)
  have hb : projectiveMap k 0 ≫ₘ j = 𝟙 _ := by
    apply (chartOpenCover k 0).hom_ext
    intro i
    change I 0 at i
    have e : i = 0 := Fin.ext (by change Fin (0+1) at i; omega)
    subst i
    change chart k (0 : I 0) ≫ₘ projectiveMap k 0 ≫ₘ j = chart k (0 : I 0) ≫ₘ 𝟙 _
    unfold j
    rw [Category.comp_id,← Category.assoc,← Category.assoc]
    conv_rhs => rw [← Category.id_comp (chart k (0 : I 0))]
    apply chart_eq
    · simp only [Category.assoc, show u ≫ₘ chart k (0 : I 0) ≫ₘ projectiveMap k 0 = 𝟙 _ from make_base ..,
        Category.comp_id,Category.id_comp]
    · intro l
      rw [show l = (0 : I 0) from Fin.ext (by omega),coord_self,coord_self,mul_one]
  exact ⟨j,by rw [show j = u ≫ₘ chart k (0 : I 0) from rfl,Category.assoc]; exact make_base ..,hb⟩

theorem zero_dim (x : projectiveSpace k 0) :
    H4.Generic.Cycles.residueDegree (projectiveMap k 0) x = 1 := by
  obtain ⟨j,_,hb⟩ := zero_iso k
  have w := H4.Generic.Cycles.residueDegree_comp (projectiveMap k 0) j x
  rw [hb,H4.Generic.Cycles.residueDegree_id] at w
  exact Nat.dvd_one.mp ⟨_,w.trans (Nat.mul_comm _ _)⟩

theorem generic_degree (n : ℕ) :
    H4.Generic.Cycles.residueDegree (projectiveMap k (n+1)) (eta k (n+1)) = 0 := by
  by_contra hn
  have h := (residueDegree_pos_iff_closed (projectiveMap k (n+1)) _).mp (Nat.pos_of_ne_zero hn)
  have e : edge k n = eta k (n+1) :=
    (genericPoint_specializes (edge k n)).mem_closed h (Set.mem_singleton _)
  exact avoid_last k n (eta k n) (show edge k n ∈ lastOpen k n by rw [e]; exact meets k n)

theorem qp (n : ℕ) : QuasiProjective (projectiveMap k n) := ⟨n,𝟙 _,inferInstance,Category.id_comp _⟩

variable [Infinite k]
abbrev act {d : ℕ} (M : H4.Generic.Cycles.Frames (projectiveSpace k d)) :=
  first M 0 (qp k d)

/-- 余次元 r の座標部分空間を表す点。 -/
def face : (d r : ℕ) → ↥(projectiveSpace k d)
  | 0, _ => eta k 0
  | d+1, 0 => eta k (d+1)
  | d+1, r+1 => incl k d (face d r)

omit [Infinite k] in
theorem rational (d : ℕ) : ∃ j : Spec (.of k) ⟶ projectiveSpace k d,
    j ≫ₘ projectiveMap k d = 𝟙 _ ∧ ∀ t, j t = face k d d := by
  induction d with
  | zero =>
    obtain ⟨j,hj,e⟩ := zero_iso k
    refine ⟨j,hj,fun t => ?_⟩
    rw [Subsingleton.elim t (projectiveMap k 0 (face k 0 0)),← Scheme.Hom.comp_apply,e]
    rfl
  | succ d ih =>
    obtain ⟨j,hj,e⟩ := ih
    exact ⟨j ≫ₘ incl k d,by rw [Category.assoc,over_base,hj],fun t => by
      rw [Scheme.Hom.comp_apply,e];rfl⟩

omit [Infinite k] in
theorem face_degree (d r : ℕ) (hr : r ≤ d) :
    H4.Generic.Cycles.residueDegree (projectiveMap k d) (face k d r) =
      if r = d then 1 else 0 := by
  induction d generalizing r with
  | zero => rw [Nat.eq_zero_of_le_zero hr,if_pos rfl,zero_dim]
  | succ d ih =>
    cases r with
    | zero => rw [face,generic_degree,if_neg (by omega)]
    | succ r =>
      have e := H4.Generic.Cycles.residueDegree_comp (incl k d) (projectiveMap k (d+1)) (face k d r)
      rw [over_base,H4.Generic.Cycles.residueDegree_one (incl k d),mul_one] at e
      rw [face,← e,ih r (by omega)]
      simp only [Nat.succ_inj]

theorem cut_face {d : ℕ} {M : H4.Generic.Cycles.Frames (projectiveSpace k d)}
    (h : Standard k M) (r : ℕ) (hr : r < d) :
    act k M (prime 0 (face k d r)) = prime 0 (face k d (r+1)) := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    cases r with
    | zero => rw [act,first_prime,face,face,show face k d 0 = eta k d by cases d <;> rfl]
              exact slice k h
    | succ r =>
      have w := ih (standard_restrict k h) r (by omega)
      rw [act,first_prime] at w
      rw [act,first_prime,face,face,
        ← M.closedPush_firstPrime (incl k d) 0,w]
      exact closedPush_single _ _ _ _

theorem power (d r : ℕ) (hr : r ≤ d) :
    (act k (bundle (𝟙 (projectiveSpace k d))) ^ r) (prime 0 (eta k d)) = prime 0 (face k d r) := by
  induction r with
  | zero => rw [pow_zero]; cases d <;> rfl
  | succ r ih =>
    rw [pow_succ']
    exact (congrArg (act k (bundle (𝟙 (projectiveSpace k d)))) (ih (by omega))).trans
      (cut_face k (tautological k d) r hr)

/-- 任意の無限体上で超平面 d 枚の交叉は次数 1 の点を与える。 -/
theorem top (d : ℕ) :
    ∃ x : projectiveSpace k d,
      (act k (bundle (𝟙 (projectiveSpace k d))) ^ d) (prime 0 (eta k d)) = prime 0 x ∧
      H4.Generic.Cycles.residueDegree (projectiveMap k d) x = 1 :=
  ⟨face k d d,power k d d le_rfl,by rw [face_degree k d d le_rfl,if_pos rfl]⟩


theorem excess (d r : ℕ) (hr : d < r) :
    (act k (bundle (𝟙 (projectiveSpace k d))) ^ r) (prime 0 (eta k d)) = 0 := by
  obtain ⟨x,hx,hd⟩ := top k d
  have closedX := (residueDegree_pos_iff_closed (projectiveMap k d) x).mp (by rw [hd]; decide)
  have hm : IsMin x := by
    intro y h
    have e : y ∈ ({x} : Set (projectiveSpace k d)) := (show x ⤳ y from h).mem_closed closedX (Set.mem_singleton _)
    change y = x at e
    exact e.ge
  let A := act k (bundle (𝟙 (projectiveSpace k d)))
  rw [show r = (r-(d+1)) + (d+1) by omega,pow_add,pow_succ']
  change (A ^ _) (A ((A ^ d) (prime 0 (eta k d)))) = 0
  have e : A (prime 0 x) = 0 := (first_prime _ _ _ _).trans
    (H4.Generic.Cycles.Frames.firstPrime_at_min _ _ x hm)
  rw [show (A ^ d) _ = prime 0 x from hx,e,map_zero]

/-- 固定 N の基底の末尾を z とする。z を含む超平面を表す P⁵ の像を
P⁶ の O(1) で 5 回切ると、次数 1 の閉点が残る。 -/
theorem incidence_five :
    ∃ x : projectiveSpace k 6,
      (act k (bundle (𝟙 (projectiveSpace k 6))) ^ 5) (prime 0 (edge k 5)) = prime 0 x ∧
      H4.Generic.Cycles.residueDegree (projectiveMap k 6) x = 1 := by
  obtain ⟨x,hx,hd⟩ := top k 6
  refine ⟨x,?_,hd⟩
  let A := act k (bundle (𝟙 (projectiveSpace k 6)))
  have e : A (prime 0 (eta k 6)) = prime 0 (edge k 5) :=
    (first_prime _ _ _ _).trans (slice k (tautological k 6))
  rw [← e]
  exact (show (A ^ 5) (A (prime 0 (eta k 6))) = prime 0 x from hx)

#print axioms top
#print axioms excess
#print axioms incidence_five

end H4.Work.FlagProbe.Plane
end
