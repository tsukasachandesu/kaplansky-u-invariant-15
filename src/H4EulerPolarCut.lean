import H4EulerPolarSeries

/-!
# 動く超平面の順像

各ファイバーで超平面切断の台が一点に決まる。重複度を局所長で計算する代わりに、
二つの射影束で超平面を同じ回数切って押し、係数を決める。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry.Polar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Work.T04.Surface H4.LM.Bertini

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem single (B : Source p) (L : Line B.Y) (s : Values B.Y) (hs : L.IsSection s)
    {x z : B.Y} (lt : z < x) (all : ∀ y ≤ x, ¬ IsUnit (s y) → y ≤ z) (m : ℤ) :
    ∃ d : ℤ, c₁ B m L (prime m x) = d • prime m z := by
  have := source_noetherian p B
  have u : IsUnit (s x) := by
    by_contra h
    exact lt.not_ge (all x le_rfl h)
  rw [c₁,cap_slice B.qp m hs u]
  suffices cl m (Work.T04.Surface.slice hs x) ∈ AddSubgroup.zmultiples (prime m z) by
    obtain ⟨d,h⟩ := AddSubgroup.mem_zmultiples_iff.mp this
    exact ⟨d,h.symm⟩
  apply Low.of_primes
  intro y hy
  have eqn : Work.T04.Surface.slice hs x y = coefficient (s y) x := by
    rw [Work.T04.Surface.slice,dif_pos u,coefficient]
    split
    · exact CutData.atPoint _ ‹_›
    · exact CutData.away _ ‹_›
  have step : y ⋖ x := by
    by_contra hn
    exact hy (eqn.trans (dif_neg hn))
  have bad : ¬ IsUnit (s y) := fun v => hy (eqn.trans (coefficient_unit v _))
  have e : y = z := by
    have le := all y step.1.le bad
    exact (Specializes.antisymm
      (show y ⤳ z by
        by_contra h
        exact step.2 (lt_of_le_not_ge le h) lt) le).eq
  rw [e]
  exact AddSubgroup.mem_zmultiples _

variable (B D : Source p) (j : D.Y ⟶ B.Y) [IsClosedImmersion j] (e : j ≫ₘ B.f = D.f)
    (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) (r+1))
    (d : Fiber.Charts p D.f (frames (l.pull j)) r)

include e in
omit [AlgebraicGeometry.IsNoetherian X] in
theorem through (m : ℤ) (n : ℕ) (z : CH D.Y m) :
    sendAt m B ((c₁ B m l ^ n) (closedPush j m z)) =
      sendAt m D ((c₁ D m (l.pull j) ^ n) z) := by
  have := source_noetherian p D
  have := source_noetherian p B
  have q : QuasiProjective (j ≫ₘ B.f ≫ₘ p) := by rw [← Category.assoc,e]; exact D.qp
  have cut : (c₁ B m l ^ n) (closedPush j m z) =
      closedPush j m ((c₁ D m (l.pull j) ^ n) z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change first l B.qp m ((c₁ B m l ^ n) (closedPush j m z)) =
        closedPush j m (first (l.pull j) D.qp m ((c₁ D m (l.pull j) ^ n) z))
      rw [ih,same_first_at m D.qp q,first_closed]
  have g : (sendAt m B).comp (closedPush j m) = sendAt m D := by
    rw [← properPush_eq_closedPush]
    unfold sendAt
    rw [← properPush_comp]
    simp only [e]
  rw [cut]
  exact DFunLike.congr_fun g _

include e c d in
omit [AlgebraicGeometry.IsNoetherian X] in
theorem fiber_cut (L : Line B.Y) (s : Values B.Y) (hs : L.IsSection s)
    (zero : ∀ y, ¬ IsUnit (s y) → y ∈ Set.range j) (m : ℤ) (x : X) :
    letI := c.smooth
    letI := c.integral
    letI := d.smooth
    letI := d.integral
    ∃ a : ℤ, c₁ B m L (prime m (Flag.liftPoint B.f x)) =
      a • closedPush j m (prime m (Flag.liftPoint D.f x)) := by
  have := c.smooth
  have := c.integral
  have := d.smooth
  have := d.integral
  let t := Flag.liftPoint B.f x
  let z := Flag.liftPoint D.f x
  have jz : j z ≤ t := by
    apply (Flag.le_lift B.f _ _).mpr
    rw [← Scheme.Hom.comp_apply,e,Flag.projection]
  have lt : j z < t := by
    refine lt_of_le_not_ge jz ?_
    intro h
    have he : t = j z := (Specializes.antisymm jz h).eq
    have a : Order.height t = Order.height x + ↑(r+1 : ℕ) := Fiber.lift_height c.fibers x
    rw [he,closed_height,Fiber.lift_height d.fibers] at a
    exact Nat.succ_ne_self r (Nat.cast_injective (R := ℕ∞)
      (WithTop.add_left_cancel (finite_height p x).ne a).symm)
  rw [show closedPush j m (prime m (Flag.liftPoint D.f x)) = prime m (j z) from
    closedPush_single _ _ _ _]
  refine single B L s hs lt ?_ m
  intro y hy hz
  obtain ⟨w,rfl⟩ := zero _ hz
  have h := (Flag.le_lift B.f _ x).mp hy
  rw [← Scheme.Hom.comp_apply,e] at h
  exact ((Flag.le_lift D.f _ x).mpr h).map j.continuous

theorem interior (q : QuasiProjective p) (L : Line X) (m : ℤ) (n : ℕ) (x : CH B.Y m) :
    sendAt m B ((c₁ B m l ^ n) (c₁ B m (l.tensor (L.pull B.f)) x)) =
      sendAt m B ((c₁ B m l ^ (n+1)) x) +
        first L q m (sendAt m B ((c₁ B m l ^ n) x)) := by
  have := source_noetherian p B
  have t : c₁ B m (l.tensor (L.pull B.f)) = c₁ B m l + c₁ B m (L.pull B.f) :=
    first_tensor l B.qp m _
  have comm : Commute (c₁ B m l) (c₁ B m (L.pull B.f)) := first_commute B.qp m _ _
  have shift : (c₁ B m l ^ n) (c₁ B m (L.pull B.f) x) =
      c₁ B m (L.pull B.f) ((c₁ B m l ^ n) x) := DFunLike.congr_fun (comm.pow_left n).eq x
  rw [t,AddMonoidHom.add_apply,map_add,map_add,shift,pow_succ]
  exact congrArg (_ + ·) (projection q B ((Work.T03.projection_norm p).source B) _ _ _ _)

#print axioms fiber_cut
#print axioms through
#print axioms interior

include e c d in
theorem hyperplane_moment (q : QuasiProjective p) (L : Line X)
    (s : Values B.Y) (hs : (l.tensor (L.pull B.f)).IsSection s)
    (zero : ∀ y, ¬ IsUnit (s y) → y ∈ Set.range j) (m : ℤ)
    (stop : c₁ B m l ^ (r+2) = 0) (x : X) :
    letI := d.smooth
    letI := d.integral
    momAt m D (l.pull j) (r+1) (prime m x) = first L q m (prime m x) := by
  have := c.smooth
  have := c.integral
  have := d.smooth
  have := d.integral
  have := source_noetherian p B
  have := source_noetherian p D
  let L' := l.tensor (L.pull B.f)
  let a := momAt m B l
  let b := momAt m D (l.pull j)
  let z := prime m x
  obtain ⟨k,h⟩ := fiber_cut B D j e l c d L' s hs zero m x
  rw [← flatPull_prime,← flatPull_prime] at h
  have cmp (n : ℕ) : a (n+1) z + first L q m (a n z) = k • b n z := by
    change sendAt m B ((c₁ B m l ^ (n+1)) (flatPull B.f m z)) +
      first L q m (sendAt m B ((c₁ B m l ^ n) (flatPull B.f m z))) = _
    rw [← interior B l q L m n,show c₁ B m L' (flatPull B.f m z) = _ from h,
      map_zsmul,map_zsmul,through B D j e l]
    rfl
  have ha : Normalized a (r+1) := normalized_at m B l c.fibers
  have hb : Normalized b r := normalized_at m D (l.pull j) d.fibers
  have kfix : z = k • z := by
    have g := cmp r
    rw [ha.2,ha.1 _ (by omega),map_zero,add_zero,hb.2] at g
    exact g
  have az : a (r+1+1) z = 0 := by
    change sendAt m B ((c₁ B m l ^ (r+2)) (pullB B m z)) = _
    rw [stop,AddMonoidHom.zero_apply,map_zero]
  have g := cmp (r+1)
  rw [az,zero_add,ha.2,← map_zsmul,← kfix] at g
  exact g.symm

include e c d in
theorem on_hyperplane (q : QuasiProjective p) (L : Line X)
    (s : Values B.Y) (hs : (l.tensor (L.pull B.f)).IsSection s)
    (zero : ∀ y, ¬ IsUnit (s y) → y ∈ Set.range j) (m : ℤ)
    (stop : c₁ B m l ^ (r+2) = 0) (t : X ⟶ D.Y) (et : t ≫ₘ D.f = 𝟙 X) :
    pairing (first L q m) (first ((l.pull j).pull t) q m) (r+1) = 0 := by
  have := d.smooth
  have := d.integral
  have := source_noetherian p D
  have hzero : c₁ D m (l.pull j) ^ (r+2) = 0 := by
    apply AddMonoidHom.ext
    intro z
    apply Projective.ext D _ d m
    intro i _
    rw [AddMonoidHom.zero_apply,map_zero,map_zero]
    change sendAt m D (((c₁ D m (l.pull j) ^ i) * (c₁ D m (l.pull j) ^ (r+2))) z) = _
    rw [← pow_add,← through B D j e l,pow_add,stop,mul_zero,AddMonoidHom.zero_apply,map_zero]
  exact linear_section q D _ d m _ (hyperplane_moment B D j e l c d q L s hs zero m stop)
    hzero t et

#print axioms hyperplane_moment
#print axioms on_hyperplane

end H4.Stacks433.EulerGeometry.Polar
end
