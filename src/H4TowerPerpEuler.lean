import H4TowerPerpSeries
import H4EulerPolarCut

/-! # 動く超平面の存在から最高 Chern 作用の消滅を得る

P(U) の超平面を切った後の Segre 級数を全次数で比較する。
H4EulerPolarCut の重複度の決定をそのまま使う。
正規化には最初の順像を使い、高次の超平面冪の消滅は要らない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
open H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Polar
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    [QuasiCompact p] (q : QuasiProjective p)
    (B D : Source p) (j : D.Y ⟶ B.Y) [IsClosedImmersion j] (e : j ≫ₘ B.f = D.f)
    (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) (r+1))
    (d : Fiber.Charts p D.f (frames (l.pull j)) r)
    (L : Line X) (s : Values B.Y) (hs : (l.tensor (L.pull B.f)).IsSection s)
    (zero : ∀ y, ¬ IsUnit (s y) → y ∈ Set.range j) (m : ℤ)

include e hs zero c d

omit [QuasiCompact p] in
theorem on_prime (n : ℕ) (x : X) :
    letI := c.smooth
    letI := c.integral
    letI := d.smooth
    letI := d.integral
    momAt m D (l.pull j) n (prime m x) =
      momAt m B l (n+1) (prime m x) + first L q m (momAt m B l n (prime m x)) := by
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
  have w := cmp n
  rw [← map_zsmul,← kfix] at w
  exact w.symm

omit [QuasiCompact p] in
theorem moments (n : ℕ) :
    letI := c.smooth
    letI := c.integral
    letI := d.smooth
    letI := d.integral
    momAt m D (l.pull j) n = momAt m B l (n+1) + first L q m * momAt m B l n := by
  have := c.smooth
  have := c.integral
  have := d.smooth
  have := d.integral
  ext z
  obtain ⟨w,rfl⟩ := cl_surj m z
  let N := (momAt m D (l.pull j) n - (momAt m B l (n+1) +
    first L q m * momAt m B l n)).ker
  apply sub_eq_zero.mp
  change cl m w ∈ N
  refine Low.of_primes N w fun x _ => ?_
  exact sub_eq_zero.mpr (on_prime q B D j e l c d L s hs zero m n x)

theorem hyperplane :
    letI := c.smooth
    letI := c.integral
    ∑ i ∈ Finset.range (r+3),
      coeffs B l m (r+1) i * (-first L q m)^(r+2-i) = 0 := by
  have := c.smooth
  have := c.integral
  have := d.smooth
  have := d.integral
  let a := fun i => momAt m B l (r+1+i)
  let b := fun i => momAt m D (l.pull j) (r+i)
  have ha : a 0 = 1 := DFunLike.ext _ _ (normalized_at m B l c.fibers).2
  have hb : b 0 = 1 := DFunLike.ext _ _ (normalized_at m D (l.pull j) d.fibers).2
  have h (n : ℕ) : b (n+1) = a (n+1) + first L q m * a n := by
    dsimp only [a,b]
    rw [moments q B D j e l c d L s hs zero m,show r+(n+1) = r+1+n by omega]
    rfl
  exact (inverse_line ha hb h (r+2)).trans
    (Projective.rank D (l.pull j) d m (Nat.lt_succ_self (r+1)))

#print axioms on_prime
#print axioms moments
#print axioms hyperplane
end H4.Stacks433.Perp
end
