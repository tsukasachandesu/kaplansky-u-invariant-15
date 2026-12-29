import H4EulerSectionClass

/-!
# 直交する二つの直線に対する Euler 関係

一方を法線とする射影超平面束に他方が切断を与える。
超平面束上で交代和を押すと、連続する二つの項だけが残り、打ち消し合う。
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

section
variable {G D : Type} [AddCommGroup G] [AddCommGroup D]

def pairing (a b : AddMonoid.End G) (n : ℕ) : AddMonoid.End G :=
  ∑ i ∈ Finset.range (n+1), (-a)^i * b^(n-i)

theorem pair_apply (a b : AddMonoid.End G) (n : ℕ) (x : G) :
    pairing a b n x = ∑ i ∈ Finset.range (n+1), ((-a)^i) ((b^(n-i)) x) := by
  rw [pairing,AddMonoidHom.finsetSum_apply]
  rfl

variable (a : AddMonoid.End G) (u : G →+ D) (h : AddMonoid.End D) (p : D →+ G)

def test (n : ℕ) : D →+ G :=
  ∑ i ∈ Finset.range (n+1), ((-a)^i).comp (p.comp (h^(n-i)))

theorem test_apply (n : ℕ) (z : D) :
    test a h p n z = ∑ i ∈ Finset.range (n+1), ((-a)^i) (p ((h^(n-i)) z)) := by
  rw [test,AddMonoidHom.finsetSum_apply]
  rfl

theorem test_zero {r j : ℕ} (hj : j ≤ r) (x : G)
    (top : p ((h^r) (u x)) = x) (next : p ((h^(r+1)) (u x)) = a x)
    (rest : ∀ n : ℕ, n ≠ r → n ≠ r+1 → p ((h^n) (u x)) = 0) :
    test a h p (r+1) ((h^j) (u x)) = 0 := by
  have e (n : ℕ) : (h^n) ((h^j) (u x)) = (h^(n+j)) (u x) := by rw [pow_add]; rfl
  have sub : ({j,j+1} : Finset ℕ) ⊆ Finset.range (r+1+1) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by omega)
  rw [test_apply,← Finset.sum_subset sub]
  · rw [Finset.sum_insert (by simp),Finset.sum_singleton,e,e,show r+1-j+j=r+1 by omega,
      show r+1-(j+1)+j=r by omega,next,top,pow_succ (-a) j]
    change ((-a)^j) (a x) + ((-a)^j) ((-a) x) = 0
    rw [AddMonoidHom.neg_apply,map_neg,add_neg_cancel]
  intro i hi hi'
  have := Finset.mem_range.mp hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
  rw [e,rest _ (by omega) (by omega),map_zero]

theorem on_section (b : AddMonoid.End G) (s : G →+ D)
    (down : ∀ x, p (s x) = x) (step : ∀ x, h (s x) = s (b x))
    (n : ℕ) (x : G) : test a h p n (s x) = pairing a b n x := by
  have move (i : ℕ) (y : G) : (h^i) (s y) = s ((b^i) y) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ']
      exact (congrArg h ih).trans (step _)
  simp only [test_apply,pair_apply,move,down]

#print axioms test_zero
#print axioms on_section
end

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]

/-- 相対次元 r の射影束で、最初の二つを除く順像が零なら
任意の切断について次数 r+1 の交代和が消える。 -/
theorem linear_section (q : QuasiProjective p)
    (B : Source p) (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)
    (m : ℤ) (a : AddMonoid.End (CH X m))
    (next : letI := c.smooth; letI := c.integral
      ∀ x : X, momAt m B l (r+1) (prime m x) = a (prime m x))
    (stop : c₁ B m l ^ (r+2) = 0) (s : X ⟶ B.Y) (e : s ≫ₘ B.f = 𝟙 X) :
    pairing a (first (l.pull s) q m) (r+1) = 0 := by
  have := c.smooth
  have := c.integral
  have := source_noetherian p B
  have := section_closed B.f s e
  let h := c₁ B m l
  let b := first (l.pull s) q m
  have step (x : CH X m) : h (closedPush s m x) = closedPush s m (b x) := by
    have t : QuasiProjective (s ≫ₘ B.f ≫ₘ p) := by rw [← Category.assoc,e,Category.id_comp]; exact q
    rw [show b = first (l.pull s) t m from same_first_at m q t _]
    exact (first_closed l B.qp m s t _).symm
  apply AddMonoidHom.ext
  intro x
  rw [← on_section a h (sendAt m B) b (closedPush s m)
    (Projective.section_down B m s e) step,AddMonoidHom.zero_apply]
  let N := (test a h (sendAt m B) (r+1)).ker
  refine Projective.generated B l c m N ?_ _
  intro j hj y
  have norm := normalized_at m B l c.fibers
  refine test_zero a (pullB B m) h (sendAt m B) hj (prime m y) (norm.2 _) (next y) ?_
  intro n hn hn'
  by_cases lt : n < r
  · exact norm.1 n lt _
  have le : r+2 ≤ n := by omega
  rw [← Nat.add_sub_of_le le,pow_add,show h^(r+2)=0 from stop,zero_mul,
    AddMonoidHom.zero_apply,map_zero]

#print axioms linear_section

end H4.Stacks433.EulerGeometry.Polar
end
