import H4Eq9Iteration
import H4Eq9Operators

/-! # 式 (9)　六平面、全空間、接方向の各射影化の検査 -/
noncomputable section
open Matrix AlgebraicGeometry CategoryTheory H4.Generic.Cycles
open H4.LM H4.LM.Bertini H4.Work.T06 H4.Stacks433.Homogeneous
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [CharZero k] {V : Scheme.{0}} {p : V ⟶ Spec (.of k)}
    {S : Place p} {I : Type} [Fintype I] [DecidableEq I] (B : Source S.t)
    [Smooth B.f] [GeometricallyIntegral B.f] (M : Line B.Y) {r : ℕ}

theorem read_sections (N : I → Line S.X) (c : Fiber.Fibers S.t B.f (frames M) r)
    (len : Fintype.card I = r+1) (s : I → Values B.Y)
    (hs : ∀ i, (Euler.factors B M N i).IsSection (s i))
    (cover : ∀ y, ∃ i, IsUnit (s i y)) (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3) :
    powerSum b (momAt 0 B M (r+1)) (momAt 0 B M (r+2)) (momAt 0 B M (r+3)) =
      -(∑ i, first (N i) S.qp 0 ^ b) := by
  have h := powerSum_sections S.qp B M N c Finset.univ.toList (by simpa using len) s hs
    (fun y => by simpa using cover y) b lo hi
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at h
  exact h

variable (F : Rows S.X I) {v : Vec B.Y} (hv : ∀ j, M.IsSection (v j)) (gv : Spans v)

include hv gv in
theorem row_test (c : Fiber.Fibers S.t B.f (frames M) r) (len : Fintype.card I = r+1)
    (complete : ∀ j x, project (F.pull B.f).a (F.pull B.f).b v j x = 0)
    (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3) :
    powerSum b (momAt 0 B M (r+1)) (momAt 0 B M (r+2)) (momAt 0 B M (r+3)) =
      -(∑ i, (-first (F.L i) S.qp 0)^b) := by
  let G := F.pull B.f
  have h := read_sections B M (fun i => dual (F.L i)) c len (fun i => Polar.form (G.b i) v)
    (fun i => Polar.regular (G.row i) hv) (fun x => project_boundary G.a G.b gv x (by
      rintro ⟨j,h⟩; rw [complete] at h; exact not_isUnit_zero h)) b lo hi
  simp only [first_dual] at h
  exact h

include hv gv in
theorem above_fourteen (d : ℕ) (hd : 15 ≤ d) : momAt 0 B M d = 0 := by
  have := source_noetherian S.t B
  have e : c₁ B 0 M ^ d = 0 := pow_eq_zero_of_le (a := c₁ B 0 M) hd (Polar.family_zero B.qp hv gv 0)
  unfold momAt
  rw [e]
  ext x
  simp

theorem total_test (len : Fintype.card I = 15)
    (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3) :
    (∑ i, (-first (F.L i) S.qp 0)^b) = 0 := by
  obtain ⟨C,N,u,c,h,g,_⟩ := ambient S
  have := c.smooth
  have := c.integral
  let G := F.pull C.f
  have full (j) (x : C.Y) : project G.a G.b u j x = 0 := by
    let a := Matrix.of fun (v : Fin 15) (i : I) => G.a i v x
    let d := Matrix.of fun (i : I) (v : Fin 15) => G.b i v x
    have e : d * a = 1 := by ext i l; rw [Matrix.one_apply]; exact G.pair i l x
    have e' : a * d = 1 := (Matrix.mul_eq_one_comm_of_equiv
      (Fintype.equivOfCardEq (by rw [len,Fintype.card_fin]))).mp e
    let z := fun i => u i x
    have q : a *ᵥ (d *ᵥ z) = z := by rw [Matrix.mulVec_mulVec,e',Matrix.one_mulVec]
    exact sub_eq_zero.mpr (congrFun q.symm j)
  have t := row_test C N F h g c.fibers len full b lo hi
  have e := above_fourteen C N h g
  rw [e _ (by decide),e _ (by decide),e _ (by decide)] at t
  have a : powerSum b (0 : AddMonoid.End (CH S.X 0)) 0 0 = 0 := by
    unfold powerSum; split_ifs <;> noncomm_ring
  exact neg_eq_zero.mp (t.symm.trans a)

#print axioms read_sections
#print axioms row_test
#print axioms above_fourteen
#print axioms total_test
end H4.Stacks433.Eq9
end
