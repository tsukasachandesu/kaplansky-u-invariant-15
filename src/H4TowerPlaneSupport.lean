import H4EulerSpreadRestriction
import H4EulerPolarSpace

/-! # 直交する二組の切断のうち一組が消える閉部分に台を移す
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
local infixr:80 " ≫ᵧ " => CategoryStruct.comp
variable {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)
    {L M : Line X} {n : ℕ}

include p in
theorem at_one {m : ℤ} {d : ℕ} {x : CH X m} (hx : x ∈ degree X m d)
    (U : X.Opens) (hu : openChow U.ι m x = 0) (w : X)
    (hd : Order.coheight w = d) (supp : ∀ t, t ∉ U → w ⤳ t) :
    ∃ a : ℤ, x = a • prime m w := by
  obtain ⟨z,hz,rfl,hs⟩ := Frame.supported (graded_of_finiteType p) U.ι hx hu
  have single : z = Finsupp.single w (z w) := by
    ext t
    by_cases h : t = w
    · subst t; rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h]
    by_contra nonzero
    have spec : t ≤ w := supp t fun ht => hs t nonzero ⟨⟨t,ht⟩,rfl⟩
    have tw : t < w := lt_of_le_not_ge spec fun rev =>
      h (Specializes.antisymm rev spec).eq
    have lt := Order.coheight_strictAnti tw (by rw [hd]; exact ENat.natCast_lt_top _)
    rw [hd,hz t nonzero] at lt
    exact (lt_irrefl _ lt)
  exact ⟨z w, (congrArg (cl m) single).trans (cl_single _ _)⟩

omit [QuasiCompact p] [AlgebraicGeometry.IsIntegral X] in
theorem action_open (U : X.Opens) [AlgebraicGeometry.IsNoetherian (U : Scheme)]
    (u : QuasiProjective (U.ι ≫ᵧ p)) (L M : Line X) (m : ℤ) (z : CH X m) :
    openChow U.ι m (Polar.pairing (first L q m) (first M q m) n z) =
      Polar.pairing (first (L.pull U.ι) u m) (first (M.pull U.ι) u m) n
        (openChow U.ι m z) := by
  have pow {G D : Type} [AddCommGroup G] [AddCommGroup D] (φ : G →+ D)
      (a : AddMonoid.End G) (b : AddMonoid.End D)
      (eq : ∀ y, φ (a y) = b (φ y)) (j : ℕ) (y : G) :
      φ ((a^j) y) = (b^j) (φ y) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ']
      exact (eq _).trans (congrArg b ih)
  rw [Polar.pair_apply,Polar.pair_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have pos := Spread.first_open U.ι q u M m
  have neg (a : CH X m) : openChow U.ι m ((-first L q m) a) =
      (-first (L.pull U.ι) u m) (openChow U.ι m a) :=
    (map_neg _ _).trans (congrArg Neg.neg (Spread.first_open U.ι q u L m a))
  rw [pow _ _ _ neg,pow _ _ _ pos]

theorem off_zero {x z : Family X (n+1)}
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x) (hz : ∀ i, M.IsSection (z i))
    (orth : Polar.form x z = 0) (U : X.Opens)
    (onU : ∀ t ∈ U, ∃ i, IsUnit (z i t)) (m : ℤ) (a : CH X m) :
    openChow U.ι m (Polar.pairing (first L q m) (first M q m) (n+1) a) = 0 := by
  by_cases emp : Nonempty U
  case neg =>
    have e : openChow U.ι m = 0 := by
      apply ext_prime
      intro t
      exact openChow_boundary _ _ fun ⟨u,_⟩ => emp ⟨u⟩
    rw [e]
    rfl
  have : AlgebraicGeometry.IsNoetherian (U : Scheme) := Diagonal.noeth (U.ι ≫ᵧ p)
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have qp : QuasiProjective (U.ι ≫ᵧ p) := by
    obtain ⟨n,i,hi,e⟩ := q
    exact ⟨n,CategoryStruct.comp U.ι i,inferInstance,by rw [Category.assoc,e]⟩
  have gz : Spans (Homogeneous.read U.ι z) := by
    intro t
    obtain ⟨i,hi⟩ := onU (U.ι t) t.property
    exact ⟨i,hi.map _⟩
  have zero := Polar.orthogonal qp (fun i => section_read (hx i) U.ι) (gx.base U.ι)
    (fun i => section_read (hz i) U.ι) gz (Polar.zero_base orth U.ι) m
  rw [action_open q U qp,zero]
  rfl

#print axioms at_one
#print axioms action_open
#print axioms off_zero
end H4.Stacks433.Plane
end
