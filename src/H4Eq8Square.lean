import H4Eq8SquareModel

/-! # One geometric squaring, before computing the degree-two divisor class

Both models are constructed. The same field point on the base and the same
endomorphism of its field work for the next stage. No equality between the
value of the upper graph and twice the value of the lower image is assumed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open Desingularization.Blowup
variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}

/-- Data retained between squarings. The map to `V` need not be dominant. -/
structure Stage (V D : Source p) (ρ : L →ₐ[k] L) (x : Spec (.of L) ⟶ V.Y) where
  f : D.Y ⟶ V.Y
  base : f ≫ₘ V.f = D.f
  n : ℕ
  g : D.Y ⟶ projectiveSpace k n
  eq : f ≫ₘ V.f ≫ₘ p = g ≫ₘ projectiveMap k n
  closed : IsClosedImmersion (pullback.lift f g eq)
  z : Spec (.of L) ⟶ D.Y
  point : z ≫ₘ f = x
  generic : ∀ t, z t = genericPoint D.Y
  scalar : x ≫ₘ V.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L))
  fixed : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ x = x
  v : Fin (n+1) → L
  u : k
  w : Fin (n+1) → ℤ
  row : Reads v (z ≫ₘ g)
  ne : u ≠ 0
  inj : Function.Injective fun j : ℤ => u ^ j
  scale : Scaled ρ v u w
  mix : Mixed v w

/-- The smooth blowup `A` and the smooth lower image `B`. We retain the
unnormalized coordinates for the quadratic equations on each aligned chart. -/
structure Square (s : Stage V D ρ x) [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p]
    [CompactSpace P] (d : ℤ) where
  A : Source p
  π : A.Y ⟶ D.Y
  overD : π ≫ₘ D.f = A.f
  I : D.Y.IdealSheafData
  center : MixedIdeal s.g s.w I
  blow : IsBlowupAlongIdealSheaf π I
  m : ℕ
  r : Fin (m+1) ≃ Pair s.w
  H : A.Y ⟶ projectiveSpace k m
  eqH : π ≫ₘ D.f ≫ₘ p = H ≫ₘ projectiveMap k m
  graph : IsClosedImmersion (pullback.lift π H eqH)
  y : Spec (.of L) ⟶ A.Y
  lift : y ≫ₘ π = s.z
  gy : ∀ t, y t = genericPoint A.Y
  products : Reads (crossRow r s.v) (y ≫ₘ H)
  val : bareValue d A = bareValue d D
  upper : Upper k x s.v s.w
  B : Source p
  f : B.Y ⟶ V.Y
  base : f ≫ₘ V.f = B.f
  t : ℕ
  o : Fin (t+1) ≃ Pair s.w × Fin (s.n+1)
  g : B.Y ⟶ projectiveSpace k t
  eq : f ≫ₘ V.f ≫ₘ p = g ≫ₘ projectiveMap k t
  closed : IsClosedImmersion (pullback.lift f g eq)
  z : Spec (.of L) ⟶ B.Y
  point : z ≫ₘ f = x
  generic : ∀ a, z a = genericPoint B.Y
  row : Reads (nextRow s.v s.w ∘ o) (z ≫ₘ g)

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

theorem Stage.square (s : Stage V D ρ x) (d : ℤ) : Nonempty (Square s d) := by
  have eb : s.f ≫ₘ V.f ≫ₘ p = D.f ≫ₘ p := by rw [← Category.assoc,s.base]
  have ex : s.z ≫ₘ s.f ≫ₘ V.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← Category.assoc,s.point,s.scalar]
  have fx : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ s.z ≫ₘ s.f = s.z ≫ₘ s.f := by
    rw [s.point,s.fixed]
  obtain ⟨m,r,I,A,π,H,y,eqH,ci,_,_,bl,ov,hc,ey,gy,cr,va⟩ := mixed_graph D (V.f ≫ₘ p)
    s.f eb s.g s.eq s.closed s.z s.generic ex fx s.row s.scale s.ne s.inj s.mix d
  have sm : Smooth (π ≫ₘ D.f ≫ₘ p) := by rw [← Category.assoc,ov]; infer_instance
  have up : Upper k (s.z ≫ₘ s.f) s.v s.w := by
    intro U hu hf l i j al ni nj
    exact upper_chart s.f s.g s.eq s.closed s.z s.generic ex s.row r π H eb eqH hc y ey gy cr
      hu hf al ni nj
  rw [s.point] at up
  obtain ⟨t,⟨o⟩⟩ := s.mix.order
  obtain ⟨B,f,g,e,z,b,c,pz,gz,row⟩ := square_model V x s.scalar s.fixed s.scale s.ne s.inj s.mix up o
  exact ⟨⟨A,π,ov,I,ci,bl,m,r,H,eqH,hc,y,ey,gy,cr,va,up,B,f,b,t,o,g,e,c,z,pz,gz,row⟩⟩

theorem Square.again {s : Stage V D ρ x} {d : ℤ} (Q : Square s d) :
    Nonempty (Stage V Q.B ρ x) := by
  obtain ⟨v,u,w,row,ne,inj,sc,mix⟩ := Reads.next_mixed s.scale s.ne s.inj s.mix Q.o Q.row
  exact ⟨⟨Q.f,Q.base,Q.t,Q.g,Q.eq,Q.closed,Q.z,Q.point,Q.generic,s.scalar,s.fixed,v,u,w,row,
    ne,inj,sc,mix⟩⟩

theorem Square.local_equations {s : Stage V D ρ x} {d : ℤ} (Q : Square s d) (b : Q.B.Y) :
    ∃ (U : V.Y.Opens) (_ : IsAffineOpen U) (r : Pair s.w) (i j : Fin (s.n+1)),
      let W := Q.f ⁻¹ᵁ U ⊓ Q.g ⁻¹ᵁ window k (Q.o.symm (r,i))
      b ∈ W ∧ IsAffineOpen W ∧ Aligned r i j ∧ s.v i ≠ 0 ∧ s.v j ≠ 0 ∧
      ∃ (hp : ⊤ ≤ Q.z ⁻¹ᵁ W) (c : Γ(Q.B.Y,W)),
      atPoint Q.z W hp c = (s.v j / s.v i)^2 ∧ c ≠ 0 ∧
      Equation.Defines (atPoint Q.z W hp) (s.v j / s.v i) ((Polynomial.X : Polynomial Γ(Q.B.Y,W))^2 - Polynomial.C c) ∧
      Equation.Defines (atPoint Q.z W hp) (s.v j / s.v i)⁻¹
        (1 - Polynomial.C c * (Polynomial.X : Polynomial Γ(Q.B.Y,W))^2) := by
  have ex : Q.z ≫ₘ Q.f ≫ₘ V.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← Category.assoc,Q.point,s.scalar]
  have fx : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ Q.z ≫ₘ Q.f = Q.z ≫ₘ Q.f := by
    rw [Q.point,s.fixed]
  have : LocallyOfFiniteType (Q.f ≫ₘ V.f ≫ₘ p) := by rw [← Category.assoc,Q.base]; infer_instance
  obtain ⟨U,hU,hb,_⟩ := exists_isAffineOpen_mem_and_subset (show Q.f b ∈ (⊤ : V.Y.Opens) from trivial)
  obtain ⟨r,i,j,al,hr⟩ := aligned_cover Q.f Q.g Q.eq Q.closed Q.z Q.generic ex Q.o Q.row hU b hb
  obtain ⟨aw,_,ni,nj,h⟩ := quotient_chart Q.f Q.g Q.eq Q.closed Q.z Q.generic ex Q.o Q.row fx
    s.scale s.ne s.inj (by rw [Q.point]; exact Q.upper) hU b hb al hr
  exact ⟨U,hU,r,i,j,⟨hb,hr⟩,aw,al,ni,nj,h⟩

#print axioms Stage.square
#print axioms Square.again
#print axioms Square.local_equations
end H4.LM.Corrected.Pencil.Diagonal
end
