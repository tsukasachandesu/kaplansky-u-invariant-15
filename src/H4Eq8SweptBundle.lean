import H4Eq8Directions
import H4Eq8Square

/-! # Projective line bundle of the actual square

Every sector remembers both quadratic kernels. The charts also retain the
parameter point in the common field and the chosen coordinates of the frame.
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

open Homogeneous H4.Work.T06
variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ}

structure Sector (Q : Square s d) where
  W : Q.B.Y.Opens
  affine : IsAffineOpen W
  r : Pair s.w
  ni : s.v r.1.val ≠ 0
  nj : s.v r.2.val ≠ 0
  u : Spec (.of L) ⟶ W.toScheme
  integral : IsIntegral W.toScheme
  point : u ≫ₘ W.ι = Q.z
  generic : ∀ t, u t = genericPoint W.toScheme
  dir : Directions u s.v s.w r
  i : Fin (s.n+1)
  j : Fin (s.n+1)
  align : Aligned r i j
  hp : ⊤ ≤ Q.z ⁻¹ᵁ W
  c : Γ(Q.B.Y,W)
  coeff : atPoint Q.z W hp c = (s.v j / s.v i)^2
  ne : c ≠ 0
  finite : Equation.Defines (atPoint Q.z W hp) (s.v j / s.v i)
    ((Polynomial.X : Polynomial Γ(Q.B.Y,W))^2 - Polynomial.C c)
  reverse : Equation.Defines (atPoint Q.z W hp) (s.v j / s.v i)⁻¹
    (1 - Polynomial.C c * (Polynomial.X : Polynomial Γ(Q.B.Y,W))^2)

theorem Square.sector (Q : Square s d) (b : Q.B.Y) : ∃ C : Sector Q, b ∈ C.W := by
  have ex : Q.z ≫ₘ Q.f ≫ₘ V.f ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← Category.assoc,Q.point,s.scalar]
  obtain ⟨U,hu,r,i,j,hb,hw,al,hi,hj,hp,c,ec,nc,h₁,h₂⟩ := Q.local_equations b
  let W := Q.f ⁻¹ᵁ U ⊓ Q.g ⁻¹ᵁ window k (Q.o.symm (r,i))
  have nn : s.v r.1.val * s.v r.2.val ≠ 0 := by rw [al.mul]; exact mul_ne_zero hi hj
  let := (scalar (Q.f ≫ₘ V.f ≫ₘ p) W).toAlgebra
  obtain ⟨_,_,_,hf,_,a,ea,_,ga⟩ := lower_chart Q.f Q.g Q.eq Q.closed Q.z Q.generic ex Q.o Q.row
    hu b hb.1 al hb.2
  obtain ⟨u,it,eu,gu,inj,sub⟩ := in_open Q.z Q.generic hw hp
  obtain ⟨R,pr,sr,er⟩ := split_data u r (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn) inj (by
    intro l
    apply sub
    rw [← ea]
    change _ ∈ a.range
    rw [ga]
    exact Algebra.subset_adjoin (lower_coeff r al hi hj _ l))
  exact ⟨⟨W,hw,r,left_ne_zero_of_mul nn,right_ne_zero_of_mul nn,u,it,eu,gu,
    ⟨R,pr,sr,er⟩,i,j,al,hp,c,ec,nc,h₁,h₂⟩,hb⟩

variable {Q : Square s d}

structure Swept (Q : Square s d) where
  T : Scheme.{0}
  π : T ⟶ Q.B.Y
  b : T ⟶ projectiveSpace k s.n
  eq : π ≫ₘ Q.B.f ≫ₘ p = b ≫ₘ projectiveMap k s.n
  z : Spec (.of (RatFunc L)) ⟶ T
  integral : IsIntegral T
  closed : IsClosedImmersion (pullback.lift π b eq)
  proper : IsProper π
  qp : QuasiProjective (π ≫ₘ Q.B.f ≫ₘ p)
  base : z ≫ₘ π = Spec.map (CommRingCat.ofHom (algebraMap L (RatFunc L))) ≫ₘ Q.z
  generic : ∀ t, z t = genericPoint T
  row : Reads (sweep s.v s.w) (z ≫ₘ b)

theorem Square.swept (Q : Square s d) : Nonempty (Swept Q) := by
  obtain ⟨T,π,b,e,z,it,hc,hp,qp,ez,gz,hr⟩ := sweep_image Q.B Q.z s.mix
  exact ⟨⟨T,π,b,e,z,it,hc,hp,qp,ez,gz,hr⟩⟩

abbrev Sector.base (C : Sector Q) := C.W.ι ≫ₘ Q.B.f ≫ₘ p
abbrev Sector.line (C : Sector Q) := pullback (projectiveMap k 1) C.base
abbrev Sector.down (C : Sector Q) := pullback.snd (projectiveMap k 1) C.base
abbrev Sector.param (C : Sector Q) := pullback.fst (projectiveMap k 1) C.base

theorem Sector.line_integral (C : Sector Q) : IsIntegral C.line := by
  have := C.integral
  have := Hironaka.isNoetherian_of_locallyOfFiniteType (Q.B.f ≫ₘ p)
  have := properProjectiveMap k 1
  have h := EulerGeometry.Polar.ambient_charts (IsPullback.of_hasPullback (projectiveMap k 1) C.base)
  have := h.integral
  have := h.smooth
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.down

theorem Swept.chart (M : Swept Q) (C : Sector Q) :
    ∃ (j : C.line ⟶ M.T) (z : Spec (.of (RatFunc L)) ⟶ C.line),
      IsPullback j C.down M.π C.W.ι ∧ z ≫ₘ j = M.z ∧
      (letI := C.line_integral; ∀ t, z t = genericPoint C.line) ∧
      Reads ![1,sweep s.v s.w C.r.2.val / sweep s.v s.w C.r.1.val] (z ≫ₘ C.param) ∧
      Homogeneous.Same (fun l => std (j ≫ₘ M.b) (C.dir.pick l)) (std C.param) := by
  have := M.integral
  have := M.proper
  have := C.integral
  have := C.line_integral
  have := properProjectiveMap k 1
  have h := (IsPullback.of_hasPullback (projectiveMap k 1) C.base).flip
  obtain ⟨z,ez,gz,hr⟩ := line_test h C.u C.generic C.ni C.nj C.r.1.property C.r.2.property
  have w : z ≫ₘ C.down ≫ₘ C.W.ι = M.z ≫ₘ M.π := by
    rw [← Category.assoc,show z ≫ₘ C.down = _ from ez,Category.assoc,C.point,M.base]
  obtain ⟨j,hj,ej,he⟩ := C.dir.toSplitRow.chart C.W.ι h M.π M.b M.eq M.closed z gz M.z
    M.generic w _ hr (C.dir.swept C.ni C.nj _ ez M.row)
  exact ⟨j,z,hj,ej,gz,hr,he⟩

theorem Swept.charts (M : Swept Q) : Fiber.Charts (Q.B.f ≫ₘ p) M.π (frames (axis M.b)) 1 := by
  choose C hc using Q.sector
  let W : Q.B.Y → Q.B.Y.Opens := fun y => (C y).W
  have cov : iSup W = ⊤ := by
    apply top_unique
    exact fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y,hc y⟩
  refine ⟨Q.B.Y.openCoverOfIsOpenCover W cov,fun y => ?_⟩
  obtain ⟨j,_,pb,_,_,_,same⟩ := M.chart (C y)
  refine ⟨j,pb,?_⟩
  have h : Homogeneous.Same (fun l => Homogeneous.read j (std M.b) ((C y).dir.pick l))
      (std (C y).param) := by rw [std_read]; exact same
  exact change_of_standard j (C y).param (fun l => section_read (std_regular M.b ((C y).dir.pick l)) j) h

def Swept.total (M : Swept Q) : Source p where
  Y := M.T
  f := M.π ≫ₘ Q.B.f
  integral := M.integral
  smooth := by have := M.charts.smooth; rw [Category.assoc]; infer_instance
  proper := by have := M.proper; infer_instance
  compact := by have := M.proper; rw [Category.assoc]; infer_instance
  qp := by rw [Category.assoc]; exact M.qp

theorem Square.line_bundle (Q : Square s d) :
    ∃ (T : Source p) (π : T.Y ⟶ Q.B.Y) (b : T.Y ⟶ projectiveSpace k s.n)
      (z : Spec (.of (RatFunc L)) ⟶ T.Y), π ≫ₘ Q.B.f = T.f ∧
      Fiber.Charts (Q.B.f ≫ₘ p) π (frames (axis b)) 1 ∧
      z ≫ₘ π = Spec.map (CommRingCat.ofHom (algebraMap L (RatFunc L))) ≫ₘ Q.z ∧
      (∀ t, z t = genericPoint T.Y) ∧ Reads (sweep s.v s.w) (z ≫ₘ b) := by
  obtain ⟨M⟩ := Q.swept
  exact ⟨M.total,M.π,M.b,M.z,rfl,M.charts,M.base,M.generic,M.row⟩

#print axioms Square.sector
#print axioms Square.swept
#print axioms Sector.line_integral
#print axioms Swept.chart
#print axioms Swept.charts
#print axioms Square.line_bundle
end H4.LM.Corrected.Pencil.Diagonal
end
