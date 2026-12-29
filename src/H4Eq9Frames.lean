import H4Eq9Basis
import H4Eq9DirExit

/-! # 式 (9)　実際の十五列から接方向の検出に必要な枠を構成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Kap15
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.Work.T17 H4.Work.T10.Family
open H4.LM H4.LM.Bertini H4.Stacks433.Eq9Dir H4.Stacks433.Homogeneous
open H4.Stacks433.Two.Ground Hironaka
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

abbrev All := (Fin 6 ⊕ Fin 6) ⊕ Fin 3
abbrev lhs (i : Fin 6) : All := .inl (.inl i)
abbrev rhs (i : Fin 6) : All := .inl (.inr i)

variable {F : Type} [Field F] {f : K₀ →+* F} {S : Place (proj f)}

structure Adapted (S : Place (proj f)) where
  G : Rows S.X All
  mem : ∀ i, inside S.g (G.a (lhs i))
  neg : ∀ i, G.L (rhs i) = A3.dual (G.L (lhs i))
  inner : ∀ i j x, G.b (rhs i) j x = G.a (lhs i) j x *
    stalkAlgebraMap F (CategoryStruct.comp S.g (proj f)) x (coeff f j)

namespace Adapted
variable (P : Adapted S)

def left : Rows S.X (Fin 6) := P.G.reindex lhs (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))

def frame [CharZero F] : Eq9Dir.Frames f S.g :=
  framesOfRows f S.g P.G (fun i => basis_expression _ (P.mem i))
    (fun i j x => (P.inner i j x).trans (mul_comm _ _))

end Adapted

variable [CharZero F] {D : Source (proj f)} {H : Line D.Y}
    (w : Witness (A := Two.Ground.bundle f) (hyperplane f) H S)

include w in
theorem adapt_six (R : Rows S.X (Fin 6)) (mem : ∀ i, inside S.g (R.a i)) :
    ∃ (T : Place (proj f)) (_ : Witness (A := Two.Ground.bundle f) (hyperplane f) H T),
      Nonempty (Adapted T) := by
  let M := R.twelve (diagUnits S.g) (diag_regular S.g) (isotropic R mem)
  obtain ⟨T,g,z,G,r,e⟩ := fifteen w M (by simp)
  refine ⟨T,z,⟨G,?_,?_,?_⟩⟩
  · intro i
    rw [(e (.inl i)).1,← r]
    exact inside_pull (mem i) g
  · intro i
    rw [(e (.inl i)).2.2,(e (.inr i)).2.2]
    exact pull_dual g (R.L i)
  · intro i j x
    rw [(e (.inr i)).2.1,(e (.inl i)).1,← r]
    change (g.stalkMap x).hom (Eq9Dir.extd _ (R.cols (g x)) i j) =
      (g.stalkMap x).hom (R.a i j (g x)) * _
    rw [Eq9Dir.extd,Matrix.mul_diagonal,map_mul,Category.assoc,← const_pull]
    rfl

include w in
theorem adapted : ∃ (T : Place (proj f))
    (_ : Witness (A := Two.Ground.bundle f) (hyperplane f) H T), Nonempty (Adapted T) := by
  obtain ⟨v,h,g,pv⟩ := six_column f
  obtain ⟨T,z,R,m⟩ := six w (planeLaw f) (atlas f) v h g pv 6 le_rfl
  exact adapt_six z R m

#print axioms Adapted.frame
#print axioms adapt_six
#print axioms adapted
end H4.Stacks433.Eq9
end
