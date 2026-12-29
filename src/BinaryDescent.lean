import BinaryCoordinates
import FullFrame
import NoPlane

/-!
# Quadratic descent of a totally isotropic plane

For y = u + t v, pair the second vector with v and subtract the
unique multiple of y killing this pairing. Orthogonality to both
u and v then descends separately in each of the two coordinates.
-/

namespace Kap15
open Subform Binary Module
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {a : Fin n → F}

theorem Binary.adjust {A x y V : Fin n → E}
    (li : LinearIndependent E ![x,y])
    (hx : Q A x = 0) (hy : Q A y = 0) (hxy : B A x y = 0) (hn : B A V y ≠ 0) :
    ∃ z : Fin n → E, z ≠ 0 ∧ Q A z = 0 ∧ B A y z = 0 ∧ B A V z = 0 := by
  let c := B A V x / B A V y
  let z := fun i => 1*x i - c*y i
  refine ⟨z,?_,?_,?_,?_⟩
  · intro hz
    apply (linearIndependent_fin2.mp li).2 c
    funext i
    have hi := congrFun hz i
    change c*y i = x i
    exact (sub_eq_zero.mp (by simpa only [z,one_mul,Pi.zero_apply] using hi : x i - c*y i = 0)).symm
  · unfold z
    rw [Qline,hx,hy,hxy]
    ring
  · unfold z
    rw [Bline,Bsym A y x,Bself,hxy,hy]
    ring
  · unfold z c
    rw [Bline,one_mul,div_mul_cancel₀ _ hn,sub_self]

theorem Binary.gram_four {v u w z : Fin n → F} {d : F}
    (hu : Q a u = -d * Q a v) (hz : Q a z = -d * Q a w)
    (hvu : B a v u = 0) (hwz : B a w z = 0)
    (hvw : B a v w = 0) (hvz : B a v z = 0)
    (huw : B a u w = 0) (huz : B a u z = 0) :
    Gram a ![v,u,w,z] ![Q a v,-d*Q a v,Q a w,-d*Q a w] := by
  have h₁ : B a u v = 0 := (Bsym _ _ _).trans hvu
  have h₂ : B a w v = 0 := (Bsym _ _ _).trans hvw
  have h₃ : B a z v = 0 := (Bsym _ _ _).trans hvz
  have h₄ : B a w u = 0 := (Bsym _ _ _).trans huw
  have h₅ : B a z u = 0 := (Bsym _ _ _).trans huz
  have h₆ : B a z w = 0 := (Bsym _ _ _).trans hwz
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Bself,hu,hz,hvu,hwz,hvw,hvz,huw,huz,h₁,h₂,h₃,h₄,h₅,h₆]

set_option maxHeartbeats 650000 in
theorem binary_descent [FiniteDimensional F E] [NeZero (2 : F)]
    (h : finrank F E = 2) (ha : Aniso a)
    (hp : ¬ NoPlane (fun i => algebraMap F E (a i))) :
    ∃ (r s d : F) (w : Fin 4 → Fin n → F), r ≠ 0 ∧ s ≠ 0 ∧ d ≠ 0 ∧
      Gram a w ![r,-d*r,s,-d*s] := by
  unfold NoPlane at hp
  push Not at hp
  obtain ⟨x,y,li,hx,hy,hxy,_⟩ := hp
  obtain ⟨d,t,hd,hs,ht⟩ := generator h
  obtain ⟨v,u,hv,hu,hvu,ey⟩ := direction h ha hs ht
    (show y ≠ 0 from (linearIndependent_fin2.mp li).1) hy
  let A := fun i => algebraMap F E (a i)
  let U := fun i => algebraMap F E (u i)
  let V := fun i => algebraMap F E (v i)
  have hn : B A V y ≠ 0 := by
    intro he
    exact hv ((Bself a v).symm.trans (project_pair ht ey (w := v) (a := a) he).2)
  obtain ⟨z,hz,hq,hyz,hvz⟩ := Binary.adjust (A := A) (V := V) li hx hy hxy hn
  have huz : B A U z = 0 := by
    rw [Bsym] at hyz
    rw [pair_coords ey] at hyz
    rw [Bsym] at hvz
    rw [hvz,zero_mul,add_zero] at hyz
    exact (Bsym _ _ _).trans hyz
  obtain ⟨w,r,hw,hr,hwr,ez⟩ := direction h ha hs ht hz hq
  obtain ⟨hvr,hvw⟩ := project_pair ht ez (w := v) (a := a) hvz
  obtain ⟨hur,huw⟩ := project_pair ht ez (w := u) (a := a) huz
  exact ⟨Q a v,Q a w,d,![v,u,w,r],hv,hw,hd,gram_four hu hr hvu hwr hvw hvr huw hur⟩

end Kap15
