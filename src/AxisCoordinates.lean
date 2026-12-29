import AxisOpen
import GradedFactor

/-! Extracting a hyperbolic pair on the affine cone. -/
noncomputable section
namespace Kap15.Moving.Cone
open QuadraticMap
variable {F A : Type} [Field F] [CommRing A] [Algebra F A] {n : ℕ}
  {a : Fin (n+2) → F} {x : Fin (n+2) → A} {t : F}

def rest (a : Fin (n+2) → F) : Fin n → F := fun i => a i.succ.succ

theorem decomp (ht : a 1 = - a 0 * t^2) (y : Fin (n+2) → A) :
    diagonal a A y =
      (y 0 - algebraMap F A t*y 1) * (algebraMap F A (a 0)*(y 0 + algebraMap F A t*y 1)) +
        diagonal (rest a) A (fun i => y i.succ.succ) := by
  simp only [diagonal,weightedSumSquares_apply,smul_eq_mul,rest]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change algebraMap F A (a 0) * (y 0 * y 0) + (algebraMap F A (a 1) * (y 1 * y 1) + _) = _
  rw [ht,map_mul,map_neg,map_pow]
  ring

theorem solve_pair {R : Type} [CommRing R] {u v : R} (hu : IsUnit u) (hv : IsUnit v)
    (ht : IsUnit (2:R)) (l r : R) :
    ∃ x y : R, x-v*y = l ∧ u*(x+v*y) = r := by
  obtain ⟨s,hs⟩ := (show u ∣ r from hu.dvd)
  obtain ⟨x,hx⟩ := (show (2:R) ∣ l+s from ht.dvd)
  obtain ⟨y,hy⟩ := (show v ∣ x-l from hv.dvd)
  refine ⟨x,y,?_,?_⟩
  · linear_combination hy
  · rw [hs]
    congr 1
    linear_combination -hy - hx

theorem inj_pair {R : Type} [CommRing R] {u v x y z w : R} (hu : IsUnit u) (hv : IsUnit v)
    (ht : IsUnit (2:R)) (h : x-v*y = z-v*w) (h' : u*(x+v*y) = u*(z+v*w)) :
    x = z ∧ y = w := by
  have hh := hu.mul_right_inj.mp h'
  constructor
  · apply ht.mul_right_inj.mp
    linear_combination h+hh
  · apply hv.mul_right_inj.mp
    apply ht.mul_right_inj.mp
    linear_combination hh-h

theorem axis [CharZero F] (hx : Universal a x) (D : Dilation F x)
    (ha : a 0 ≠ 0) (ht : a 1 = -a 0*t^2) (ht' : t ≠ 0) :
    Axis (rest a) (x 0 - algebraMap F A t*x 1)
      (algebraMap F A (a 0)*(x 0 + algebraMap F A t*x 1)) (fun i => x i.succ.succ) := by
  constructor
  · rw [←decomp ht,hx.null]
  · intro T i j l r w he
    let f := algebraMap F T
    obtain ⟨u,v,hu,hv⟩ := solve_pair (ha.isUnit.map f) (ht'.isUnit.map f)
      (by simpa only [map_ofNat] using (two_ne_zero (α:=F)).isUnit.map f) l r
    let y : Fin (n+2) → T := Fin.cons u (Fin.cons v w)
    have hy : diagonal a T y = 0 := by
      rw [decomp ht]
      change (u-f t*v)*(f (a 0)*(u+f t*v)) + diagonal (rest a) T (fun i => y i.succ.succ) = 0
      rw [hu,hv]
      simpa only [y,Fin.cons_succ] using he
    obtain ⟨g,hg⟩ := hx.represent y hy
    have hg' (i) : g (x i) = y i := congrFun hg i
    refine ⟨g,?_,?_,?_⟩
    · rw [map_sub,map_mul,g.commutes,hg',hg']
      exact hu
    · rw [map_mul,map_add,map_mul,g.commutes,g.commutes,hg',hg']
      exact hv
    · funext i
      change g (x i.succ.succ) = w i
      rw [hg']
      simp [y]
  · intro T _ _ f g hl hr hz
    simp only [map_sub,map_mul,map_add,AlgHom.commutes] at hl hr
    obtain ⟨h0,h1⟩ := inj_pair (ha.isUnit.map (algebraMap F T)) (ht'.isUnit.map (algebraMap F T))
      (by simpa only [map_ofNat] using (two_ne_zero (α:=F)).isUnit.map (algebraMap F T)) hl hr
    apply AlgHom.ext_of_adjoin_eq_top D.generates
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases
    · exact h0
    rename_i i
    cases i using Fin.cases
    · exact h1
    exact congrFun hz _

theorem split_factorial [CharZero F] [IsDomain A] (hx : Universal a x) (D : Dilation F x)
    (hn : 3 ≤ n) (ha : ∀ i, a i ≠ 0) (ht : a 1 = -a 0*t^2) :
    UniqueFactorizationMonoid A := by
  have ht' : t ≠ 0 := by intro h; exact ha 1 (by rw [ht,h];ring)
  haveI := D.noetherian
  exact (axis hx D (ha 0) ht ht').factorial (by simpa using hn) (fun i => ha _)

#print axioms split_factorial
end Kap15.Moving.Cone
end
