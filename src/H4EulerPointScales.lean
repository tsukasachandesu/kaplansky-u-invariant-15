import H4EulerGroundEven

/-! # 六つの双曲対と三座標

十五個の対角係数から、最初の六成分を主小行列に使える双曲座標を作る。
座標変換は分裂体から任意の環への写像に沿って使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
local notation "J" => Fin 6
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

abbrev lo (i : J) : V := i.castAdd 9
abbrev hi (i : J) : V := Fin.natAdd 6 (i.castAdd 3)
abbrev last (i : Fin 3) : V := Fin.natAdd 6 (Fin.natAdd 6 i)

structure Scales {F : Type} [Field F] (f : K₀ →+* F) where
  a : J → F
  b : J → F
  sa : ∀ i, a i ^ 2 = coeff f (lo i)
  sb : ∀ i, b i ^ 2 = - coeff f (hi i)

variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}

theorem closed_scales (f : K₀ →+* F) [IsAlgClosed F] : Nonempty (Scales f) := by
  choose a ha _ using fun i => Eighth.ComplexModel.roots _ (coeff_ne f (lo i))
  choose b hb _ using fun i => Eighth.ComplexModel.roots _ (neg_ne_zero.mpr (coeff_ne f (hi i)))
  exact ⟨a,b,ha,hb⟩

theorem split_scales (f : K₀ →+* F) : Nonempty (Scales ((Family.inclusion f).comp f)) := by
  let r (i) : fieldOfRoots f := ⟨Family.root f i,mem_root f i⟩
  have h (i) : r i ^ 2 = Family.inclusion f (weight f i) := by
    apply Subtype.ext
    exact root_sq f i
  have u : r none ^ 2 = -1 := by
    rw [h,show weight f none = -1 from rfl,map_neg,map_one]
  exact ⟨fun i => r (some (lo i)),fun i => r none * r (some (hi i)),
    fun i => h _,fun i => by rw [mul_pow,u,neg_one_mul,h]; rfl⟩

namespace Scales
variable (c : Scales f) (r : F →+* R)

def X (v : V → R) (i : J) := r (c.a i) * v (lo i) + r (c.b i) * v (hi i)
def Y (v : V → R) (i : J) := r (c.a i) * v (lo i) - r (c.b i) * v (hi i)

theorem left_ne (i : J) : c.a i ≠ 0 := fun h => coeff_ne f _ ((c.sa i).symm.trans (by rw [h]; simp))
theorem right_ne (i : J) : c.b i ≠ 0 :=
  fun h => (neg_ne_zero.mpr (coeff_ne f _)) ((c.sb i).symm.trans (by rw [h]; simp))

theorem quad (v : V → R) :
    ∑ i, r (coeff f i) * v i ^ 2 =
      ∑ i, c.X r v i * c.Y r v i + ∑ j, r (coeff f (last j)) * v (last j) ^ 2 := by
  rw [Fin.sum_univ_add (a:=6) (b:=9),Fin.sum_univ_add (a:=6) (b:=3),
    ← add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change r (coeff f (lo i)) * v (lo i) ^ 2 + r (coeff f (hi i)) * v (hi i) ^ 2 = _
  rw [← c.sa,← neg_eq_iff_eq_neg.mpr (c.sb i),map_neg,map_pow,map_pow,X,Y]
  ring

end Scales

#print axioms closed_scales
#print axioms split_scales
#print axioms Scales.quad

namespace Scales
variable (c : Scales f) (r : F →+* R)

theorem polar (v w : V → R) :
    2 * ∑ i, r (coeff f i) * v i * w i =
      ∑ i, (c.X r v i * c.Y r w i + c.Y r v i * c.X r w i) +
        2 * ∑ j, r (coeff f (last j)) * v (last j) * w (last j) := by
  rw [Fin.sum_univ_add (a:=6) (b:=9),Fin.sum_univ_add (a:=6) (b:=3),
    ← add_assoc,← Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change 2 * (r (coeff f (lo i)) * v (lo i) * w (lo i) +
    r (coeff f (hi i)) * v (hi i) * w (hi i)) = _
  rw [← c.sa,← neg_eq_iff_eq_neg.mpr (c.sb i),map_neg,map_pow,map_pow,X,X,Y,Y]
  ring

theorem lo_recover (v : V → R) (i : J) :
    r (2*c.a i) * v (lo i) = c.X r v i + c.Y r v i := by
  rw [map_mul,map_ofNat,X,Y]
  ring

theorem hi_recover (v : V → R) (i : J) :
    r (2*c.b i) * v (hi i) = c.X r v i - c.Y r v i := by
  rw [map_mul,map_ofNat,X,Y]
  ring

theorem left_unit (i : J) : IsUnit (r (2*c.a i)) := by
  have := charZero_stage f
  exact (isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero (c.left_ne i))).map r

theorem right_unit (i : J) : IsUnit (r (2*c.b i)) := by
  have := charZero_stage f
  exact (isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero (c.right_ne i))).map r

theorem ext {v w : V → R} (x : c.X r v = c.X r w) (y : c.Y r v = c.Y r w)
    (z : ∀ j, v (last j) = w (last j)) : v = w := by
  funext i
  refine Fin.addCases (m:=6) (n:=9) ?_ ?_ i
  · intro j
    apply (c.left_unit r j).mul_right_inj.mp
    change r _ * v (lo j) = r _ * w (lo j)
    rw [c.lo_recover,c.lo_recover,x,y]
  intro t
  refine Fin.addCases (m:=6) (n:=3) ?_ z t
  intro j
  apply (c.right_unit r j).mul_right_inj.mp
  change r _ * v (hi j) = r _ * w (hi j)
  rw [c.hi_recover,c.hi_recover,x,y]

end Scales

#print axioms Scales.polar
#print axioms Scales.ext

namespace Scales
variable (c : Scales f) (r : F →+* R)
    (x y : J → R) (z : Fin 3 → R)

/-- 逆変換。分母は体上で取るので二重数にも同じ式を使える。 -/
def vector : V → R := Fin.addCases (m:=6) (n:=9)
  (fun i => r (2*c.a i)⁻¹ * (x i + y i))
  (Fin.addCases (m:=6) (n:=3) (fun i => r (2*c.b i)⁻¹ * (x i - y i)) z)

@[simp] theorem vector_lo (i : J) :
    c.vector r x y z (lo i) = r (2*c.a i)⁻¹ * (x i + y i) := by simp [lo,vector]
@[simp] theorem vector_hi (i : J) :
    c.vector r x y z (hi i) = r (2*c.b i)⁻¹ * (x i - y i) := by simp [hi,vector]
@[simp] theorem vector_last (i : Fin 3) : c.vector r x y z (last i) = z i := by
  simp [last,vector]

theorem of_inverse [CharZero F] {a : F} (ne : a ≠ 0) (t : R) :
    2 * (r a * (r (2*a)⁻¹ * t)) = t := by
  rw [← mul_assoc,← mul_assoc,← map_ofNat r 2,← map_mul,← map_mul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero ne),map_one,one_mul]

@[simp] theorem X_vector : c.X r (c.vector r x y z) = x := by
  funext i
  have := charZero_stage f
  have h : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map r
  apply h.mul_right_inj.mp
  rw [X,vector_lo,vector_hi,mul_add,of_inverse r (c.left_ne i),of_inverse r (c.right_ne i)]
  ring

@[simp] theorem Y_vector : c.Y r (c.vector r x y z) = y := by
  funext i
  have := charZero_stage f
  have h : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map r
  apply h.mul_right_inj.mp
  rw [Y,vector_lo,vector_hi,mul_sub,of_inverse r (c.left_ne i),of_inverse r (c.right_ne i)]
  ring

end Scales

#print axioms Scales.X_vector
#print axioms Scales.Y_vector

end H4.Stacks433.Two.Ground.PointCut
end
