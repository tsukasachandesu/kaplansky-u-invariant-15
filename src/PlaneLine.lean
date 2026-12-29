import PlanePowers
import Weighted

/-!
# A line defined over a finite extension

For an isotropic pair x,y over L/K, z = x + T y gives a point over
L(T). A fixed finitely generated coefficient space over F suffices
to recover the entire L-span in every degree over K.
-/

namespace Kap15.Hilbert
open scoped Pointwise
open Subform Module Submodule
variable {L : Type} [Field L] {x y : Fin 15 → L}

theorem plane_minor (hli : LinearIndependent L ![x,y]) :
    ∃ i j, x i * y j - x j * y i ≠ 0 := by
  obtain ⟨h0,hn⟩ := linearIndependent_fin2.mp hli
  have hy : y ≠ 0 := h0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  by_contra! h
  apply hn (x j / y j)
  change (x j / y j) • y = x
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hj]
  exact (sub_eq_zero.mp (h i j)).symm

noncomputable def plane_z (x y : Fin 15 → L) (i : Fin 15) : RatFunc L :=
  algebraMap L (RatFunc L) (x i) + RatFunc.X * algebraMap L (RatFunc L) (y i)

theorem plane_span (hli : LinearIndependent L ![x,y]) :
    span L (Set.range (plane_z x y)) = span L ({1,RatFunc.X} : Set (RatFunc L)) := by
  let f := algebraMap L (RatFunc L)
  let z := plane_z x y
  have hz (i) : z i ∈ span L (Set.range z) := subset_span (Set.mem_range_self _)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_span_pair.mpr ⟨x i,y i,by simp [plane_z,Algebra.smul_def,mul_comm]⟩
  obtain ⟨i,j,he⟩ := plane_minor hli
  let r := x i*y j - x j*y i
  have hr : f r ≠ 0 := (map_ne_zero f).mpr he
  have line (a b : L) : r⁻¹ • (a • z i - b • z j) ∈ span L (Set.range z) :=
    smul_mem _ _ (sub_mem (smul_mem _ a (hz i)) (smul_mem _ b (hz j)))
  have hl : f r = f (x i)*f (y j) - f (x j)*f (y i) := by simp [r]
  apply span_le.mpr
  rintro _ (rfl|h)
  · change 1 ∈ span L (Set.range z)
    convert line (y j) (y i) using 1
    simp only [Algebra.smul_def,z,plane_z,map_inv₀]
    change 1 = (f r)⁻¹ * _
    apply mul_left_cancel₀ hr
    rw [mul_inv_cancel_left₀ hr,mul_one,hl]
    unfold f
    ring
  · rw [Set.mem_singleton_iff.mp h]
    change RatFunc.X ∈ span L (Set.range z)
    convert line (-x j) (-x i) using 1
    simp only [Algebra.smul_def,z,plane_z,map_inv₀,map_neg]
    change RatFunc.X = (f r)⁻¹ * _
    apply mul_left_cancel₀ hr
    rw [mul_inv_cancel_left₀ hr,hl]
    unfold f
    ring

theorem plane_z_isotropic {a : Fin 15 → L} (hx : Q a x = 0) (hy : Q a y = 0)
    (hxy : B a x y = 0) : Q (fun i => algebraMap L (RatFunc L) (a i)) (plane_z x y) = 0 := by
  let f := algebraMap L (RatFunc L)
  let t : RatFunc L := RatFunc.X
  have h := Qline (fun i => f (a i)) (fun i => f (x i)) (fun i => f (y i)) 1 (-t)
  rw [←Qmap,←Qmap,←Bmap,hx,hy,hxy,map_zero] at h
  simpa [t,sub_eq_add_neg] using! h

theorem plane_line (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]
    [Algebra K L] [FiniteDimensional K L] [Algebra F L] [IsScalarTower F K L]
    {a : Fin 15 → K} (hli : LinearIndependent L ![x,y])
    (hx : (∑ i, algebraMap K L (a i) * x i ^ 2) = 0)
    (hy : (∑ i, algebraMap K L (a i) * y i ^ 2) = 0)
    (hxy : (∑ i, algebraMap K L (a i) * x i * y i) = 0) :
    ∃ (z : Fin 15 → RatFunc L) (U : Submodule F (RatFunc L)),
      U.FG ∧ 1 ≤ U ∧ (∑ i, algebraMap K (RatFunc L) (a i) * z i ^ 2) = 0 ∧
      ∀ n : ℕ, finrank K
        ((span K (Set.range z)) ^ n * extend K U : Submodule K (RatFunc L)) =
        finrank K L * (n+1) := by
  let f := (IsScalarTower.toAlgHom K L (RatFunc L)).toLinearMap
  let A := (⊤ : Submodule K L).map f
  have ha : A.FG := (Module.Finite.fg_top (R := K) (M := L)).map f
  have h1 : 1 ∈ A := ⟨1,mem_top,map_one (algebraMap L (RatFunc L))⟩
  obtain ⟨U,hu,hu1,hu'⟩ := expand_constant F A ha h1
  refine ⟨plane_z x y,U,hu,hu1,?_,?_⟩
  · simp only [IsScalarTower.algebraMap_apply K L (RatFunc L)]
    exact plane_z_isotropic (a := fun i => algebraMap K L (a i)) hx hy hxy
  · intro n
    rw [hu']
    unfold A f
    rw [mul_top_rank,extend_pow]
    have he : extend L (span K (Set.range (plane_z x y))) = span L (Set.range (plane_z x y)) :=
      span_span_of_tower _ _ _
    rw [he,plane_span hli,rat_linear_rank]

end Kap15.Hilbert
#print axioms Kap15.Hilbert.plane_line
