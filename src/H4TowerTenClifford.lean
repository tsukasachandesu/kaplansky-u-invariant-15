import H4TowerTenVolume
import FrameDomain

/-! # 十作用からの Clifford 同型と符号付き判別式

十作用の表現は像の次元だけで同型になる。全作用と反交換する
二乗が 1 の元があれば、体積元との積は中心に入る。
像の次元の比較は FrameThirteen.thirteen_equiv と同じ議論を用いる。
-/
noncomputable section
open Kap15 Kap15.Index Kap15.Nine CliffordAlgebra Module
open QuadraticMap PfTenKNCliffordVolume
namespace H4.Tower.Ten
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 575000

variable {F : Type} [Field F]
variable {A : Type} [Ring A] [Algebra F A] [Nontrivial A] [FiniteDimensional F A]
variable {w : Fin 10 → F} {g : Fin 10 → A}

theorem full_clifford [Invertible (2:F)] (hw : ∀ i, w i ≠ 0)
    (hs : ∀ i, g i * g i = algebraMap F A (w i))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j*g i))
    (dim : finrank F A = 1024) :
    ∃ e : CliffordAlgebra (Diag w) ≃ₐ[F] A, ∀ x, e (ι (Diag w) x) = letters g x := by
  have he : finrank F (CliffordAlgebra (Diag w)) = finrank F A := by
    rw [Kap15.PfTenKNHyperbolicClifford.finrank_clifford,Module.finrank_pi,Fintype.card_fin,dim]
    decide
  have : FiniteDimensional F (CliffordAlgebra (Diag w)) :=
    FiniteDimensional.of_finrank_pos (by rw [he,dim]; decide)
  let f : CliffordAlgebra (Diag w) →ₐ[F] A :=
    CliffordAlgebra.lift _ ⟨letters g,letters_square hs ht⟩
  have hmem (i) : g i ∈ f.range := by
    let x := ι (Diag w) (Pi.single i 1)
    refine ⟨x,?_⟩
    change (CliffordAlgebra.lift _ _) (ι (Diag w) _) = _
    rw [CliffordAlgebra.lift_ι_apply]
    change (∑ j, (Pi.single i 1 : Fin 10 → F) j • g j) = g i
    simp [Pi.single_apply]
  have : Module.Finite F f.range := Module.Finite.of_surjective
    f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  have hin : 2^10 ≤ finrank F f.range := by
    by_contra! h
    apply no_frame_below_pow (K := F) (A := f.range) (I := Fin 10)
      (by decide) (by simpa using h) w hw
    refine ⟨fun i => ⟨g i,hmem i⟩,?_,?_⟩
    · intro i;rw [pow_two];exact Subtype.ext (hs i)
    · intro i j h;exact Subtype.ext (ht i j h)
  have surj : Function.Surjective f.toLinearMap := by
    rw [←LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (f.toLinearMap.finrank_range_le.trans he.le) (dim.le.trans hin)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr surj
  exact ⟨AlgEquiv.ofBijective f ⟨inj,surj⟩,fun x => CliffordAlgebra.lift_ι_apply _ _ _⟩

omit [FiniteDimensional F A] in
theorem signed_square [Algebra.IsCentral F A]
    (e : CliffordAlgebra (Diag w) ≃ₐ[F] A) (J : A) (hj : J * J = 1)
    (ha : ∀ x, e (ι (Diag w) x) * J = -(J * e (ι (Diag w) x))) :
    ∃ s : F, s ^ 2 = -(∏ i, w i) := by
  let z := e (diagonalVolume w)
  have hz : z * z = algebraMap F A (-(∏ i, w i)) := by
    rw [show z = e (diagonalVolume w) from rfl,←map_mul,diagonalVolume_sq w 5 (by decide),AlgEquiv.commutes]
    norm_num
  have center : z * J ∈ Subalgebra.center F A := by
    rw [Subalgebra.mem_center_iff]
    intro b
    obtain ⟨x,rfl⟩ := e.surjective b
    induction x using CliffordAlgebra.induction with
    | algebraMap a => rw [e.commutes,Algebra.commutes]
    | ι x =>
      have anti : e (ι (Diag w) x) * z = -(z * e (ι (Diag w) x)) := by
        apply eq_neg_of_add_eq_zero_left
        rw [show z = e (diagonalVolume w) from rfl,←map_mul,←map_mul,←map_add,diagonalVolume_anti w 5 (by decide),map_zero]
      rw [←mul_assoc,anti,neg_mul,mul_assoc,ha,mul_neg,neg_neg,mul_assoc]
    | mul x y hx hy => rw [map_mul,mul_assoc,hy,←mul_assoc,hx,mul_assoc]
    | add x y hx hy => rw [map_add,add_mul,hx,hy,mul_add]
  obtain ⟨s,hs⟩ := (Algebra.IsCentral.mem_center_iff F).mp center
  have comm : J * z = z * J := by
    have e' := (Subalgebra.mem_center_iff.mp center) J
    rw [mul_assoc z,hj,mul_one] at e'
    exact (congrArg (fun x => J*x) e'.symm).trans (by rw [←mul_assoc,hj,one_mul])
  refine ⟨s,(algebraMap F A).injective ?_⟩
  rw [pow_two,map_mul,←hs,mul_assoc,←mul_assoc J,comm,mul_assoc z J,hj,mul_one,hz]

theorem split_data [Invertible (2:F)] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (dim : finrank F V = 32) (hw : ∀ i, w i ≠ 0)
    {u : Fin 10 → End F V} (hs : ∀ i, u i * u i = algebraMap F _ (w i))
    (ht : ∀ i j, i ≠ j → u i * u j = -(u j * u i))
    (J : End F V) (hj : J * J = 1) (ha : ∀ i, u i * J = -(J * u i)) :
    (∃ s : F, s ^ 2 = -(∏ i, w i)) ∧
      Nonempty (CliffordAlgebra (Diag w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=F) (by rw [dim]; decide)
  have hd : finrank F (End F V) = 1024 := by
    rw [Module.finrank_linearMap F F,dim]
  obtain ⟨e,he⟩ := full_clifford hw hs ht hd
  refine ⟨signed_square e J hj ?_,
    ⟨e.trans (LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq F V dim))⟩⟩
  intro x
  rw [he]
  change (∑ i, x i • u i) * J = -(J * ∑ i, x i • u i)
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,ha,mul_smul_comm,smul_neg]

#print axioms split_data
#print axioms full_clifford
#print axioms signed_square
end H4.Tower.Ten
end
