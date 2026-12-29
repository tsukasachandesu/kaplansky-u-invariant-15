import LineChoice
import OddPfister

/-!
# A two-plane of degree two modulo four is forced by loss of anisotropy

No tower hypothesis is needed in this implication. In particular it
applies at the first loss along a finite path from the generic form.
-/

namespace Kap15
open Subform
namespace Line
variable {F K : Type} [Field F] [Field K]
variable {a : Fin 15 → F} {b : Fin 16 → F}

theorem diag_eq (hb : Aniso b) (i : Fin 15) :
    diag b i = chartWeight b * b i.castSucc := by
  induction i using Fin.lastCases with
  | last =>
    rw [diag,Fin.snoc_last,chartWeight,inv_mul_cancel₀ (anisotropic_coeff_ne_zero b hb _)]
  | cast i => rw [diag,Fin.snoc_castSucc];rfl

theorem base_eq (hb : Aniso b)
    [Fact (∀ r : ChartFrac F 13, r ^ 2 ≠ radicand (m := 13) b + 0*r)] :
    Q (fun i => algebraMap F (Chart (m := 13) b) (diag b i))
      (fun i => Hilbert.standard (m := 13) b i.castSucc) =
        algebraMap F (Chart (m := 13) b) (-chartConst b) := by
  have he := Hilbert.standard_quad (m := 13) (anisotropic_coeff_ne_zero b hb)
  rw [Fin.sum_univ_castSucc,Hilbert.standard_last,one_pow,mul_one] at he
  simp only [Q,diag_eq hb,chartConst,map_mul,map_neg,mul_assoc,←Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left he,mul_neg]

theorem over_point [CharZero K] [Algebra F K] (hb : Aniso b) {x : Fin 15 → K}
    (hx : AlgebraicIndependent F (front x))
    (hq : Q (fun i => algebraMap F K (diag b i)) x = algebraMap F K (-chartConst b))
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound K 6 (EvenAlg (fun i => algebraMap F K (a i))))
    (hs : ¬Aniso (fun i => algebraMap F K (a i))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (y d : Fin 15 → L), OnLine b y d ∧
      OddNoPlane (fun i => algebraMap F L (a i)) := by
  have hq' : Q (fun i => algebraMap F K (diag b i)) x ≠ 0 :=
    hq.symm ▸ ((map_ne_zero (algebraMap F K)).mpr (const_ne hb))
  obtain ⟨L,iL,j,d,ho,hd,hd',hr,hn⟩ := direction
    (fun i => (map_ne_zero (algebraMap F K)).mpr (ha i)) hi hs
    (fun i => (map_ne_zero (algebraMap F K)).mpr (diag_ne hb i)) hq'
  letI : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨L,iL,inferInstance,algebraMap K L ∘ x,d,⟨?_,ho,hd,hd',joined hx hr⟩,hn⟩
  have he := congrArg (algebraMap K L) hq
  rw [Qmap] at he
  exact he

set_option maxHeartbeats 750000 in
theorem choose_line [CharZero F] (ha : Aniso a) (hb : Aniso b) (hi : LargeIndex a)
    (hp : Pencil a b) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (x d : Fin 15 → L), OnLine b x d ∧
      OddNoPlane (fun i => algebraMap F L (a i)) := by
  have hb' := anisotropic_coeff_ne_zero b hb
  have ha' := anisotropic_coeff_ne_zero a ha
  have := chart_field (m := 13) b hb'
  let K := Chart (m := 13) b
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have path : ChartPath F K (algebraMap F K) [16] :=
    ChartPath.cons (m := 13) b hb' (ChartPath.nil K)
  have hindex : IndexBound K 6 (EvenAlg (fun i => algebraMap F K (a i))) :=
    path.bound (n := 7) a ha' (hi.bound ha')
  let x : Fin 15 → K := fun i => Hilbert.standard (m := 13) b i.castSucc
  have hx : AlgebraicIndependent F (front x) := standard_indep (m := 13) b
  exact over_point hb hx (base_eq hb) ha' hindex (hp.not_aniso hb)

end Line

theorem Pencil.has_two_plane {F : Type} [Field F] [CharZero F]
    {a : Fin 15 → F} {b : Fin 16 → F} (hp : Pencil a b)
    (ha : Aniso a) (hb : Aniso b) (hi : LargeIndex a) : HasTwoPlane a := by
  obtain ⟨L,iL,j,x,d,g,hn⟩ := Line.choose_line ha hb hi hp
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨U,V,_,hV,he,ho⟩ := hp
  exact Line.has_plane ha hb g hn hV he ho

theorem Pencil.odd_pfister {F : Type} [Field F] [CharZero F]
    {a : Fin 15 → F} {b : Fin 16 → F} (hp : Pencil a b)
    (ha : Aniso a) (hb : Aniso b) (hi : LargeIndex a) : OddPfister a :=
  (hp.has_two_plane ha hb hi).odd_pfister ha

theorem aniso_of_no_two_plane {F : Type} [Field F] [CharZero F]
    {a : Fin 15 → F} {b : Fin 16 → F} (ha : Aniso a) (hb : Aniso b) (hi : LargeIndex a)
    (hn : ¬HasTwoPlane a) : Aniso (fun i => algebraMap F (Quad b) (a i)) :=
  aniso_of_no_pencil ha hb (fun hp => hn (hp.has_two_plane ha hb hi))

theorem FirstLoss.two_plane (h : FirstLoss) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F) (b : Fin 16 → F),
      Reached F f ∧ LargeIndex (coeff f) ∧ Aniso (coeff f) ∧ Aniso b ∧
      MatrixCase (fun i => algebraMap F (Quad b) (coeff f i)) ∧ Pencil (coeff f) b ∧
      HasTwoPlane (coeff f) := by
  obtain ⟨F,iF,hz,f,b,r,hi,ha,hb,hm,hp⟩ := h
  exact ⟨F,iF,hz,f,b,r,hi,ha,hb,hm,hp,hp.has_two_plane ha hb hi⟩

#print axioms Pencil.has_two_plane
#print axioms Pencil.odd_pfister
#print axioms aniso_of_no_two_plane
#print axioms FirstLoss.two_plane
end Kap15
