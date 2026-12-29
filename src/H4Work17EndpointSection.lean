import H4Work17EndpointDouble
import Mathlib.RingTheory.Grassmannian

/-! # 実際の射影商をもつ Grassmannian での二重構造

商 M/P の中で w をさらに除いて得られる商で z が消えることを判定する。
係数 t の一意性には M/P の射影性を使う。
-/
noncomputable section
open Module QuadraticMap
namespace H4.Work.T17.Double
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {q : QuadraticForm R M} {z w u : M}

def transport (e : M ≃ₗ[R] M) (P : Grassmannian R M n) : Grassmannian R M n :=
  let N := P.toSubmodule.map e.toLinearMap
  let a := Submodule.Quotient.equiv P.toSubmodule N e rfl
  { toSubmodule := N
    finite_quotient := Module.Finite.equiv a
    projective_quotient := Module.Projective.of_equiv a
    rankAtStalk_eq p := by
      rw [← Module.rankAtStalk_eq_of_equiv a]
      exact P.rankAtStalk_eq p }

def grassAction (e : M ≃ₗ[R] M) : Grassmannian R M n ≃ Grassmannian R M n where
  toFun := transport e
  invFun := transport e.symm
  left_inv P := by
    apply Grassmannian.ext
    ext x
    change x ∈ (P.toSubmodule.map e.toLinearMap).map e.symm.toLinearMap ↔ _
    rw [Submodule.mem_map_equiv,Submodule.mem_map_equiv,LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply]
  right_inv P := by
    apply Grassmannian.ext
    ext x
    change x ∈ (P.toSubmodule.map e.symm.toLinearMap).map e.toLinearMap ↔ _
    rw [Submodule.mem_map_equiv,Submodule.mem_map_equiv,LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply]

def vanishes (z w : M) (P : Grassmannian R M n) : Prop :=
  (P.toSubmodule ⊔ Submodule.span R {w}).mkQ z = 0

theorem vanishes_iff (P : Grassmannian R M n) :
    vanishes z w P ↔ ∃ t : R, z + t • w ∈ P.toSubmodule := by
  rw [vanishes,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_sup]
  constructor
  · rintro ⟨v,hv,a,ha,rfl⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨-r,by rw [neg_smul,add_neg_cancel_right]; exact hv⟩
  · rintro ⟨r,h⟩
    exact ⟨_,h,(-r) • w,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      by rw [neg_smul,add_neg_cancel_right]⟩

theorem unique_coeff [Invertible (2 : R)] (P : Grassmannian R M n)
    (hP : onPlane q P.toSubmodule) (hw : q w = 1)
    {s t : R} (hs : z + s • w ∈ P.toSubmodule) (ht : z + t • w ∈ P.toSubmodule) : s = t := by
  let N := P.toSubmodule
  obtain ⟨g,hg⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  apply unique hP hw (LinearMap.id - g.comp N.mkQ) _ _ hs ht
  · intro v
    change v - g (N.mkQ v) ∈ N
    rw [← Submodule.Quotient.mk_eq_zero]
    change N.mkQ (v - g (N.mkQ v)) = 0
    rw [map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
  · intro v hv
    have h : N.mkQ v = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hv
    change v - g (N.mkQ v) = v
    rw [h,map_zero,sub_zero]

/-- 商 M/P で定ベクトル w が自明な直線を定めることを、左逆で示す。 -/
theorem split_line [Invertible (2 : R)] (P : Grassmannian R M n)
    (hP : onPlane q P.toSubmodule) (hw : q w = 1) :
    ∃ a : (M ⧸ P.toSubmodule) →ₗ[R] R, a (P.toSubmodule.mkQ w) = 1 := by
  let N := P.toSubmodule
  obtain ⟨g,hg⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  let y := g (N.mkQ w)
  have hy : w - y ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change N.mkQ (w - g (N.mkQ w)) = 0
    rw [map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
  have e : polar q (w + (w-y)) y = 2 := by
    have h : y = w - (w-y) := (sub_sub_cancel w y).symm
    generalize hv : w-y = v at *
    rw [h,polar_add_left,polar_sub_right,polar_sub_right,polar_self,polar_self,
      polar_comm q v w,hw,hP v hy,smul_zero,two_smul,one_add_one_eq_two]
    abel
  refine ⟨⅟(2:R) • ((q.polarBilin (w + (w-y))).comp g),?_⟩
  change ⅟(2:R) * polar q (w + (w-y)) y = 1
  rw [e,invOf_mul_self]

def atCoeff (n : ℕ) (hu : polar q u z = 1) (hwz : polar q w z = 0)
    (t : {r : R // r ^ 2 = 0}) :
    {P : Grassmannian R M n // onPlane q P.toSubmodule ∧ z ∈ P.toSubmodule} ≃
    {P : Grassmannian R M n // onPlane q P.toSubmodule ∧ z + t.val • w ∈ P.toSubmodule} :=
  Equiv.subtypeEquiv (grassAction (motion q w u t.property))
    (fun P => (incidence_iff (P:=P.toSubmodule) hu hwz t.property).symm)

/-- 切断の零点と入射平面に二重のパラメータを付けたものの対応。
n=9、M=R¹⁵ の場合が終端の階数 8 の切断。 -/
def sectionEquiv [Invertible (2 : R)] (n : ℕ) (hz : q z = 0) (hw : q w = 1)
    (hu : polar q u z = 1) (hwz : polar q w z = 0) :
    ({r : R // r ^ 2 = 0} ×
      {P : Grassmannian R M n // onPlane q P.toSubmodule ∧ z ∈ P.toSubmodule}) ≃
    {P : Grassmannian R M n // onPlane q P.toSubmodule ∧ vanishes z w P} := by
  let f (a : {r : R // r ^ 2 = 0} ×
      {P : Grassmannian R M n // onPlane q P.toSubmodule ∧ z ∈ P.toSubmodule}) :
      {P : Grassmannian R M n // onPlane q P.toSubmodule ∧ vanishes z w P} :=
    let y := atCoeff n hu hwz a.1 a.2
    ⟨y.val,y.property.1,(vanishes_iff _).mpr ⟨_,y.property.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨s,x⟩ ⟨t,y⟩ h
    have e : (atCoeff n hu hwz s x).val = (atCoeff n hu hwz t y).val :=
      congrArg Subtype.val h
    have a : s = t := by
      apply Subtype.ext
      exact unique_coeff _ (atCoeff n hu hwz t y).property.1 hw
        (z:=z) (by rw [← e]; exact (atCoeff n hu hwz s x).property.2)
        (atCoeff n hu hwz t y).property.2
    subst t
    exact Prod.ext rfl ((atCoeff n hu hwz s).injective (Subtype.ext e))
  · rintro ⟨P,hP,h⟩
    obtain ⟨t,ht⟩ := (vanishes_iff _).mp h
    let r : {a : R // a ^ 2 = 0} := ⟨t,square hP hz hw hwz ht⟩
    obtain ⟨x,hx⟩ := (atCoeff n hu hwz r).surjective ⟨P,hP,ht⟩
    refine ⟨(r,x),Subtype.ext ?_⟩
    change (atCoeff n hu hwz r x).val = P
    rw [hx]

#print axioms split_line
#print axioms sectionEquiv
end H4.Work.T17.Double
end
