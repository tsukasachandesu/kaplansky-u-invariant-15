import H4EulerPencil

/-! # 直線の微分と垂直接方向 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 体に値を取る接ベクトルと直線に沿う微分

既存の微分形式の制限と局所座標から得た線形形式を使う。
-/
section
open Hironaka Cotangent H4.LM.Bertini
variable {K k : Type} [Field K] [Field k] {Y Z : Scheme.{0}}
    {q : Y ⟶ Spec (.of k)} {a : S K ⟶ Y}

abbrev Tangent (q : Y ⟶ Spec (.of k)) (a : S K ⟶ Y) := vector q a (pt K)

def pointGerm (a : S K ⟶ Y) : LocalRing (a (pt K)) →+* K :=
  (fieldIso K).symm.toRingHom.comp (a.stalkMap (pt K)).hom

def deriv (d : Tangent q a) (v : LocalRing (a (pt K))) : K :=
  let _ := stalkAlgebra k q (a (pt K))
  let _ := (a.stalkMap (pt K)).hom.toAlgebra
  (fieldIso K).symm (d (df k (LocalRing (pt K)) v))

def slope (d : Tangent q a) (v : Values Y) : K := deriv d (v (a (pt K)))

theorem deriv_add (d : Tangent q a) (v w : LocalRing (a (pt K))) :
    deriv d (v+w) = deriv d v + deriv d w := by
  simp only [deriv,df,map_add,TensorProduct.tmul_add]

theorem deriv_zero (d : Tangent q a) : deriv d 0 = 0 := by
  simp only [deriv,df,map_zero,TensorProduct.tmul_zero]

private theorem df_product (k : Type) [Field k] {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra A B] (v w : A) :
    df k B (v*w) = algebraMap A B v • df k B w + algebraMap A B w • df k B v := by
  unfold df
  rw [Derivation.leibniz,TensorProduct.tmul_add]
  congr 1 <;> rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem deriv_mul (d : Tangent q a) (v w : LocalRing (a (pt K))) :
    deriv d (v*w) = pointGerm a v * deriv d w + pointGerm a w * deriv d v := by
  unfold deriv
  dsimp only
  rw [df_product,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  rfl

theorem deriv_const (d : Tangent q a) (x : k) : deriv d (constAt q (a (pt K)) x) = 0 := by
  let _ := stalkAlgebra k q (a (pt K))
  let _ := (a.stalkMap (pt K)).hom.toAlgebra
  have e : constAt q (a (pt K)) x = algebraMap k (LocalRing (a (pt K))) x := by
    change _ = stalkAlgebraMap k q (a (pt K)) x
    unfold constAt stalkAlgebraMap sectionsAlgebraMap Segre.read
    rw [show q.appTop = q.appLE ⊤ ⊤ (fun _ _ => trivial) from q.app_eq_appLE]
  rw [e]
  simp only [deriv,df,Derivation.map_algebraMap,TensorProduct.tmul_zero,map_zero]

theorem deriv_restrict {L : Type} [Field L] {p : Z ⟶ Spec (.of L)}
    (f : Y ⟶ Z) {φ : L →+* k} (e : (f ≫ₘ p) = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    {b : S K ⟶ Z} (w : (a ≫ₘ f) = b) (d : Tangent q a) :
    ∃ t : Tangent p b, ∀ v : Values Z, slope t v = slope d (read f v) := by
  subst b
  obtain ⟨t,h⟩ := restrict_vector e a (pt K) d
  refine ⟨t,fun v => ?_⟩
  unfold slope read
  change deriv t (v (f (a (pt K)))) = deriv d ((f.stalkMap _).hom (v (f (a (pt K)))))
  obtain ⟨U,hu,b,hb⟩ := Z.presheaf.exists_germ_eq (v (f (a (pt K))))
  rw [← hb]
  have t' := f.germ_stalkMap_apply U (a (pt K)) hu b
  rw [show (f.stalkMap (a (pt K))).hom _ = _ from t']
  exact congrArg (fieldIso K).symm (h U b hu)

theorem slope_base (d : Tangent q a) (v : Values (Spec (.of k))) :
    slope d (read q v) = 0 := by
  have e : v = constant (𝟙 (S k)) ((fieldIso k).symm (v (pt k))) := by
    funext t
    rw [Subsingleton.elim t (pt k)]
    exact ((fieldIso k).apply_symm_apply _).symm
  rw [e,constant_pull,Category.comp_id]
  exact deriv_const d _

end

/- ## 二点を結ぶ直線の始点における接方向
-/
section
open H4.LM.Bertini Homogeneous
namespace LineTest
variable {K : Type} [Field K]

open Cotangent
variable {k : Type} [Field k] {Y Z : Scheme.{0}} {q : Z ⟶ Spec (.of k)}
    {f : Y ⟶ Z} {l : Line Y} {a b : S K ⟶ Y} {r : ℕ}

open Pencil
theorem unit_velocity (K : Type) [Field K] :
    ∃ d : Tangent (p K) (origin K), slope d (globalValue (X K)) = 1 := by
  let O : (A K).Opens := ⊤
  let C : Hironaka.EtaleChart (p K) O 1 := ⟨O.ι,rfl,inferInstance⟩
  let F := Cotangent.of_etale (isAffineOpen_top (A K)) C
  have e : F.a 0 = X K := by
    change O.topIso.hom (O.ι.appTop (X K)) = _
    rw [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_hom,← CommRingCat.comp_apply,
      ← Functor.map_comp]
    exact congrArg (fun u : ⊤ ⟶ (⊤ : (A K).Opens) => (A K).presheaf.map u.op (X K))
      (Subsingleton.elim _ (𝟙 _)) |>.trans (by simp)
  obtain ⟨d,hd⟩ := F.choose_vector (g:=origin K) (pt K) trivial (fun _ => 1)
  refine ⟨d,?_⟩
  unfold slope deriv
  dsimp only
  have eq := hd 0
  rw [e] at eq
  exact (congrArg (fieldIso K).symm eq).trans (map_one _)

theorem origin_value : pointGerm (origin K) (globalValue (X K) (zero K)) = 0 := by
  change atPoint (origin K) (globalValue (X K)) = 0
  apply (fieldIso K).injective
  rw [point_value,read_global,origin_zero,globalValue,map_zero,map_zero]

theorem origin_const (x : K) : pointGerm (origin K) (constAt (p K) (zero K) x) = x :=
  point_constant origin_base x

namespace Pencil
variable (L : Pencil f l a b)

theorem along_value (v : Values Y) :
    pointGerm (origin K) (L.along v) = L.left * atPoint a v := by
  rw [along,map_add,map_mul (pointGerm (origin K)),origin_value,zero_mul,add_zero,origin_const]

theorem along_deriv (d : Tangent (p K) (origin K)) (unit : slope d (globalValue (X K)) = 1)
    (v : Values Y) : deriv d (L.along v) = L.right * atPoint b v := by
  rw [along,deriv_add,deriv_mul,deriv_const,origin_value,zero_mul,zero_add,zero_add,
    origin_const,show deriv d (globalValue (X K) (zero K)) = 1 from unit,mul_one]

theorem coordinate_deriv [Infinite K] (d : Tangent (p K) (origin K))
    (unit : slope d (globalValue (X K)) = 1)
    (C : Trivialization q f l r) (i : Fin (r+1)) (h : a (pt K) ∈ C.W i) (j : Fin r) :
    L.right * (atPoint b (C.row (i.succAbove j)) - atPoint a (C.relative i j) * atPoint b (C.row i)) =
      L.left * atPoint a (C.row i) * slope d (read L.path (C.relative i j)) := by
  have e := congrArg (deriv d) (L.along_relative C i h j)
  rw [deriv_mul,L.along_deriv d unit,L.along_deriv d unit,L.along_value] at e
  have r : pointGerm (origin K) (read L.path (C.relative i j) (zero K)) =
      atPoint a (C.relative i j) := by
    change atPoint (origin K) (read L.path _) = _
    rw [point_comp,L.origin_path]
  rw [r] at e
  unfold slope
  linear_combination e

theorem vertical_deriv (d : Tangent (p K) (origin K)) (v : Values Z) :
    slope d (read L.path (read f v)) = 0 := by
  have h : read L.path (read f v) = read (p K) (read (a ≫ₘ f) v) := by
    funext t
    exact (read_comp L.path f v t).symm.trans ((congrArg (fun g => read g v t) L.over_base).trans
      (read_comp _ _ _ _))
  rw [h]
  exact slope_base d _

end Pencil
end LineTest

end

/- ## 射影束の二点が定める垂直接方向

異なる二点なら微分が零でない。普遍商に移したあとの倍率を
すべての自明化について同時に記録する。
-/
section
open Hironaka Cotangent H4.LM.Bertini
variable {K k : Type} [Field K] [Field k] {Y Z : Scheme.{0}}
    {q : Y ⟶ Spec (.of k)} {a : S K ⟶ Y}

variable {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y} {a₀ : S K ⟶ T₀}

/-- 体上の接ベクトルを、任意の底に引き戻した接束の射影化の点で表す。 -/
theorem represent (D : Projectivization q q₀ ι) (base : (a₀ ≫ₘ ι) = a)
    (d : Tangent q a) (ne : ∃ t, deriv d t ≠ 0) :
    ∃ v : S K ⟶ D.space.Y, (v ≫ₘ D.space.f) = a₀ ∧ atPoint v D.quotient.scalar = 0 ∧
      ∃ c : K, c ≠ 0 ∧ ∀ (U : Y.Opens) (b : Γ(Y,U)), a (pt K) ∈ U →
        slope d (onOpen U b) =
          c * atPoint v ((Raw.ofDirection D.quotient).value (some ⟨U,b⟩)) := by
  subst a
  let a := a₀ ≫ₘ ι
  let L := A5.Conormal.trivial (S K)
  let v₀ (t : S K) : vector q a t := (Subsingleton.elim (pt K) t) ▸ d
  have hd : v₀ (pt K) = d := rfl
  have loc (U : Y.Opens) (b : Γ(Y,U)) (t : S K) (ht : a t ∈ U) :
      ∃ (V : (S K).Opens) (_ : t ∈ V) (e : V ≤ a ⁻¹ᵁ U) (r : Γ(S K,V)),
        ∀ z (hz : z ∈ V), (S K).presheaf.germ V z hz r =
          evaluate q a v₀ U b z (e hz) * ((L.frame t z)⁻¹).val := by
    obtain ⟨V,hv,r,hr⟩ := (S K).presheaf.exists_germ_eq (evaluate q a v₀ U b t ht)
    have sub : V ≤ a ⁻¹ᵁ U := fun z _ => by rw [Subsingleton.elim z t]; exact ht
    refine ⟨V,hv,sub,r,fun z hz => ?_⟩
    obtain rfl := Subsingleton.elim z t
    simpa only [L,A5.Conormal.trivial,inv_one,Units.val_one,mul_one] using hr
  have onto (z : S K) :
      ∃ (U : Y.Opens) (b : Γ(Y,U)) (h : a z ∈ U), IsUnit (evaluate q a v₀ U b z h) := by
    rw [Subsingleton.elim z (pt K)]
    obtain ⟨t,nt⟩ := ne
    obtain ⟨U,h,b,e⟩ := Y.presheaf.exists_germ_eq t
    refine ⟨U,b,h,(spec_field_unit _ _).2 fun zero => nt ?_⟩
    unfold evaluate at zero
    rw [hd,e] at zero
    exact (congrArg (fieldIso K).symm zero).trans (map_zero _)
  let dir : Direction q a L :=
    ⟨fun _ => 0,fun _ => ⟨⊤,True.intro,0,fun _ _ => by simp⟩,v₀,loc,fun z => .inr (onto z)⟩
  obtain ⟨v,⟨e,hv⟩,_⟩ := D.universal _ a₀ _ dir
  obtain ⟨c,sc,hc⟩ := hv (pt K)
  refine ⟨v,e,?_,(fieldIso K).symm c.val,(c.isUnit.map _).ne_zero,fun U b hu => ?_⟩
  · apply (fieldIso K).injective
    rw [point_value,map_zero]
    exact (mul_eq_zero.mp sc.symm).resolve_left c.isUnit.ne_zero
  · have hy : (D.space.f ≫ₘ ι) (v (pt K)) ∈ U := by
      rw [← Scheme.Hom.comp_apply,← Category.assoc,e]; exact hu
    rw [slope,onOpen_eq b hu]
    apply (fieldIso K).injective
    rw [map_mul,RingEquiv.apply_symm_apply,point_value,read,Raw.eval _ b _ hy]
    have H := hc U b hu hy
    change evaluate q a v₀ U b (pt K) hu = _ at H
    unfold evaluate at H
    rw [hd] at H
    exact ((fieldIso K).apply_symm_apply _).trans H

section
variable {p : Z ⟶ Spec (.of k)} {f : Y ⟶ Z}
    {l : Line Y} {r : ℕ} {b : S K ⟶ Y}

def Trivialization.delta (C : Trivialization p f l r) (i : Fin (r+1)) (a b : S K ⟶ Y)
    (j : Fin r) : K :=
  atPoint b (C.row (i.succAbove j)) - atPoint a (C.relative i j) * atPoint b (C.row i)

theorem Trivialization.delta_ne (C : Trivialization p f l r) (i : Fin (r+1))
    (e : (a ≫ₘ f) = b ≫ₘ f) (h : a (pt K) ∈ C.W i) (ne : a ≠ b) :
    ∃ j, C.delta i a b j ≠ 0 := by
  by_contra! no
  have u := (point_unit _ _).2 (C.row_pivot i h).1
  have eq (t) : atPoint b (C.row t) = (atPoint b (C.row i) / atPoint a (C.row i)) *
      atPoint a (C.row t) := by
    cases t using Fin.succAboveCases i with
    | x => rw [div_mul_cancel₀ _ u]
    | p j =>
      rw [C.point_relative a h j,← mul_assoc,div_mul_cancel₀ _ u,mul_comm]
      exact sub_eq_zero.mp (no j)
  have hb : f (b (pt K)) ∈ C.U := by
    rw [← Scheme.Hom.comp_apply,← e]
    exact C.inside i h
  obtain ⟨j,hj⟩ := C.point_spans b hb
  rw [eq] at hj
  exact ne (C.same_point e.symm hb _ (left_ne_zero_of_mul hj) eq).symm

end

open LineTest
variable {p : Z ⟶ Spec (.of k)} {f : Y ⟶ Z}
    {l : Line Y} {r : ℕ} {b : S K ⟶ Y}

theorem onOpen_pull (f : Y ⟶ Z) (U : Z.Opens) (b : Γ(Z,U)) :
    onOpen (f ⁻¹ᵁ U) (f.app U b) = read f (onOpen U b) := by
  funext z
  by_cases h : f z ∈ U
  · rw [onOpen_eq _ (show z ∈ f ⁻¹ᵁ U from h),read,onOpen_eq _ h]
    exact (f.germ_stalkMap_apply _ _ h _).symm
  · have h' : z ∉ f ⁻¹ᵁ U := h
    simp only [onOpen,read,dif_neg h,dif_neg h',map_zero]

theorem tangent_point [Smooth p] [Infinite K]
    (chart : Fiber.Charts p f (frames l) r)
    (D : Projectivization (f ≫ₘ p) q₀ ι) (base : (a₀ ≫ₘ ι) = a)
    (e : (a ≫ₘ f) = b ≫ₘ f) (ne : a ≠ b) :
    ∃ v : S K ⟶ D.space.Y, (v ≫ₘ D.space.f) = a₀ ∧ Vertical f D (v (pt K)) ∧
      ∃ t : K, t ≠ 0 ∧ ∀ (C : Trivialization p f l r) (i : Fin (r+1)), a (pt K) ∈ C.W i →
        ∀ j : Fin r, C.delta i a b j = t * atPoint a (C.row i) *
          atPoint v ((C.frame i).entries D.quotient (Fin.natAdd C.dim j).succ) := by
  obtain ⟨C,hC⟩ := Trivialization.exists_at chart (f (a (pt K)))
  obtain ⟨L⟩ := pencil C e ne hC
  obtain ⟨d,hd⟩ := unit_velocity K
  let φ := (Spec.preimage (a ≫ₘ f ≫ₘ p)).hom
  have ep : (L.path ≫ₘ f ≫ₘ p) = LineTest.p K ≫ₘ Spec.map (CommRingCat.ofHom φ) := by
    change _ = LineTest.p K ≫ₘ Spec.map (Spec.preimage _)
    rw [Spec.map_preimage,← Category.assoc,L.over_base,Category.assoc,Category.assoc]
  obtain ⟨w,hw⟩ := deriv_restrict L.path ep L.origin_path d
  have slope_eq (B : Trivialization p f l r) (i : Fin (r+1)) (h : a (pt K) ∈ B.W i)
      (j : Fin r) :
      L.right * B.delta i a b j =
        L.left * atPoint a (B.row i) * slope w (B.relative i j) := by
    rw [hw]
    exact L.coordinate_deriv d hd B i h j
  have nz : ∃ t, deriv w t ≠ 0 := by
    obtain ⟨i,hi⟩ := C.point_in_chart (a (pt K)) hC
    obtain ⟨j,hj⟩ := C.delta_ne i e hi ne
    refine ⟨C.relative i j (a (pt K)),fun hz => ?_⟩
    exact (mul_ne_zero L.right_ne hj) (by
      rw [slope_eq C i hi,slope,hz,mul_zero])
  obtain ⟨v,ev,sc,c,hc,hv⟩ := represent D base w nz
  refine ⟨v,ev,?_,L.left*c / L.right,div_ne_zero (mul_ne_zero L.left_ne hc) L.right_ne,?_⟩
  · intro i hi
    have h := (point_unit v (horizontal f D i)).2 hi
    apply h
    rcases i with _|⟨U,z⟩
    · exact sc
    by_cases hy : f (a (pt K)) ∈ U
    · have t := hv (f ⁻¹ᵁ U) (f.app U z) hy
      rw [onOpen_pull,hw,L.vertical_deriv] at t
      exact (mul_eq_zero.mp t.symm).resolve_left hc
    · have hy' : (D.space.f ≫ₘ ι) (v (pt K)) ∉ f ⁻¹ᵁ U := by
        change f (ι (D.space.f (v (pt K)))) ∉ U
        rw [← Scheme.Hom.comp_apply v D.space.f,ev,← Scheme.Hom.comp_apply a₀ ι,base]
        exact hy
      apply (fieldIso K).injective
      rw [point_value,map_zero]
      simp only [read,horizontal,ClosedLift.liftTest,Raw.value,dif_neg hy',map_zero]
  · intro B i h j
    have t := hv (B.W i) ((B.frame i).a (Fin.natAdd B.dim j)) h
    change slope w (B.relative i j) =
      c * atPoint v ((B.frame i).entries D.quotient (Fin.natAdd B.dim j).succ) at t
    apply mul_left_cancel₀ L.right_ne
    rw [slope_eq B i h,t,← mul_assoc,← mul_assoc,← mul_assoc L.right,L.right_ne.isUnit.mul_div_cancel]
    ring

end

end H4.Stacks433.EulerGeometry
