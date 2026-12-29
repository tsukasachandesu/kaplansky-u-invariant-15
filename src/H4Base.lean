import H4D
import H4Cycles
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! ## ScalarChange -/
section
/-!
# §7.1 係数の変更

Λ は任意の可換環、O は任意の Λ 代数でよい。応用では Lazard 環と
代数的コボルディズム環を代入する。加法的形式群則に対する理論と
Chow 環との比較定理を、テンソル積の完全性から切り離す。
-/
noncomputable section
open TensorProduct

namespace H4

def R.aug : R →+* Z8 where
  toFun := R.a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem R.aug_surj : Function.Surjective R.aug := fun t => ⟨R.constants t, rfl⟩

theorem R.aug_exact (r : R) : R.aug r = 0 ↔ R.v ∣ r := by
  constructor
  · intro h
    refine ⟨R.mk r.b.val r.c.val 0, ?_⟩
    rw [R.v_mul]
    have e₁ : ∀ t : Z4, down (t.val : Z8) = t := by decide
    have e₂ : ∀ t : Z2, bit (t.val : Z4) = t := by decide
    exact R.ext h (e₁ _).symm (e₂ _).symm
  · rintro ⟨x,rfl⟩
    rw [map_mul, show R.aug R.v = 0 from rfl, zero_mul]

structure CoeffBase where
  Λ : Type
  [ring : CommRing Λ]
  [coeff : Algebra Λ R]

attribute [instance] CoeffBase.ring CoeffBase.coeff

namespace CoeffBase
variable (b : CoeffBase)

instance additive : Algebra b.Λ Z8 := (R.aug.comp (algebraMap b.Λ R)).toAlgebra

def α : R →ₐ[b.Λ] Z8 := { R.aug with commutes' := fun _ => rfl }

theorem ker : RingHom.ker b.α = Ideal.span {R.v} := by
  ext r
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact R.aug_exact r

variable (O : Type) [CommRing O] [Algebra b.Λ O]

def reduction : O ⊗[b.Λ] R →ₐ[b.Λ] O ⊗[b.Λ] Z8 :=
  Algebra.TensorProduct.map (AlgHom.id b.Λ O) b.α

theorem onto : Function.Surjective (b.reduction O) :=
  Algebra.TensorProduct.map_surjective _ _ (fun t => ⟨t,rfl⟩) R.aug_surj

theorem ker_tensor : RingHom.ker (b.reduction O) =
    Ideal.span { (1 : O) ⊗ₜ[b.Λ] R.v } := by
  unfold reduction
  rw [Algebra.TensorProduct.lTensor_ker _ (show Function.Surjective b.α from R.aug_surj),
    b.ker, Ideal.map_span, Set.image_singleton, Algebra.TensorProduct.includeRight_apply]

def quotient : ((O ⊗[b.Λ] R) ⧸ Ideal.span { (1 : O) ⊗ₜ[b.Λ] R.v }) ≃ₐ[b.Λ]
    O ⊗[b.Λ] Z8 := by
  rw [← b.ker_tensor O]
  exact Ideal.quotientKerAlgEquivOfSurjective (b.onto O)

theorem exact (x : O ⊗[b.Λ] R) :
    b.reduction O x = 0 ↔ ∃ y, x = ((1 : O) ⊗ₜ[b.Λ] R.v) * y := by
  rw [← RingHom.mem_ker, b.ker_tensor, Ideal.mem_span_singleton]
  rfl

variable {O} {P : Type} [CommRing P] [Algebra b.Λ P]

/-- Pullback and change of coefficients commute. -/
theorem natural (f : O →ₐ[b.Λ] P) (x : O ⊗[b.Λ] R) :
    b.reduction P (Algebra.TensorProduct.map f (AlgHom.id b.Λ R) x) =
      Algebra.TensorProduct.map f (AlgHom.id b.Λ Z8) (b.reduction O x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r => simp [reduction]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Projective pushforwards need only be linear, not multiplicative. -/
theorem projection (f : O →ₐ[b.Λ] P) (p : P →ₗ[b.Λ] O)
    (formula : ∀ x y, p (f x * y) = x * p y)
    (x : O ⊗[b.Λ] R) (y : P ⊗[b.Λ] R) :
    p.rTensor R (Algebra.TensorProduct.map f (AlgHom.id b.Λ R) x * y) =
      x * p.rTensor R y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => rw [map_add, add_mul, map_add, hx, hz, add_mul]
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | tmul c s => simp [Algebra.TensorProduct.tmul_mul_tmul, formula]

end CoeffBase
end H4
end
end

/-! ## Lazard -/
section
/-!
# Lazard 環の普遍性と原稿 §7 の係数準同型

可換一次元形式群則の係数に関する恒等式をすべてイデアルに入れる。
商環上の級数の結合律と可換律は、係数ごとに全ての評価で確認する。
環の多項式環としての構造定理も代数的コボルディズムとの同型も使わない。
-/
noncomputable section
namespace H4.Lazard
open MvPowerSeries Finsupp

abbrev Exp := Fin 2 →₀ ℕ
abbrev Poly := MvPolynomial Exp ℤ

structure Target where
  A : Type
  [ring : CommRing A]
  F : FormalGroup A
  [comm : F.IsComm]

attribute [instance] Target.ring Target.comm

def ev (t : Target) : Poly →+* t.A :=
  MvPolynomial.eval₂Hom (Int.castRingHom t.A) (fun n => coeff n t.F.toPowerSeries)

def relations : Ideal Poly where
  carrier := {p | ∀ t : Target, ev t p = 0}
  zero_mem' := fun t => map_zero _
  add_mem' := by
    intro p q hp hq t
    rw [map_add, hp t, hq t, zero_add]
  smul_mem' := by
    intro p q hq t
    rw [smul_eq_mul, map_mul, hq t, mul_zero]

abbrev L := Poly ⧸ relations

def classify (t : Target) : L →+* t.A :=
  Ideal.Quotient.lift relations (ev t) (fun _ h => h t)

theorem ext {a b : L} (h : ∀ t, classify t a = classify t b) : a = b := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.mpr
  intro t
  rw [map_sub, sub_eq_zero]
  exact h t

theorem series_ext {σ : Type} {a b : MvPowerSeries σ L}
    (h : ∀ t, a.map (classify t) = b.map (classify t)) : a = b := by
  apply MvPowerSeries.ext
  intro n
  apply ext
  intro t
  rw [← coeff_map, ← coeff_map, h t]

def U : MvPowerSeries (Fin 2) L := fun n => Ideal.Quotient.mk relations (MvPolynomial.X n)

theorem universal_eval (t : Target) : U.map (classify t) = t.F.toPowerSeries := by
  apply MvPowerSeries.ext
  intro n
  rw [coeff_map]
  change ev t (MvPolynomial.X n) = _
  simp [ev]

theorem const : U.constantCoeff = 0 := by
  apply ext
  intro t
  rw [← constantCoeff_map, universal_eval, t.F.zero_constantCoeff, map_zero]

theorem linear₀ : U.coeff (single 0 1) = 1 := by
  apply ext
  intro t
  rw [← coeff_map, universal_eval, t.F.lin_coeff_X, map_one]

theorem linear₁ : U.coeff (single 1 1) = 1 := by
  apply ext
  intro t
  rw [← coeff_map, universal_eval, t.F.lin_coeff_Y, map_one]

theorem map_two {A B σ : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (G : MvPowerSeries (Fin 2) A) {x y : MvPowerSeries σ A} (h : HasSubst ![x,y]) :
    (G.subst ![x,y]).map f = (G.map f).subst ![x.map f,y.map f] := by
  rw [map_subst h]
  have hh : (fun i => MvPowerSeries.map f (![x,y] i)) = ![x.map f,y.map f] := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rw [Fin.eq_zero j]
      rfl
  rw [hh]

name_power_vars Y₀, Y₁, Y₂ over L

def universal : FormalGroup L where
  toPowerSeries := U
  zero_constantCoeff := const
  lin_coeff_X := linear₀
  lin_coeff_Y := linear₁
  assoc := by
    apply series_ext
    intro t
    rw [map_two _ _ (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 const),
      map_two _ _ (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 const),
      map_two _ _ .X_X, map_two _ _ .X_X, map_X, map_X, map_X, universal_eval]
    exact t.F.assoc

instance : universal.IsComm where
  comm := by
    change U = U.subst ![X 1, X 0]
    apply series_ext
    intro t
    rw [map_two _ _ .X_X, map_X, map_X, universal_eval]
    exact FormalGroup.IsComm.comm

theorem unique (t : Target) (f : L →+* t.A) (hf : U.map f = t.F.toPowerSeries) :
    f = classify t := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [show MvPolynomial.C r = (r : Poly) from map_intCast _ _, map_intCast, map_intCast]
  · intro n
    have he := congrArg (coeff n) (hf.trans (universal_eval t).symm)
    rw [coeff_map, coeff_map] at he
    exact he

theorem represents (A : Type) [CommRing A] (F : FormalGroup A) [F.IsComm] :
    ∃! f : L →+* A, universal.toPowerSeries.map f = F.toPowerSeries := by
  let t : Target := ⟨A, F⟩
  exact ⟨classify t, universal_eval t, fun f h => unique t f h⟩

def toR : L →+* R := classify ⟨R,formalLaw⟩

theorem toR_spec : U.map toR = formalLaw.toPowerSeries :=
  universal_eval ⟨R,formalLaw⟩

def base : CoeffBase := { Λ := L, coeff := toR.toAlgebra }

theorem additive : U.map (R.aug.comp toR) = (FormalGroup.𝔾ₐ (R:=Z8)).toPowerSeries := by
  rw [← MvPowerSeries.map_map, toR_spec]
  change MvPowerSeries.map R.aug series = _
  rw [series, law, map_add, map_mul, map_C, show R.aug R.v = 0 from rfl,
    map_zero, zero_mul, add_zero, map_add, map_X, map_X]
  rfl

end H4.Lazard
end
end

/-! ## Reduction -/
section
/-!
# §§7.1, 8.2 係数の変更を次数 2 の分解と一般点への制限に適用
-/
noncomputable section
open TensorProduct
namespace H4.CoeffBase

/-- A presentation of a theory by extension of scalars. -/
structure Model (b : CoeffBase) (A : Theory) where
  O : Type
  [ring : CommRing O]
  [alg : Algebra b.Λ O]
  iso : A ≃+* O ⊗[b.Λ] R
  coeff : ∀ r, iso (A.coeff r) = (1 : O) ⊗ₜ[b.Λ] r

attribute [instance] Model.ring Model.alg

variable {b : CoeffBase} {A B : Theory}
namespace Model
variable (M : b.Model A) (N : b.Model B)

def additiveGroup : Chow.GroupData := ⟨M.O ⊗[b.Λ] Z8, inferInstance⟩
def red : A →+ M.additiveGroup :=
  (b.reduction M.O).toLinearMap.toAddMonoidHom.comp M.iso.toRingHom.toAddMonoidHom

theorem onto : Function.Surjective M.red := (b.onto M.O).comp M.iso.surjective

theorem exactV (x : A) : M.red x = 0 ↔ ∃ y, x = A.v * y := by
  change b.reduction M.O (M.iso x) = 0 ↔ _
  rw [b.exact]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨M.iso.symm y, M.iso.injective ?_⟩
    rw [hy, map_mul, RingEquiv.apply_symm_apply, Theory.v, M.coeff]
  · rintro ⟨y,rfl⟩
    exact ⟨M.iso y, by rw [map_mul, Theory.v, M.coeff]⟩

def res (f : M.O →ₐ[b.Λ] N.O) : M.additiveGroup →+ N.additiveGroup :=
  (Algebra.TensorProduct.map f (AlgHom.id b.Λ Z8)).toLinearMap.toAddMonoidHom

structure Pull (g : A →+ B) where
  f : M.O →ₐ[b.Λ] N.O
  scalarExtension : ∀ t, N.iso (g t) = Algebra.TensorProduct.map f (AlgHom.id b.Λ R) (M.iso t)

variable {M N} {g : A →+ B} (P : M.Pull N g)
include P

theorem Pull.commutes (x : A) : N.red (g x) = M.res N P.f (M.red x) := by
  change b.reduction N.O (N.iso (g x)) = _
  rw [P.scalarExtension]
  exact b.natural P.f (M.iso x)

theorem Pull.scalar (x : A) : g (A.v * x) = B.v * g x := by
  apply N.iso.injective
  rw [P.scalarExtension, map_mul, map_mul, map_mul, P.scalarExtension,
    Theory.v, Theory.v, N.coeff, M.coeff, Algebra.TensorProduct.map_tmul, map_one]
  rfl

/-- The specialization used for spreading. The remaining input about
    the additive theory is the lifting of cycles along the generic slice. -/
def Pull.specialization {ds : AddSubgroup A} {dt : AddSubgroup B}
    (lift : Function.Surjective (M.res N P.f))
    (compS : A →+ A) (compT : B →+ B)
    (hs : ∀ x, compS x ∈ ds) (ht : ∀ y ∈ dt, compT y = y)
    (grade : ∀ x, g (compS x) = compT (g x)) : Specialization A B g ds dt where
  C := M.additiveGroup
  D := N.additiveGroup
  reduceS := M.red
  reduceT := N.red
  restrict := M.res N P.f
  commute := P.commutes
  onto := M.onto
  closure := lift
  exactV y := (N.exactV y).mp
  scalar := P.scalar
  component := compS
  homogeneous := hs
  graded t h := (grade t).trans (ht _ h)

end Model

variable {s : Split} {L : Stage s}
/-- Two projections of the graded additive group and the shift of degree by v. -/
structure Graded (b : CoeffBase) (L : Stage s) extends Model b L.A where
  π : ℕ → L.A →+ L.A
  homogeneous : ∀ n x, π n x ∈ L.degree n
  fixed : ∀ n x, x ∈ L.degree n → π n x = x
  shift : ∀ x, π 2 (L.A.v * x) = L.A.v * π 5 x

namespace Graded
variable (D : b.Graded L)

def image2 := (L.degree 2).map D.red
def ch2 : Chow.GroupData := ⟨↥D.image2, inferInstance⟩

def red2 : L.A →+ D.ch2 :=
  (D.red.comp (D.π 2)).codRestrict D.image2 fun x =>
    AddSubgroup.mem_map.mpr ⟨_, D.homogeneous 2 x, rfl⟩

theorem kernel2 (x : L.A) (hx : x ∈ L.degree 2) :
    D.red2 x = 0 ↔ ∃ y ∈ L.degree 5, x = L.A.v * y := by
  have h : D.red2 x = 0 ↔ D.red x = 0 := by
    have he : D.red (D.π 2 x) = D.red x := by rw [D.fixed _ _ hx]
    constructor
    · intro hx0
      rw [← he]
      exact congrArg (fun t : ↥D.image2 => t.val) hx0
    · intro hx0
      exact Subtype.ext (he.trans hx0)
  rw [h, D.exactV]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨D.π 5 y, D.homogeneous _ _, by rw [← D.shift, ← hy, D.fixed _ _ hx]⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨_,hy⟩

def Lemma7 := 3 ≤ L.height → Chow.Data D.ch2 (D.red2 L.c₁sq) (D.red2 L.c₂)

def reduction (ch : D.Lemma7) : L.Reduction where
  ch := D.ch2
  red := D.red2
  kernel x hx := (D.kernel2 x hx).mp
  data := ch

theorem eq8 (ch : D.Lemma7) (hi : 3 ≤ L.height) (w : L.A) (hw : w ∈ L.degree 2) :
    ∃ m n : ℤ, ∃ γ ∈ L.degree 5, w = L.low m n + L.A.v * γ :=
  L.eq8 (D.reduction ch) hi w hw

end Graded
end H4.CoeffBase
end
end

/-! ## IntegralChange -/
section
/-!
# 整係数の比較から法8の比較へ

Levine–Morel の整係数での加法的特殊化を入力とする。法8への移行と
その自然性を、二つの全射の核の一致を使って示す。
-/
open TensorProduct AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Lazard
open Generic.Cycles

def toZ : L →+* ℤ := classify ⟨ℤ, FormalGroup.𝔾ₐ⟩

theorem toZ_spec : U.map toZ = (FormalGroup.𝔾ₐ (R:=ℤ)).toPowerSeries :=
  universal_eval ⟨ℤ, FormalGroup.𝔾ₐ⟩

theorem square : (Int.castRingHom Z8).comp toZ = R.aug.comp toR := by
  let t : Target := ⟨Z8, FormalGroup.𝔾ₐ⟩
  refine (unique t _ ?_).trans (unique t _ additive).symm
  rw [← MvPowerSeries.map_map, toZ_spec, FormalGroup.𝔾ₐ_toPowerSeries,
    map_add, MvPowerSeries.map_X, MvPowerSeries.map_X]
  rfl

instance intAlgebra : Algebra base.Λ ℤ := toZ.toAlgebra

def mod8 : ℤ →ₐ[base.Λ] Z8 :=
  { Int.castRingHom Z8 with commutes' := fun a => DFunLike.congr_fun square a }

theorem kernel8 : RingHom.ker mod8 = Ideal.span {(8:ℤ)} := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd z 8

variable (O : Type) [CommRing O] [Algebra base.Λ O]

def tensor8 : O ⊗[base.Λ] ℤ →ₐ[base.Λ] O ⊗[base.Λ] Z8 :=
  Algebra.TensorProduct.map (AlgHom.id base.Λ O) mod8

theorem onto8 : Function.Surjective (tensor8 O) :=
  Algebra.TensorProduct.map_surjective _ _ (fun t => ⟨t,rfl⟩) (ZMod.ringHom_surjective mod8.toRingHom)

theorem exact8 (x : O ⊗[base.Λ] ℤ) :
    tensor8 O x = 0 ↔ ∃ y, x = (8:ℤ) • y := by
  unfold tensor8
  rw [← RingHom.mem_ker, Algebra.TensorProduct.lTensor_ker _
    (show Function.Surjective mod8 from ZMod.ringHom_surjective mod8.toRingHom),
    kernel8, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_ofNat]
  simp only [Dvd.dvd, zsmul_eq_mul, Int.cast_ofNat]

variable {O} {T : Scheme.{0}}

def redCH (e : (O ⊗[base.Λ] ℤ) ≃+ CH T 0) : O ⊗[base.Λ] ℤ →+ CH T 8 :=
  (reduce 8).comp e.toAddMonoidHom

def redAdd (O : Type) [CommRing O] [Algebra base.Λ O] :=
  (tensor8 O).toLinearMap.toAddMonoidHom

theorem sameKer (e : (O ⊗[base.Λ] ℤ) ≃+ CH T 0) :
    (redAdd O).ker = (redCH e).ker := by
  ext x
  change tensor8 O x = 0 ↔ reduce 8 (e x) = 0
  rw [exact8, reduce_exact]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e y, map_zsmul _ _ _⟩
  · rintro ⟨z,hz⟩
    exact ⟨e.symm z, e.injective (by rw [map_zsmul, AddEquiv.apply_symm_apply, hz])⟩

def compare8 (e : (O ⊗[base.Λ] ℤ) ≃+ CH T 0) : (O ⊗[base.Λ] Z8) ≃+ CH T 8 :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (redAdd O) (onto8 O)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (sameKer e)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (redCH e)
        ((reduce_surjective 8).comp e.surjective)))

theorem compare8_apply (e : (O ⊗[base.Λ] ℤ) ≃+ CH T 0) (x : O ⊗[base.Λ] ℤ) :
    compare8 e (tensor8 O x) = reduce 8 (e x) := by
  let f := QuotientAddGroup.quotientKerEquivOfSurjective (redAdd O) (onto8 O)
  have ht : tensor8 O x = f (QuotientAddGroup.mk x) := rfl
  rw [ht]
  unfold compare8
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl


variable {P : Type} [CommRing P] [Algebra base.Λ P]
variable {S X V : Scheme.{0}} [IsIntegral X] (s : X ⟶ S) (v : V ⟶ S)

theorem reduce_natural (x : CH (total s v) 0) :
    reduce 8 (resCH s v 0 x) = resCH s v 8 (reduce 8 x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [resCH_mk, reduce_mk, reduce_mk, resCH_mk]

theorem tensor_natural (f : O →ₐ[base.Λ] P) (x : O ⊗[base.Λ] ℤ) :
    Algebra.TensorProduct.map f (AlgHom.id base.Λ Z8) (tensor8 O x) =
    tensor8 P (Algebra.TensorProduct.map f (AlgHom.id base.Λ ℤ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem compare8_natural (f : O →ₐ[base.Λ] P)
    (e : (O ⊗[base.Λ] ℤ) ≃+ CH (total s v) 0)
    (e' : (P ⊗[base.Λ] ℤ) ≃+ CH (fiber s v) 0)
    (h : ∀ x, e' (Algebra.TensorProduct.map f (AlgHom.id base.Λ ℤ) x) =
      resCH s v 0 (e x)) (x : O ⊗[base.Λ] Z8) :
    compare8 e' (Algebra.TensorProduct.map f (AlgHom.id base.Λ Z8) x) =
      resCH s v 8 (compare8 e x) := by
  obtain ⟨z,rfl⟩ := onto8 O x
  rw [tensor_natural, compare8_apply, compare8_apply, h, reduce_natural]

/-- The only comparison needed is the integral one. -/
def quotientCH (e : (O ⊗[base.Λ] ℤ) ≃+ CH T 0) :
    ((O ⊗[base.Λ] R) ⧸ Ideal.span {(1:O) ⊗ₜ[base.Λ] R.v}) ≃+ CH T 8 :=
  (base.quotient O).toRingEquiv.toAddEquiv.trans (compare8 e)

end H4.Lazard
end
end

/-! ## CodimensionTwo -/
section
/-! # §6、補題7の整係数部分と余次元2の特殊化 -/
noncomputable section
open AlgebraicGeometry TensorProduct
namespace H4
namespace Generic.Cycles
variable (T : Scheme.{0})

def reduceDegree (m : ℤ) (k : ℕ) : degree T 0 k →+ degree T m k :=
  ((reduce m).domRestrict (degree T 0 k)).codRestrict (degree T m k) (by
    rintro ⟨c,hc⟩
    obtain ⟨z,hz,rfl⟩ := hc
    exact ⟨z,hz,rfl⟩)

theorem reduceDegree_onto (m : ℤ) (k : ℕ) : Function.Surjective (reduceDegree T m k) := by
  rintro ⟨c,hc⟩
  obtain ⟨z,hz,rfl⟩ := hc
  exact ⟨⟨QuotientAddGroup.mk z,z,hz,rfl⟩,rfl⟩

def group (k : ℕ) : Chow.GroupData := ⟨↥(degree T 0 k),inferInstance⟩
end Generic.Cycles

namespace Geometry
open Generic.Cycles
variable {s : Split} {L : Stage s}

/-- The comparison with integral Chow groups and its compatibility with degrees. -/
structure CompareTwo (M : Lazard.base.Graded L) where
  V : Scheme.{0}
  integral : (M.O ⊗[Lazard.base.Λ] ℤ) ≃+ CH V 0
  graded : ∀ x : M.additiveGroup,
    x ∈ M.image2 ↔ Lazard.compare8 integral x ∈ degree V 8 2

namespace CompareTwo
variable {M : Lazard.base.Graded L} (a : CompareTwo M)

def toDegree : M.ch2 →+ degree a.V 8 2 where
  toFun x := ⟨Lazard.compare8 a.integral x.val, (a.graded x.val).mp x.property⟩
  map_zero' := Subtype.ext (map_zero (Lazard.compare8 a.integral))
  map_add' x y := Subtype.ext (map_add (Lazard.compare8 a.integral) x.val y.val)

def equiv : M.ch2 ≃+ degree a.V 8 2 := by
  refine AddEquiv.ofBijective a.toDegree ⟨?_,?_⟩
  · exact fun x y h => Subtype.ext ((Lazard.compare8 a.integral).injective
      (congrArg (fun z : ↥(degree a.V 8 2) => z.val) h))
  · intro y
    obtain ⟨x,hx⟩ := (Lazard.compare8 a.integral).surjective y.val
    exact ⟨⟨x,(a.graded x).mpr (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩

def specialize : group a.V 2 →+ M.ch2 :=
  a.equiv.symm.toAddMonoidHom.comp (reduceDegree a.V 8 2)

theorem onto : Function.Surjective a.specialize :=
  a.equiv.symm.surjective.comp (reduceDegree_onto _ _ _)

include a in
theorem kill (x : M.ch2) : (8 : ℤ) • x = 0 := by
  apply a.equiv.injective
  rw [map_zero, map_zsmul]
  exact Subtype.ext (multiple_zero 8 (a.equiv x).val)

end CompareTwo

/-- The transfer, restriction and pairing in Lemma 7 now act on fixed
    degree subgroups of integral cycle quotients. -/
structure IntegralData (M : Lazard.base.Graded L) where
  a : CompareTwo M
  flag : Chow.Flag
  height : flag.height 0 = L.height
  toFlag : group a.V 2 →+ flag.level 6
  toFlagInj : Function.Injective toFlag
  splitV : Scheme.{0}
  res : group a.V 2 →+ group splitV 2
  transfer : group splitV 2 →+ group a.V 2
  degree : ℤ
  degreePos : 0 < degree
  transfer_res : ∀ x, transfer (res x) = degree • x
  c₁sq : group a.V 2
  c₂ : group a.V 2
  e₂ : group splitV 2
  double : res c₂ = (2 : ℤ) • e₂
  spanOdd : ∀ x : group splitV 2, ∃ d m n : ℤ, Odd d ∧ d • x = m • res c₁sq + n • e₂
  pairing : Chow.DegreePairing (group a.V 2) (group splitV 2) res e₂ (flag.height 0)
  first : a.specialize c₁sq = M.red2 L.c₁sq
  second : a.specialize c₂ = M.red2 L.c₂

def IntegralData.lemma7 {M : Lazard.base.Graded L} (D : IntegralData M) : M.Lemma7 :=
  fun h => {
    flag := D.flag
    start := D.height.symm ▸ h
    integral := group D.a.V 2
    toFlag := D.toFlag
    toFlagInj := D.toFlagInj
    split := group D.splitV 2
    res := D.res
    transfer := D.transfer
    degree := D.degree
    degreePos := D.degreePos
    transfer_res := D.transfer_res
    c₁sq := D.c₁sq
    c₂ := D.c₂
    e₂ := D.e₂
    double := D.double
    spanOdd := D.spanOdd
    pairing := D.pairing
    reduce := D.a.specialize
    onto := D.a.onto
    kill8 := D.a.kill
    first := D.first
    second := D.second }

end Geometry
end H4
end
end
