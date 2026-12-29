import SplitAxis

/-! Inverting one coordinate of the hyperbolic plane solves for the other. -/
noncomputable section
namespace Kap15.Moving.Cone.Axis
open MvPolynomial QuadraticMap
variable {F A σ : Type} [Field F] [CommRing A] [Algebra F A]
    [Fintype σ] [DecidableEq σ] {a : σ → F}
    {l r : A} {z : σ → A}

theorem loc_ext {B T : Type} [CommRing B] [CommRing T] [Algebra A B] [Algebra F B]
    [Algebra F T] [IsScalarTower F A B] [IsLocalization.Away l B]
    {f g : B →ₐ[F] T} (h : ∀ x, f (algebraMap A B x) = g (algebraMap A B x)) :
    f = g := by
  have he : f.toRingHom = g.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers l) (RingHom.ext h)
  exact AlgHom.ext fun x => RingHom.congr_fun he x

theorem loc_lift {B T : Type} [CommRing B] [CommRing T] [Algebra A B] [Algebra F B]
    [Algebra F T] [IsScalarTower F A B] [IsLocalization.Away l B]
    (f : A →ₐ[F] T) (h : IsUnit (f l)) :
    ∃ g : B →ₐ[F] T, ∀ x, g (algebraMap A B x) = f x :=
  ⟨IsLocalization.Away.liftAlgHom l h,fun x => IsLocalization.Away.lift_eq (g:=f.toRingHom) l h x⟩

abbrev Poly (F σ : Type) [Field F] := MvPolynomial (Option σ) F
abbrev var (F σ : Type) [Field F] : Poly F σ := X none

set_option maxHeartbeats 900000 in
theorem chart_equiv (H : Axis a l r z) (B T : Type)
    [CommRing B] [CommRing T] [Algebra A B] [Algebra F B] [IsScalarTower F A B]
    [Algebra (Poly F σ) T] [Algebra F T] [IsScalarTower F (Poly F σ) T]
    [IsLocalization.Away l B] [IsLocalization.Away (var F σ) T] :
    Nonempty (T ≃ₐ[F] B) := by
  let j := IsScalarTower.toAlgHom F A B
  let i := IsScalarTower.toAlgHom F (Poly F σ) T
  let w : σ → T := fun k => i (X (some k))
  let v := var F σ
  let m := i v
  have hm : IsUnit m := IsLocalization.Away.algebraMap_isUnit v
  have hl : IsUnit (j l) := IsLocalization.Away.algebraMap_isUnit l
  obtain ⟨y,hy⟩ := (show m ∣ -diagonal a T w from hm.dvd)
  obtain ⟨f,hfl,_,hfz⟩ := H.lift m y w (by rw [←hy,neg_add_cancel])
  let p : Poly F σ →ₐ[F] B := aeval (fun o => o.elim (j l) (j ∘ z))
  have hp : p v = j l := aeval_X _ _
  have hp' (k) : p (X (some k)) = j (z k) := aeval_X _ _
  obtain ⟨g,hg⟩ := loc_lift (B:=B) (l:=l) f (hfl.symm ▸ hm)
  obtain ⟨k,hk⟩ := loc_lift (B:=T) (l:=v) p (hp.symm ▸ hl)
  change ∀ t, g (j t) = f t at hg
  change ∀ t, k (i t) = p t at hk
  have h₁ : k.comp g = AlgHom.id F B := by
    apply loc_ext (l:=l)
    have h₁l : (k.comp f) l = j l := by
      rw [AlgHom.comp_apply,hfl]
      exact (hk v).trans hp
    have h₁z : k.comp f ∘ z = j ∘ z := by
      funext t
      change k ((f ∘ z) t) = _
      rw [hfz]
      exact (hk _).trans (hp' t)
    have h₁r : (k.comp f) r = j r := by
      apply hl.mul_right_inj.mp
      have h := congrArg (k.comp f) H.equation
      have h' := congrArg j H.equation
      rw [map_add,map_mul,h₁l,diagonal_map,h₁z,map_zero] at h
      rw [map_add,map_mul,diagonal_map,map_zero] at h'
      exact add_right_cancel (h.trans h'.symm)
    have hh := H.unique _ _ h₁l h₁r h₁z
    intro x
    change k (g (j x)) = j x
    rw [hg]
    exact DFunLike.congr_fun hh x
  have h₂ : g.comp k = AlgHom.id F T := by
    apply loc_ext (l:=v)
    have hh : g.comp p = i := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o with
      | none =>
        change g (p v) = i v
        rw [hp,hg,hfl]
      | some t =>
        rw [AlgHom.comp_apply,hp',hg]
        exact congrFun hfz t
    intro x
    change g (k (i x)) = i x
    rw [hk]
    exact DFunLike.congr_fun hh x
  exact ⟨AlgEquiv.ofAlgHom k g h₁ h₂⟩

theorem factorial [CharZero F] [IsDomain A] [IsNoetherianRing A]
    (H : Axis a l r z) (hn : 3 ≤ Fintype.card σ) (ha : ∀ i, a i ≠ 0) :
    UniqueFactorizationMonoid A := by
  let v := var F σ
  let B := Localization.Away l
  let T := Localization.Away v
  have hprime := H.prime hn ha
  haveI : IsDomain B := IsLocalization.Away.isDomain B hprime.ne_zero
  haveI : IsDomain T := IsLocalization.Away.isDomain T (show v ≠ 0 from X_ne_zero none)
  obtain ⟨e⟩ := H.chart_equiv B T
  apply (UniqueFactorizationMonoid.iff_localizationAway_of_prime hprime).mpr
  exact e.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    (UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers v) T)

#print axioms factorial
end Kap15.Moving.Cone.Axis
end
