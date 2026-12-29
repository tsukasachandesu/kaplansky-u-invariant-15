import H4SpreadSource

/-!
# 射影空間の標準開と座標

一般のスキームからの射を標準開ごとに正規化する。
重なりでの座標の変換則は二つの斉次局所化の積から求める。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM.Segre
open ProjectiveBaseChange HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {m : ℕ} {S T : Scheme.{0}}
variable {R A : Type} [CommRing R] [CommRing A]

def read (f : T ⟶ Spec (.of R)) : R →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

def write (φ : R →+* Γ(T, ⊤)) : T ⟶ Spec (.of R) :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

@[simp] theorem write_read (f : T ⟶ Spec (.of R)) : write (read f) = f := by
  change T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp

@[simp] theorem read_write (φ : R →+* Γ(T, ⊤)) : read (write φ) = φ := by
  unfold read write
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem read_mono {f g : T ⟶ Spec (.of R)} (h : read f = read g) : f = g := by
  rw [← write_read f, ← write_read g, h]

theorem read_comp (f : S ⟶ T) (g : T ⟶ Spec (.of R)) (x : R) :
    read (f ≫ g) x = f.appTop (read g x) := by
  unfold read
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  rfl

theorem read_spec (f : T ⟶ Spec (.of A)) (φ : R →+* A) (x : R) :
    read (f ≫ Spec.map (CommRingCat.ofHom φ)) x = read f (φ x) := by
  unfold read
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

abbrev RingAt (k : Type) [Field k] (i : Fin (m+1)) :=
  awayChartRing k m (MvPolynomial.X i)

abbrev chart (k : Type) [Field k] (i : Fin (m+1)) :
    Spec (.of (RingAt k i)) ⟶ projectiveSpaceOfDim k m :=
  Proj.awayι (totalDegreeGrading k m) (MvPolynomial.X i) (X_mem_totalDegreeGrading_one k m i) one_pos

abbrev variableAt (k : Type) [Field k] (i j : Fin (m+1)) : RingAt k i :=
  varDivAway k m (X_mem_totalDegreeGrading_one k m i) j

variable {i j : Fin (m+1)}

def coord (f : T ⟶ Spec (.of (RingAt k i))) (l : Fin (m+1)) : Γ(T, ⊤) :=
  read f (variableAt k i l)

@[simp] theorem coord_self (f : T ⟶ Spec (.of (RingAt k i))) : coord f i = 1 := by
  have h : variableAt k i i = 1 := by
    simpa [dehomogenize, variableAt] using
      dehomogenize_self k m (X_mem_totalDegreeGrading_one k m i)
  rw [coord, h, map_one]

theorem coord_comp (a : S ⟶ T) (f : T ⟶ Spec (.of (RingAt k i))) (l : Fin (m+1)) :
    coord (a ≫ f) l = a.appTop (coord f l) := read_comp _ _ _

theorem chart_base (k : Type) [Field k] (i : Fin (m+1)) :
    chart k i ≫ projectiveMap k m =
      Spec.map (CommRingCat.ofHom (algebraMapAway k m (MvPolynomial.X i))) :=
  awayι_comp_toSpec k m (X_mem_totalDegreeGrading_one k m i)

theorem chart_ext {f g : T ⟶ Spec (.of (RingAt k i))}
    (hb : f ≫ chart k i ≫ projectiveMap k m = g ≫ chart k i ≫ projectiveMap k m)
    (h : ∀ l, coord f l = coord g l) : f = g := by
  rw [chart_base] at hb
  let d := dehomogenize k m (X_mem_totalDegreeGrading_one k m i)
  have he : (read f).comp d = (read g).comp d := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hh := congrArg (fun e => read e c) hb
      simpa only [d, dehomogenize, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, read_spec] using hh
    · intro l
      simpa [d, dehomogenize, coord, variableAt] using h l
  apply read_mono
  ext x
  obtain ⟨p, rfl⟩ := dehomogenize_surjective k m (X_mem_totalDegreeGrading_one k m i) x
  exact DFunLike.congr_fun he p

private def evaluate (s : T ⟶ Spec (.of k)) (u : Fin (m+1) → Γ(T, ⊤)) (h : u i = 1) :
    Localization (Submonoid.powers (MvPolynomial.X (R := k) i)) →+* Γ(T, ⊤) :=
  IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X i))
    (g := MvPolynomial.eval₂Hom (read s) u)
    (fun a => by obtain ⟨n, hn⟩ := a.2; rw [← hn, map_pow, MvPolynomial.eval₂Hom_X', h]; simp)

def make (s : T ⟶ Spec (.of k)) (u : Fin (m+1) → Γ(T, ⊤)) (h : u i = 1) :
    T ⟶ Spec (.of (RingAt k i)) :=
  write ((evaluate s u h).comp (algebraMap _ _))

theorem make_base (s : T ⟶ Spec (.of k)) (u : Fin (m+1) → Γ(T, ⊤)) (h : u i = 1) :
    make s u h ≫ chart k i ≫ projectiveMap k m = s := by
  rw [chart_base]
  apply read_mono
  ext c
  rw [read_spec, make, read_write, RingHom.comp_apply]
  change evaluate s u h (algebraMapAway k m (MvPolynomial.X i) c).val = _
  rw [val_algebraMapAway, evaluate, IsLocalization.lift_eq, MvPolynomial.eval₂Hom_C]

@[simp] theorem coord_make (s : T ⟶ Spec (.of k)) (u : Fin (m+1) → Γ(T, ⊤)) (h : u i = 1)
    (l : Fin (m+1)) : coord (make s u h) l = u l := by
  rw [coord, make, read_write, RingHom.comp_apply]
  let f := algebraMap (MvPolynomial (Fin (m+1)) k)
    (Localization (Submonoid.powers (MvPolynomial.X (R := k) i)))
  have e : (variableAt k i l).val * f (MvPolynomial.X i) = f (MvPolynomial.X l) := by
    rw [variableAt, varDivAway, Away.val_mk, Localization.mk_eq_mk']
    simp [f]
  have he := congrArg (evaluate s u h) e
  rw [map_mul, evaluate, IsLocalization.lift_eq, IsLocalization.lift_eq,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', h, mul_one] at he
  exact he

theorem chart_preimage (f : T ⟶ Spec (.of (RingAt k i))) (j : Fin (m+1)) :
    (f ≫ chart k i) ⁻¹ᵁ (chart k j).opensRange = T.basicOpen (coord f j) := by
  have e : Away.isLocalizationElem (X_mem_totalDegreeGrading_one k m i)
      (X_mem_totalDegreeGrading_one k m j) = variableAt k i j := by
    unfold Away.isLocalizationElem variableAt varDivAway
    simp
  rw [Scheme.Hom.comp_preimage, Proj.opensRange_awayι,
    Proj.awayι_preimage_basicOpen _ _ _ (X_mem_totalDegreeGrading_one k m j) one_pos, e]
  conv_lhs => rw [← write_read f, write, Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen,
    Scheme.toSpecΓ_preimage_basicOpen]
  rfl

/-- Dᵢ ∩ Dⱼ における恒等式 (Xₗ / Xᵢ) = (Xⱼ / Xᵢ) (Xₗ / Xⱼ)。 -/
theorem transition (f : T ⟶ Spec (.of (RingAt k i))) (g : T ⟶ Spec (.of (RingAt k j)))
    (w : f ≫ chart k i = g ≫ chart k j) (l : Fin (m+1)) :
    coord f l = coord f j * coord g l := by
  let G := totalDegreeGrading k m
  let hi := X_mem_totalDegreeGrading_one k m i
  let hj := X_mem_totalDegreeGrading_one k m j
  let a := awayMap G hj (f := MvPolynomial.X i) rfl
  let b := awayMap G hi (mul_comm (MvPolynomial.X i) (MvPolynomial.X j))
  let p := pullback.lift f g w ≫ (Proj.pullbackAwayιIso G hi one_pos hj one_pos rfl).hom
  have ea : p ≫ Spec.map (CommRingCat.ofHom a) = f := by
    unfold p a
    rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]
  have eb : p ≫ Spec.map (CommRingCat.ofHom b) = g := by
    unfold p b
    rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]
  have eq : a (variableAt k i l) = a (variableAt k i j) * b (variableAt k j l) := by
    apply HomogeneousLocalization.val_injective
    simp only [variableAt, varDivAway, a, b, G, awayMap_mk, val_mul, Away.val_mk]
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    use 1
    simp
    ring
  unfold coord
  rw [← ea, ← eb, read_spec, read_spec, read_spec, ← map_mul, eq]

theorem chart_eq (f : T ⟶ Spec (.of (RingAt k i))) (g : T ⟶ Spec (.of (RingAt k j)))
    (hb : f ≫ chart k i ≫ projectiveMap k m = g ≫ chart k j ≫ projectiveMap k m)
    (h : ∀ l, coord f l = coord f j * coord g l) :
    f ≫ chart k i = g ≫ chart k j := by
  have hu := IsUnit.of_mul_eq_one _ ((h i).symm.trans (coord_self f))
  have hr : Set.range (f ≫ chart k i) ⊆ Set.range (chart k j) := by
    rintro _ ⟨x, rfl⟩
    change x ∈ (f ≫ chart k i) ⁻¹ᵁ (chart k j).opensRange
    rw [chart_preimage, Scheme.basicOpen_of_isUnit _ hu]
    trivial
  let g' := IsOpenImmersion.lift (chart k j) (f ≫ chart k i) hr
  have e : g' ≫ chart k j = f ≫ chart k i := IsOpenImmersion.lift_fac ..
  rw [← e]
  congr 1
  apply chart_ext
  · rw [← Category.assoc, e, Category.assoc, hb]
  · intro l
    exact hu.mul_left_cancel ((transition f g' e.symm l).symm.trans (h l))

end H4.LM.Segre
end
