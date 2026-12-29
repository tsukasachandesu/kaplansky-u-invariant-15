import H4Eq8Binary

/-! # Two-section comparison in a common extension of the function field

Use one ratio for every window. The point need only be generic; the ratio
need not be regular at any particular closed point.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open H4.Generic.Cycles H4.LM.LogModel H4.LM.Bertini H4.Work.T06
variable [IsIntegral X]

theorem generic_eval (x : Spec (.of L) ⟶ X) (hx : ∀ t, x t = genericPoint X) :
    ∃ φ : LocalRing (genericPoint X) →+* L, ∀ (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U)
      (z : X) (hz : z ∈ U) (s : Γ(X,U)),
      φ (atGeneric z (X.presheaf.germ U z hz s)) = atPoint x U h s := by
  let t := IsLocalRing.closedPoint L
  have sp : x t ⤳ genericPoint X := by rw [hx]
  refine ⟨(Scheme.stalkClosedPointTo x).hom.comp (germ sp),?_⟩
  intro U h z hz s
  have e : X.presheaf.germ U (x t) (h (show t ∈ (⊤ : (Spec (.of L)).Opens) from trivial)) ≫ₘ
      Scheme.stalkClosedPointTo x = x.appLE U ⊤ h ≫ₘ (Scheme.ΓSpecIso (.of L)).hom := by
    rw [Scheme.germ_stalkClosedPointTo,Scheme.Hom.appLE,Category.assoc]
    rfl
  rw [RingHom.comp_apply,atGeneric,germ_of_section,germ_of_section]
  exact congr($(e).hom s)

/-- Compare the frames by a constant ratio after removing the local units. -/
theorem equiv_scaled {a b : Line X} {s t : Values X} (ha : a.IsSection s) (hb : b.IsSection t)
    (hs : IsUnit (s (genericPoint X))) (φ : LocalRing (genericPoint X) →+* L) (r : L)
    (he : ∀ z : X, ∃ u : (LocalRing z)ˣ, φ (atGeneric z (s z * u.val)) = r * φ (atGeneric z (t z))) :
    a.Equiv b := by
  choose u hu using he
  refine ⟨u,fun x => ?_⟩
  obtain ⟨U,hU,f,hf⟩ := ha x
  obtain ⟨V,hV,g,hg⟩ := hb x
  dsimp only at hf hg
  let η := genericPoint X
  have hη := genericPoint_specializes x
  let F := X.presheaf.germ U η (hη.mem_open U.isOpen hU) f
  let G := X.presheaf.germ V η (hη.mem_open V.isOpen hV) g
  have hF : IsUnit F := by unfold F; rw [hf]; exact hs.mul (Units.isUnit _)
  let v := u * (a.frame x / b.frame x)
  have eq (z : X) (hz : z ∈ U ⊓ V) : φ (F * atGeneric z (v z).val) = r * φ G := by
    have e : F = atGeneric z (s z * ((a.frame x z)⁻¹).val) := by
      rw [← hf z hz.1]; exact (germ_of_section (genericPoint_specializes z) hz.1 f).symm
    have e' : G = atGeneric z (t z * ((b.frame x z)⁻¹).val) := by
      rw [← hg z hz.2]; exact (germ_of_section (genericPoint_specializes z) hz.2 g).symm
    have m : F * atGeneric z (v z).val = atGeneric z (s z * (u z).val * ((b.frame x z)⁻¹).val) := by
      rw [e,← map_mul]
      congr 1
      change _ * ((u z).val * ((a.frame x z).val * ((b.frame x z)⁻¹).val)) = _
      rw [mul_mul_mul_comm,mul_assoc,← mul_assoc ((a.frame x z)⁻¹).val,Units.inv_mul,one_mul,mul_assoc]
    rw [m,e',map_mul,map_mul,hu,map_mul (atGeneric z) (t z),map_mul φ (atGeneric z (t z)),mul_assoc]
  refine regular_of_constant v x (U ⊓ V) ⟨hU,hV⟩ (atGenericUnit x (v x)) ?_
  intro z hz
  exact Units.ext (hF.mul_right_inj.mp (φ.injective ((eq z hz).trans (eq x ⟨hU,hV⟩).symm)))

theorem equiv_window {a b : Line X} {s t : Values X} (ha : a.IsSection s) (hb : b.IsSection t)
    (hs : IsUnit (s (genericPoint X))) (x : Spec (.of L) ⟶ X) (hx : ∀ u, x u = genericPoint X)
    (r : L) (h : ∀ z : X, ∃ (U : X.Opens) (hz : z ∈ U) (p : ⊤ ≤ x ⁻¹ᵁ U) (f g : Γ(X,U)),
      Ideal.span {s z} = Ideal.span {X.presheaf.germ U z hz f} ∧
      Ideal.span {t z} = Ideal.span {X.presheaf.germ U z hz g} ∧
      atPoint x U p f = r * atPoint x U p g) : a.Equiv b := by
  obtain ⟨φ,ev⟩ := generic_eval x hx
  refine equiv_scaled ha hb hs φ r ?_
  intro z
  obtain ⟨U,hz,p,f,g,hf,hg,e⟩ := h z
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hf
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hg.symm
  refine ⟨u*v,?_⟩
  rw [Units.val_mul,← mul_assoc,hu,← hv,map_mul,map_mul,ev U p z hz f,e,
    map_mul (atGeneric z) _ v.val,map_mul φ _ (atGeneric z v.val),ev U p z hz g,mul_assoc]

variable {p : P ⟶ Spec (.of k)} {V B : Source p}

theorem two_sections (π : V.Y ⟶ B.Y) (σ : B.Y ⟶ V.Y) (a b : LogModel.Prime V) (n : ℕ)
    (x : Spec (.of L) ⟶ V.Y) (hx : ∀ u, x u = genericPoint V.Y) (r : L)
    (h : ∀ z : V.Y, ∃ (U : V.Y.Opens) (hz : z ∈ U) (p : ⊤ ≤ x ⁻¹ᵁ U) (f g : Γ(V.Y,U)),
      stalkIdeal a.c.i.ker z = Ideal.span {V.Y.presheaf.germ U z hz f} ∧
      stalkIdeal ((a.c.i.ker.comap σ).comap π) z * stalkIdeal b.c.i.ker z ^ n =
        Ideal.span {V.Y.presheaf.germ U z hz g} ∧
      atPoint x U p f = r * atPoint x U p g) :
    a.line.Equiv (twist (Line.pull π (Line.pull σ a.line)) b.line n) := by
  refine equiv_window a.isSection (twist_sections (section_pull π (section_pull σ a.isSection))
    b.isSection n) a.nonzero x hx r ?_
  intro z
  obtain ⟨U,hz,hp,f,g,hf,hg,e⟩ := h z
  refine ⟨U,hz,hp,f,g,(prime_stalk a z).symm.trans hf,?_,e⟩
  rw [stalkIdeal_comap,← pull_stalk σ a,prime_stalk b,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton] at hg
  exact hg

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

theorem two_sections_value (d : ℤ) (π : V.Y ⟶ B.Y) (e : π ≫ₘ B.f = V.f) (H : Line V.Y)
    (charts : Fiber.Charts (B.f ≫ₘ p) π (frames H) 1) (σ : B.Y ⟶ V.Y)
    (a b : LogModel.Prime V) (n : ℕ) (x : Spec (.of L) ⟶ V.Y) (hx : ∀ u, x u = genericPoint V.Y)
    (r : L) (h : ∀ z : V.Y, ∃ (U : V.Y.Opens) (hz : z ∈ U) (p : ⊤ ≤ x ⁻¹ᵁ U) (f g : Γ(V.Y,U)),
      stalkIdeal a.c.i.ker z = Ideal.span {V.Y.presheaf.germ U z hz f} ∧
      stalkIdeal ((a.c.i.ker.comap σ).comap π) z * stalkIdeal b.c.i.ker z ^ n =
        Ideal.span {V.Y.presheaf.germ U z hz g} ∧
      atPoint x U p f = r * atPoint x U p g) :
    bareValue d a.c.D = n • bareValue d b.c.D := by
  rw [← line_prime d V a]
  exact bundle_cut d V (Z := B) π e H charts Nat.one_pos _ b n
    (two_sections π σ a b n x hx r h)

#print axioms generic_eval
#print axioms equiv_scaled
#print axioms equiv_window
#print axioms two_sections
#print axioms two_sections_value
end H4.LM.Corrected.Pencil.Diagonal
end
