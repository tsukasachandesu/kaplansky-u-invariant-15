import H4Eq8Value
import H4Eq8Height
import H4Eq8Window
import H4Eq8Stalk
import H4EulerPolarSpace

/-! # Adjoining a field element to a prescribed generic point

The transcendental step uses the trivial projective line bundle. For an
integral element first extend the whole coefficient row by principalizing
its base ideal, before cutting a divisor in the projective line bundle.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.Stacks433
open H4.Generic.Cycles H4.Work.T03 IntermediateField
namespace H4.LM.Corrected.Pencil.Deformation
open ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k K L : Type} [Field k] [Field K] [Field L] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) (x : Spec (.of K) ⟶ V.Y) [SurjectiveOnStalks x]

variable [Algebra K L]

theorem added_point (a : L) :
    ∃ y : Spec (.of K⟮a⟯) ⟶ total V, SurjectiveOnStalks y ∧ SurjectiveOnStalks y.toImage ∧
      y ≫ₘ down V = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ₘ x ∧
      ∃ h : ⊤ ≤ (y ≫ₘ param V) ⁻¹ᵁ window k (0 : Fin 2),
        atPoint (y ≫ₘ param V) _ h (ImageChart.ratio k (0 : Fin 2) 1) = AdjoinSimple.gen K a := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ₘ x
  let v : Fin 2 → K⟮a⟯ := ![1,AdjoinSimple.gen K a]
  obtain ⟨z,hz,h,ev⟩ := row_point (i := (0 : Fin 2)) (b ≫ₘ V.f ≫ₘ p) v rfl
  let y : Spec (.of K⟮a⟯) ⟶ total V := pullback.lift b z hz.symm
  have hy : y ≫ₘ down V = b := pullback.lift_fst _ _ _
  have eq : y ≫ₘ param V = z := pullback.lift_snd _ _ _
  have hy' : ∃ h : ⊤ ≤ (y ≫ₘ param V) ⁻¹ᵁ window k (0 : Fin 2),
      atPoint (y ≫ₘ param V) _ h (ImageChart.ratio k (0 : Fin 2) 1) = AdjoinSimple.gen K a := by
    rw [eq]; exact ⟨h,ev 1⟩
  obtain ⟨hm,he⟩ := hy'
  obtain ⟨sy,si⟩ := ratio_stalks a x y _ hy (param V) _ hm _ he
  exact ⟨y,sy,si,hy,hm,he⟩

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] (d : ℤ)

theorem ambient_value : bareValue d (ambient V) = 0 := by
  have c := EulerGeometry.Polar.ambient_charts
    (IsPullback.of_hasPullback (V.f ≫ₘ p) (projectiveMap k 1)).flip
  exact projective_pull d (ambient V) (Z := V) (down V) rfl _ c (by decide) []

theorem transcendental_model (hx : x (IsLocalRing.closedPoint K) = genericPoint V.Y)
    {a : L} (ha : Transcendental K a) :
    ∃ y : Spec (.of K⟮a⟯) ⟶ (ambient V).Y, SurjectiveOnStalks y ∧
      (∀ t, y t = genericPoint (ambient V).Y) ∧
      y ≫ₘ (ambient V).f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ₘ x ≫ₘ V.f ∧
      bareValue d (ambient V) = (minpoly K a).natDegree • bareValue d V := by
  obtain ⟨y,sy,_,hy,_⟩ := added_point V x a
  have eq : y ≫ₘ (ambient V).f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ₘ x ≫ₘ V.f := by
    change y ≫ₘ down V ≫ₘ V.f = _
    rw [← Category.assoc,hy,Category.assoc]
  have nt : ¬ Algebra.IsAlgebraic K K⟮a⟯ := by
    intro h
    exact ha ((Algebra.IsAlgebraic.isAlgebraic (R := K) (AdjoinSimple.gen K a)).algHom K⟮a⟯.val)
  refine ⟨y,sy,generic_of_increase V nt x hx (ambient V) (ambient_dim V).le y eq,eq,?_⟩
  rw [ambient_value,minpoly.eq_zero (fun h => ha h.isAlgebraic),Polynomial.natDegree_zero,zero_smul]

theorem extend_row (hx : x (IsLocalRing.closedPoint K) = genericPoint V.Y)
    {n : ℕ} (v : Fin (n+1) → K) (i : Fin (n+1)) (hi : v i = 1) :
    ∃ (A : Source p) (u : Spec (.of K) ⟶ A.Y) (b : A.Y ⟶ projectiveSpace k n),
      SurjectiveOnStalks u ∧ (∀ t, u t = genericPoint A.Y) ∧ u ≫ₘ A.f = x ≫ₘ V.f ∧
      bareValue d A = bareValue d V ∧ b ≫ₘ projectiveMap k n = A.f ≫ₘ p ∧
      ∃ h : ⊤ ≤ (u ≫ₘ b) ⁻¹ᵁ window k i, ∀ l, atPoint (u ≫ₘ b) _ h (ImageChart.ratio k i l) = v l := by
  obtain ⟨z,hz,hw,ev⟩ := row_point (x ≫ₘ V.f ≫ₘ p) v hi
  obtain ⟨I,off,fac⟩ := projective_center _ V.qp x z hz
  obtain ⟨A,g,eg,_,_,hc,_,ch⟩ := principal_chain V I (hx ▸ off _)
  obtain ⟨u,eu,hu⟩ := lift_generic g I.support.compl x off _ hx
  obtain ⟨b,eb,eq,_⟩ := fac g hc
  have : SurjectiveOnStalks (u ≫ₘ g) := by rw [eu]; infer_instance
  refine ⟨A,u,b,SurjectiveOnStalks.of_comp _ g,fun t => ?_,?_,value_chain d (ch []),?_,?_⟩
  · rw [Subsingleton.elim t (IsLocalRing.closedPoint K),hu]
  · rw [← eg,← Category.assoc,eu]
  · rw [eb,← Category.assoc,eg]
  · rw [eq u eu]; exact ⟨hw,ev⟩

theorem coefficient_model (hx : x (IsLocalRing.closedPoint K) = genericPoint V.Y)
    {a : L} (ha : _root_.IsIntegral K a) :
    let m := minpoly K a
    ∃ (A : Source p) (u : Spec (.of K) ⟶ A.Y) (b : A.Y ⟶ projectiveSpace k m.natDegree),
      SurjectiveOnStalks u ∧ (∀ t, u t = genericPoint A.Y) ∧ u ≫ₘ A.f = x ≫ₘ V.f ∧
      bareValue d A = bareValue d V ∧ b ≫ₘ projectiveMap k m.natDegree = A.f ≫ₘ p ∧
      ∀ (j : Fin (m.natDegree+1)) (w : A.Y), b w ∈ window k j → m.coeff j ≠ 0 ∧
        ∃ h : ⊤ ≤ (u ≫ₘ b) ⁻¹ᵁ window k j, ∀ l, atPoint (u ≫ₘ b) _ h (ImageChart.ratio k j l) =
          m.coeff l / m.coeff j := by
  intro m
  let i := Fin.last m.natDegree
  let v : Fin (m.natDegree+1) → K := fun l => m.coeff l
  have hi : v i = 1 := (minpoly.monic ha).coeff_natDegree
  obtain ⟨A,u,b,su,hu,eu,eq,eb,h,ev⟩ := extend_row V x d hx v i hi
  refine ⟨A,u,b,su,hu,eu,eq,eb,fun j w hw => ?_⟩
  have hj : ⊤ ≤ (u ≫ₘ b) ⁻¹ᵁ window k j := by
    intro t _
    change u t ∈ b ⁻¹ᵁ window k j
    rw [hu]
    exact ((genericPoint_spec A.Y).specializes (Set.mem_univ w)).mem_open (b ⁻¹ᵁ window k j).isOpen hw
  obtain ⟨ne,e⟩ := ratio_change _ i j h hj
  simp only [ev] at ne e
  exact ⟨ne,hj,e⟩

#print axioms added_point
#print axioms ambient_value
#print axioms transcendental_model
#print axioms extend_row
#print axioms coefficient_model
end H4.LM.Corrected.Pencil.Deformation
end
