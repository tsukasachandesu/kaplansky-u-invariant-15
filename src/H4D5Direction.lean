import H4A4Smooth
import ResolutionCharZero.Coordinates.FieldBaseChange
import ResolutionCharZero.Coordinates.SNCChartNormalize

/-! # 体拡大の下での余接束の商直線
微分に対する線形形式を茎で制限し、エタール座標により全射性を保つ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Hironaka
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {K L : Type} [Field K] [Field L] {X W Y Z : Scheme.{0}} {n : ℕ}

private theorem restrict_dual {R S C : Type} [CommRing R] [CommRing S] [CommRing C]
    [Algebra K L] [Algebra K R] [Algebra L S] [Algebra K S] [Algebra R S]
    [IsScalarTower K L S] [IsScalarTower K R S] [Algebra S C] [Algebra R C] [IsScalarTower R S C]
    (d : Module.Dual C (Forms L S C)) :
    ∃ e : Module.Dual C (Forms K R C),
      ∀ a : R, e (df K C a) = d (df L C (algebraMap R S a)) := by
  let t := (TensorProduct.mk S C (KaehlerDifferential L S) 1)
  let m := ((d.restrictScalars S).comp t).restrictScalars R
  let u := m.comp (KaehlerDifferential.map K L R S)
  have h := TensorProduct.isBaseChange R (KaehlerDifferential K R) C
  refine ⟨h.lift u,fun a => ?_⟩
  refine (h.lift_eq u (KaehlerDifferential.D K R a)).trans ?_
  change m (KaehlerDifferential.map K L R S (KaehlerDifferential.D K R a)) = _
  rw [KaehlerDifferential.map_D]
  rfl

variable {p : X ⟶ Spec (.of K)} {q : Y ⟶ Spec (.of L)} {d : Y ⟶ X}
    {φ : K →+* L} (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))

include base in
theorem stalk_square (y : Y) :
    (d.stalkMap y).hom.comp (stalkAlgebraMap K p (d y)) = (stalkAlgebraMap L q y).comp φ := by
  rw [stalk_comp,base]
  have key : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ₘ
      (q ≫ₘ Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ (le_preimage_top K _ ⊤) =
      CommRingCat.ofHom φ ≫ₘ (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ₘ q.appLE ⊤ ⊤ (le_preimage_top L _ ⊤) := by
    rw [Scheme.Hom.comp_appLE,← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]
    rfl
  ext a
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a
  exact congrArg (Y.presheaf.germ ⊤ y trivial).hom e

include base in
theorem restrict_vector (g : Z ⟶ Y) (z : Z) (a : vector q g z) :
    ∃ b : vector p (g ≫ₘ d) z, ∀ (U : X.Opens) (f : Γ(X,U)) (h : d (g z) ∈ U),
      letI := stalkAlgebra K p ((g ≫ₘ d) z)
      letI := stalkAlgebra L q (g z)
      letI := ((g ≫ₘ d).stalkMap z).hom.toAlgebra
      letI := (g.stalkMap z).hom.toAlgebra
      b (df K (LocalRing z) (X.presheaf.germ U ((g ≫ₘ d) z) h f)) =
        a (df L (LocalRing z) (Y.presheaf.germ (d ⁻¹ᵁ U) (g z) h (d.app U f))) := by
  let _ := φ.toAlgebra
  let _ := stalkAlgebra K p (d (g z))
  let _ := stalkAlgebra L q (g z)
  let _ := ((stalkAlgebraMap L q (g z)).comp φ).toAlgebra
  let _ := (d.stalkMap (g z)).hom.toAlgebra
  let _ : Algebra (LocalRing (d (g z))) (LocalRing z) := ((g ≫ₘ d).stalkMap z).hom.toAlgebra
  let _ := (g.stalkMap z).hom.toAlgebra
  have : IsScalarTower K L (LocalRing (g z)) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K (LocalRing (d (g z))) (LocalRing (g z)) :=
    .of_algebraMap_eq' (stalk_square base (g z)).symm
  have : IsScalarTower (LocalRing (d (g z))) (LocalRing (g z)) (LocalRing z) := by
    apply IsScalarTower.of_algebraMap_eq
    intro v
    change (g ≫ₘ d).stalkMap z v = g.stalkMap z (d.stalkMap (g z) v)
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  obtain ⟨b,hb⟩ := restrict_dual (K:=K) (L:=L) (R:=LocalRing (d (g z)))
    (S:=LocalRing (g z)) (C:=LocalRing z) a
  refine ⟨b,fun U f h => ?_⟩
  rw [← d.germ_stalkMap_apply U (g z) h]
  exact hb (X.presheaf.germ U (d (g z)) h f)

/-- 引き戻しの前後で同じ座標を使う二つの微分基底。 -/
structure Matched (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of L)) (d : Y ⟶ X) (n : ℕ) where
  F : Frame p n
  G : Frame q n
  sub : G.V ≤ d ⁻¹ᵁ F.V
  eq : ∀ j, G.a j = d.appLE F.V G.V sub (F.a j)

def MatchedCover (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of L)) (d : Y ⟶ X) : Prop :=
  ∀ y : Y, ∃ n, ∃ m : Matched p q d n, y ∈ m.G.V

private theorem open_coord {U : W.Opens} {π : W ⟶ Spec (.of L)}
    (c : EtaleChart π U n) (l : Y ⟶ W) [IsOpenImmersion l] (j : Fin n) :
    (c.pullbackOpenImmersion l).coord j = l.app U (c.coord j) := by
  have top : U.topIso.hom ≫ₘ l.app U = (l ∣_ U).appTop ≫ₘ (l ⁻¹ᵁ U).topIso.hom := by
    rw [Scheme.Opens.topIso_hom,Scheme.Opens.topIso_hom,morphismRestrict_appTop,
      Category.assoc, ← Functor.map_comp]
    rw [l.naturality]
    congr 2
  rw [EtaleChart.coord_def,EtaleChart.coord_def,EtaleChart.pullbackOpenImmersion_map,
    Scheme.Hom.comp_appTop,CommRingCat.comp_apply,← CommRingCat.comp_apply,← top]
  rfl

/-- 体拡大の後で任意の開部分に移っても、同じ座標から微分基底を取れる。 -/
theorem matched_open [Smooth p] {v : W ⟶ X} {π : W ⟶ Spec (.of L)}
    (pb : IsPullback v π p (Spec.map (CommRingCat.ofHom φ)))
    (l : Y ⟶ W) [IsOpenImmersion l] (h : l ≫ₘ π = q) : MatchedCover p q (l ≫ₘ v) := by
  subst q
  intro y
  obtain ⟨U,m,hx,hu,⟨c⟩⟩ := exists_etaleChart p (v (l y))
  let b := c.fieldBaseChange pb.flip
  have hy : y ∈ l ⁻¹ᵁ (v ⁻¹ᵁ U) := hx
  obtain ⟨V,hv,hy',e⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hy
  refine ⟨m,⟨of_etale hu c,of_etale hv ((b.pullbackOpenImmersion l).restrict e),e,?_⟩,hy'⟩
  intro j
  change ((b.pullbackOpenImmersion l).restrict e).coord j = (l ≫ₘ v).appLE U V e (c.coord j)
  rw [EtaleChart.coord_restrict,open_coord,show b.coord j = _ from EtaleChart.fieldBaseChange_coord c pb.flip j,
    Scheme.Hom.appLE_eq_app,Scheme.Hom.comp_appLE]
  rfl

theorem matched [Smooth p] (pb : IsPullback d q p (Spec.map (CommRingCat.ofHom φ))) :
    MatchedCover p q d := by
  intro y
  obtain ⟨U,m,hx,hu,⟨c⟩⟩ := exists_etaleChart p (d y)
  obtain ⟨V,e,b,hv,hy,hb⟩ := exists_etaleChart_of_isPullback_field pb.flip c y hx
  exact ⟨m,⟨of_etale hu c,of_etale hv b,e,hb⟩,hy⟩


variable {g : Z ⟶ Y} {H : Line Z} (b : Direction q g H)

theorem Matched.eval (m : Matched p q d n) (z : Z) (h : g z ∈ m.G.V) (j : Fin n) :
    evaluate q g b.d m.G.V (m.G.a j) z h =
      evaluate q g b.d (d ⁻¹ᵁ m.F.V) (d.app m.F.V (m.F.a j)) z (m.sub h) := by
  have e : Y.presheaf.germ m.G.V (g z) h (m.G.a j) =
      Y.presheaf.germ (d ⁻¹ᵁ m.F.V) (g z) (m.sub h) (d.app m.F.V (m.F.a j)) := by
    rw [m.eq]
    exact Y.presheaf.germ_res_apply (homOfLE m.sub) (g z) h _
  unfold evaluate
  rw [e]

include base in
theorem restrict_direction (cov : MatchedCover p q d) {u : Z ⟶ X} (hu : g ≫ₘ d = u) :
    ∃ a : Direction p u H, a.scalar = b.scalar ∧
      ∀ {m} (F : Matched p q d m) (z : Z) (hy : g z ∈ F.G.V) (hx : u z ∈ F.F.V) (j : Fin m),
        evaluate p u a.d F.F.V (F.F.a j) z hx = evaluate q g b.d F.G.V (F.G.a j) z hy := by
  subst u
  choose a ha using fun z => restrict_vector base g z (b.d z)
  have ev (U : X.Opens) (f : Γ(X,U)) (z : Z) (hz : (g ≫ₘ d) z ∈ U) :
      evaluate p (g ≫ₘ d) a U f z hz =
        evaluate q g b.d (d ⁻¹ᵁ U) (d.app U f) z hz := ha z U f hz
  have onto : ∀ z, IsUnit (b.scalar z) ∨ ∃ (U : X.Opens) (f : Γ(X,U))
      (hz : (g ≫ₘ d) z ∈ U), IsUnit (evaluate p _ a U f z hz) := by
    intro z
    obtain ⟨m,F,hy⟩ := cov (g z)
    rcases F.G.unit_at b z hy with h|⟨j,hj⟩
    · exact Or.inl h
    refine Or.inr ⟨F.F.V,F.F.a j,F.sub hy,?_⟩
    rw [ev,← F.eval b z hy j]
    exact hj
  refine ⟨⟨b.scalar,b.regular,a,?_,onto⟩,rfl,?_⟩
  · intro U f z hz
    obtain ⟨V,hv,e,t,ht⟩ := b.localForm _ (d.app U f) z hz
    refine ⟨V,hv,e,t,fun w hw => ?_⟩
    rw [ev]
    exact ht w hw
  · intro m F z hy hx j
    exact (ev _ _ _ hx).trans (F.eval b z hy j).symm

#print axioms matched_open
#print axioms restrict_direction

end H4.Stacks433.Cotangent
end
