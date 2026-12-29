import H4SeedGrComparison
import H4Work05SpanVector

/-!
# 対角化による普遍部分束の同型

局所枠での変換を切断に降ろす。Gr 上の階数 6 の束を二つの分類射で
引いたとき、同じ基底上で T とその逆による線形同型を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
namespace H4.Generic.IncidenceChart.Gr
open H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {Y Z : Scheme.{0}} {g h : Y ⟶ scheme} {A : Matrix V V Γ(Y, ⊤)}

private theorem vector_ext (c : Y.OpenCover.{0}) (x : Y ⟶ base)
    (a b : V → Γ(Y, ⊤)) (e : ∀ i, (c.f i).appTop.hom ∘ a = (c.f i).appTop.hom ∘ b) :
    a = b := by
  have eq : AffineSpace.homOfVector x a = AffineSpace.homOfVector x b := by
    apply c.hom_ext
    intro i
    rw [AffineSpace.comp_homOfVector,AffineSpace.comp_homOfVector]
    exact congrArg (AffineSpace.homOfVector (c.f i ≫ x)) (e i)
  funext j
  have p := AffineSpace.homOfVector_appTop_coord x a j
  rw [eq,AffineSpace.homOfVector_appTop_coord] at p
  exact p.symm

private theorem map_vec {I J : Type} [Fintype J] (v : Z ⟶ Y)
    (M : Matrix I J Γ(Y, ⊤)) (b : J → Γ(Y, ⊤)) :
    v.appTop.hom ∘ (M *ᵥ b) = (M.map v.appTop.hom) *ᵥ (v.appTop.hom ∘ b) :=
  funext fun j => RingHom.map_mulVec _ _ _ j

private theorem recover {R : Type} [CommRing R] (e : Index) (B : Matrix V U R)
    (hb : rows e B = 1) (z : U → R) (j : U) :
    (B *ᵥ z) (e (.inl j)) = z j := by
  change (rows e B *ᵥ z) j = _
  rw [hb,Matrix.one_mulVec]

theorem Moves.contains (a : Moves A g h) {b : V → Γ(Y, ⊤)} (hb : Contains g b) :
    Contains h (A *ᵥ b) := by
  intro T v i x hv
  let z := v.appTop.hom ∘ (A *ᵥ b)
  let t := fun j : U => z (i (.inl j))
  refine ⟨t,?_⟩
  let c : T.OpenCover.{0} := data.openCover.pullback₁ (v ≫ g)
  apply vector_ext c (v ≫ g ≫ structureMap)
  intro j
  let w := c.f j
  let y : c.X j ⟶ chart := pullback.snd (v ≫ g) (ι j)
  have e : ((w ≫ v) ≫ g) = (y ≫ ι j) := by rw [Category.assoc]; exact pullback.condition
  obtain ⟨u,hu⟩ := hb (w ≫ v) j y e
  obtain ⟨r,_,hr⟩ := a (w ≫ v) j y e (𝟙 _) i (w ≫ x)
    (by rw [Category.id_comp,Category.assoc,hv,Category.assoc])
  rw [Scheme.Hom.id_appTop] at hr
  change A.map (w ≫ v).appTop.hom * frame j y = frame i (w ≫ x) * r at hr
  have hz : w.appTop.hom ∘ z = frame i (w ≫ x) *ᵥ (r *ᵥ u) := by
    change (w ≫ v).appTop.hom ∘ (A *ᵥ b) = _
    rw [map_vec,hu,Matrix.mulVec_mulVec,hr,Matrix.mulVec_mulVec]
  have ht : w.appTop.hom ∘ t = r *ᵥ u := by
    funext k
    exact (congrFun hz (i (.inl k))).trans (recover i _ (rows_self i _) _ k)
  change w.appTop.hom ∘ z = w.appTop.hom ∘ (frame i x *ᵥ t)
  rw [hz,map_vec,← frame_comp,ht]

abbrev taut (g : Y ⟶ scheme) := pullback g Taut.bundle
abbrev foot (g : Y ⟶ scheme) : taut g ⟶ Y := pullback.fst _ _
abbrev vec (g : Y ⟶ scheme) : taut g ⟶ Taut.total := pullback.snd _ _

theorem Moves.lift (a : Moves A g h) :
    ∃ f : taut g ⟶ taut h, (f ≫ foot h) = foot g ∧
      Taut.read (f ≫ vec h) = A.map (foot g).appTop.hom *ᵥ Taut.read (vec g) := by
  have b : Contains (foot g ≫ g) (Taut.read (vec g)) := by
    rw [foot,pullback.condition]
    exact Taut.mem (vec g)
  obtain ⟨f,⟨hf,ef⟩,_⟩ := Taut.represents _ _ (Moves.contains (a.comp (foot g)) b)
  exact ⟨pullback.lift (foot g) f hf.symm,pullback.lift_fst ..,
    by rw [vec,pullback.lift_snd]; exact ef⟩

private theorem cancel {D : Matrix V V Γ(Y, ⊤)} (inv : D * A = 1)
    (f : taut g ⟶ taut h) (b : taut h ⟶ taut g)
    (hf : (f ≫ foot h) = foot g) (hb : (b ≫ foot g) = foot h)
    (ef : Taut.read (f ≫ vec h) = A.map (foot g).appTop.hom *ᵥ Taut.read (vec g))
    (eb : Taut.read (b ≫ vec g) = D.map (foot h).appTop.hom *ᵥ Taut.read (vec h)) :
    (f ≫ b) = 𝟙 _ := by
  have k : ((f ≫ b) ≫ foot g) = foot g := by rw [Category.assoc,hb,hf]
  apply pullback.hom_ext
  · rw [Category.id_comp]; exact k
  · rw [Category.id_comp]
    apply Taut.arrow_ext
    · rw [Category.assoc,← pullback.condition,← Category.assoc]
      exact congrArg (fun z => z ≫ g) k
    · change Taut.read ((f ≫ b) ≫ vec g) = Taut.read (vec g)
      have p : (D.map (foot h).appTop.hom).map f.appTop.hom = D.map (foot g).appTop.hom := by
        rw [← hf,Scheme.Hom.comp_appTop]; rfl
      rw [Category.assoc,Taut.read_comp,eb,map_vec,p,← Taut.read_comp,ef,
        Matrix.mulVec_mulVec,← Matrix.map_mul,inv,Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec]

theorem Moves.bundle_iso (a : Moves A g h) (ha : IsUnit A.det) :
    ∃ e : taut g ≅ taut h, (e.hom ≫ foot h) = foot g ∧
      Taut.read (e.hom ≫ vec h) = A.map (foot g).appTop.hom *ᵥ Taut.read (vec g) := by
  obtain ⟨f,hf,ef⟩ := a.lift
  obtain ⟨b,hb,eb⟩ := Moves.lift (a.reverse _ (Matrix.nonsing_inv_mul A ha))
  exact ⟨⟨f,b,cancel (Matrix.nonsing_inv_mul A ha) f b hf hb ef eb,
    cancel (Matrix.mul_nonsing_inv A ha) b f hb hf eb ef⟩,hf,ef⟩

theorem tautological_iso :
    ∃ e : taut originalPlane ≅ taut diagonalPlane,
      (e.hom ≫ foot diagonalPlane) = foot originalPlane ∧
      Taut.read (e.hom ≫ vec diagonalPlane) =
        (change scalar).map (foot originalPlane).appTop.hom *ᵥ Taut.read (vec originalPlane) :=
  Moves.bundle_iso (moves_exists (change scalar) (change_unit scalar) originalPlane).choose_spec.1
    (change_unit scalar)

#print axioms Moves.contains
#print axioms tautological_iso
end H4.Generic.IncidenceChart.Gr
end
