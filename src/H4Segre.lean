import H4ProjectiveCharts

/-!
# 有限次元の射影空間の積のセグレ埋め込み

各標準開で座標の積を取る。標的の標準開上では一行と一列を読んで二つの射影に戻す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM.Segre
open ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {m n d : ℕ} {S T : Scheme.{0}}
abbrev Idx (m : ℕ) := Fin (m + 1)
abbrev base (k : Type) [Field k] (m : ℕ) : projectiveSpaceOfDim k m ⟶ Spec (.of k) :=
  projectiveMap k m
abbrev pair (k : Type) [Field k] (m n : ℕ) := pullback (base k m) (base k n)
abbrev left (k : Type) [Field k] (m n : ℕ) := pullback.fst (base k m) (base k n)
abbrev right (k : Type) [Field k] (m n : ℕ) := pullback.snd (base k m) (base k n)

variable (e : Idx m × Idx n ≃ Idx d)
variable {i i' : Idx m} {j j' : Idx n}

def matrix (s : T ⟶ Spec (.of k)) (f : T ⟶ Spec (.of (RingAt k i)))
    (g : T ⟶ Spec (.of (RingAt k j))) : T ⟶ Spec (.of (RingAt k (e (i,j)))) :=
  make s (fun l => coord f (e.symm l).1 * coord g (e.symm l).2) (by simp)

theorem matrix_base (s : T ⟶ Spec (.of k)) (f : T ⟶ Spec (.of (RingAt k i)))
    (g : T ⟶ Spec (.of (RingAt k j))) :
    matrix e s f g ≫ chart k (e (i,j)) ≫ base k d = s := make_base ..

theorem entry (a : S ⟶ T) (s : T ⟶ Spec (.of k)) (f : T ⟶ Spec (.of (RingAt k i)))
    (g : T ⟶ Spec (.of (RingAt k j))) (x : Idx m) (y : Idx n) :
    coord (a ≫ matrix e s f g) (e (x,y)) = coord (a ≫ f) x * coord (a ≫ g) y := by
  simp [coord_comp, matrix]

def square (k : Type) [Field k] (a : Idx m × Idx n) : (pair k m n).Opens :=
  ((left k m n) ⁻¹ᵁ (chart k a.1).opensRange) ⊓
  ((right k m n) ⁻¹ᵁ (chart k a.2).opensRange)

def cover (k : Type) [Field k] (m n : ℕ) : (pair k m n).OpenCover :=
  (pair k m n).openCoverOfIsOpenCover (square k) (by
    apply top_unique
    intro x _
    obtain ⟨a, u, hu⟩ := (chartOpenCover k m).exists_eq (left k m n x)
    obtain ⟨b, v, hv⟩ := (chartOpenCover k n).exists_eq (right k m n x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(a,b), ⟨u,hu⟩, ⟨v,hv⟩⟩)

variable (k) (a : Idx m × Idx n)
abbrev inc := (square k a).ι
abbrev structureMap := inc k a ≫ left k m n ≫ base k m

def row : (square k a).toScheme ⟶ Spec (.of (RingAt k a.1)) :=
  IsOpenImmersion.lift (chart k a.1) (inc k a ≫ left k m n)
    (by rintro _ ⟨x, rfl⟩; exact x.2.1)

def col : (square k a).toScheme ⟶ Spec (.of (RingAt k a.2)) :=
  IsOpenImmersion.lift (chart k a.2) (inc k a ≫ right k m n)
    (by rintro _ ⟨x, rfl⟩; exact x.2.2)

@[reassoc] theorem row_eq : row k a ≫ chart k a.1 = inc k a ≫ left k m n :=
  IsOpenImmersion.lift_fac ..

@[reassoc] theorem col_eq : col k a ≫ chart k a.2 = inc k a ≫ right k m n :=
  IsOpenImmersion.lift_fac ..

def localMap : (square k a).toScheme ⟶ projectiveSpaceOfDim k d :=
  matrix e (structureMap k a) (row k a) (col k a) ≫ chart k (e a)

theorem localMap_base : localMap k e a ≫ base k d = structureMap k a := by
  rw [localMap, Category.assoc, matrix_base]

theorem compatible (b : Idx m × Idx n) :
    pullback.fst (inc k a) (inc k b) ≫ localMap k e a =
    pullback.snd (inc k a) (inc k b) ≫ localMap k e b := by
  let l := pullback.fst (inc k a) (inc k b)
  let r := pullback.snd (inc k a) (inc k b)
  have hw : l ≫ inc k a = r ≫ inc k b := pullback.condition
  have h₁ : (l ≫ row k a) ≫ chart k a.1 = (r ≫ row k b) ≫ chart k b.1 := by
    rw [Category.assoc, Category.assoc, row_eq, row_eq, ← Category.assoc, hw, Category.assoc]
  have h₂ : (l ≫ col k a) ≫ chart k a.2 = (r ≫ col k b) ≫ chart k b.2 := by
    rw [Category.assoc, Category.assoc, col_eq, col_eq, ← Category.assoc, hw, Category.assoc]
  unfold localMap
  rw [← Category.assoc, ← Category.assoc]
  apply chart_eq
  · simp only [Category.assoc, matrix_base, structureMap, pullback.condition_assoc]
  · intro t
    obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective t
    obtain ⟨i',j'⟩ := b
    rw [entry, entry, entry, transition _ _ h₁ x, transition _ _ h₂ y]
    ring

def morphism (m n : ℕ) (e : Idx m × Idx n ≃ Idx d) :
    pair k m n ⟶ projectiveSpaceOfDim k d :=
  (cover k m n).glueMorphisms (localMap k e) (compatible k e)

@[reassoc] theorem inc_morphism : inc k a ≫ morphism k m n e = localMap k e a :=
  Scheme.Cover.ι_glueMorphisms (cover k m n) _ _ a

theorem overBase : morphism k m n e ≫ base k d = left k m n ≫ base k m := by
  apply (cover k m n).hom_ext
  intro a
  exact (inc_morphism_assoc k e a _).trans (localMap_base k e a)

variable (b : Idx m × Idx n)

abbrev chartBase := chart k (e b) ≫ base k d

def getRow : Spec (.of (RingAt k (e b))) ⟶ Spec (.of (RingAt k b.1)) :=
  make (chartBase k e b) (fun x => coord (𝟙 (Spec (.of (RingAt k (e b))))) (e (x,b.2))) (by simp)

def getCol : Spec (.of (RingAt k (e b))) ⟶ Spec (.of (RingAt k b.2)) :=
  make (chartBase k e b) (fun y => coord (𝟙 (Spec (.of (RingAt k (e b))))) (e (b.1,y))) (by simp)

def recover : Spec (.of (RingAt k (e b))) ⟶ pair k m n :=
  pullback.lift (getRow k e b ≫ chart k b.1) (getCol k e b ≫ chart k b.2) (by
    rw [Category.assoc, Category.assoc, getRow, getCol, base, base, make_base, make_base])

theorem recover_local (a : Idx m × Idx n) (f : T ⟶ (square k a).toScheme)
    (z : T ⟶ Spec (.of (RingAt k (e b)))) (h : f ≫ localMap k e a = z ≫ chart k (e b)) :
    f ≫ inc k a = z ≫ recover k e b := by
  have hb : f ≫ structureMap k a = z ≫ chartBase k e b := by
    rw [← localMap_base k e a, ← Category.assoc, h, Category.assoc]
  have hxy (x : Idx m) (y : Idx n) :
      coord (f ≫ row k a) x * coord (f ≫ col k a) y =
      (coord (f ≫ row k a) b.1 * coord (f ≫ col k a) b.2) * coord z (e (x,y)) := by
    unfold localMap at h
    rw [← Category.assoc] at h
    obtain ⟨i',j'⟩ := b
    simpa only [entry] using transition _ _ h (e (x,y))
  have hu : IsUnit (coord (f ≫ row k a) b.1 * coord (f ≫ col k a) b.2) :=
    IsUnit.of_mul_eq_one _ (by simpa using (hxy a.1 a.2).symm)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, recover, pullback.lift_fst, ← row_eq,
      ← Category.assoc, ← Category.assoc]
    apply chart_eq
    · rw [Category.assoc, row_eq_assoc, Category.assoc z, getRow, make_base]
      exact hb
    · intro x
      rw [coord_comp z, getRow, coord_make, ← coord_comp, Category.comp_id]
      apply (isUnit_of_mul_isUnit_right hu).mul_right_cancel
      rw [hxy]
      ring
  · rw [Category.assoc, Category.assoc, recover, pullback.lift_snd, ← col_eq,
      ← Category.assoc, ← Category.assoc]
    apply chart_eq
    · rw [Category.assoc, col_eq_assoc, Category.assoc z, getCol, make_base,
        ← pullback.condition]
      exact hb
    · intro y
      rw [coord_comp z, getCol, coord_make, ← coord_comp, Category.comp_id]
      apply (isUnit_of_mul_isUnit_left hu).mul_left_cancel
      rw [hxy]
      ring

theorem recover_eq (x : T ⟶ pair k m n) (z : T ⟶ Spec (.of (RingAt k (e b))))
    (w : x ≫ morphism k m n e = z ≫ chart k (e b)) : x = z ≫ recover k e b := by
  apply ((cover k m n).pullback₁ x).hom_ext
  intro a
  let l := pullback.fst x (inc k a)
  let r := pullback.snd x (inc k a)
  have hc : l ≫ x = r ≫ inc k a := pullback.condition
  change l ≫ x = l ≫ z ≫ recover k e b
  rw [hc, ← Category.assoc l z]
  apply recover_local
  rw [← inc_morphism k e a, ← Category.assoc, ← hc, Category.assoc, w, Category.assoc]

theorem immersion : IsImmersion (morphism k m n e) := by
  apply IsZariskiLocalAtTarget.of_openCover (chartOpenCover k d)
  intro t
  change Fin (d+1) at t
  obtain ⟨b, rfl⟩ := e.surjective t
  let p := morphism k m n e
  let c := chart k (e b)
  have eq := recover_eq k e b (pullback.fst p c) (pullback.snd p c) pullback.condition
  have : IsImmersion (pullback.snd p c ≫ recover k e b) := by
    rw [← eq]
    infer_instance
  exact IsImmersion.of_comp (pullback.snd p c) (recover k e b)

end H4.LM.Segre

namespace H4.LM

set_option backward.isDefEq.respectTransparency false in
theorem quasiProjective_product {k : Type} [Field k] {P V : Scheme.{0}}
    (p : P ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k)) (hp : QuasiProjective p)
    (hv : QuasiProjective v) : QuasiProjective (pullback.fst p v ≫ p) := by
  obtain ⟨m, f, hf, hfp⟩ := hp
  obtain ⟨n, g, hg, hgv⟩ := hv
  let e : Segre.Idx m × Segre.Idx n ≃ Segre.Idx (m*n+m+n) :=
    Fintype.equivOfCardEq (by simp [Segre.Idx]; ring)
  let i := pullback.map p v (projectiveMap k m) (projectiveMap k n) f g (𝟙 _)
    (by simp [hfp]) (by simp [hgv])
  have : IsImmersion i := by
    have : MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsImmersion :=
      ⟨fun f g _ _ => IsImmersion.comp f g⟩
    exact MorphismProperty.pullbackMap (P := @IsImmersion) hf hg hfp.symm hgv.symm
  let j : pullback (projectiveMap k m) (projectiveMap k n) ⟶ projectiveSpace k (m*n+m+n) :=
    Segre.morphism k m n e
  have : IsImmersion j := Segre.immersion k e
  have hj : j ≫ projectiveMap k (m*n+m+n) =
      pullback.fst (projectiveMap k m) (projectiveMap k n) ≫ projectiveMap k m :=
    Segre.overBase k e
  refine ⟨_, i ≫ j, inferInstance, ?_⟩
  rw [Category.assoc, hj]
  simp [i, pullback.map, hfp]

theorem projectiveAmbient_of_qp {k : Type} [Field k] {P : Scheme.{0}}
    (p : P ⟶ Spec (.of k)) (hp : QuasiProjective p) : ProjectiveAmbient p :=
  fun n => quasiProjective_product p (projectiveMap k n) hp ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩

#print axioms projectiveAmbient_of_qp
end H4.LM
end
