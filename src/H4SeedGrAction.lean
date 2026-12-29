import H4Work05SpanPlane

/-!
# 座標変換を Gr の任意の試験スキーム上で行う

局所枠の像を満階数開集合で分類し、平面への射を貼り合わせる。
試験スキーム全体で普遍部分束が自明であるという仮定は置かない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
namespace H4.Generic.IncidenceChart.Gr
open H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

variable {Y Z : Scheme.{0}} {g h : Y ⟶ scheme} {A : Matrix V V Γ(Y, ⊤)}
  {B : Matrix V U Γ(Y, ⊤)}

theorem basis_comp (b : IsBasis g B) (f : Z ⟶ Y) :
    IsBasis (f ≫ g) (B.map f.appTop.hom) := by
  intro T v i x e
  rw [← Category.assoc] at e
  have a := b (v ≫ f) i x e
  rw [Scheme.Hom.comp_appTop] at a
  exact a

theorem basis_mul (b : IsBasis g B) (r : Matrix U U Γ(Y, ⊤)) (hr : IsUnit r.det) :
    IsBasis g (B*r) := by
  intro T v i x e
  obtain ⟨s,hs,a⟩ := b v i x e
  refine ⟨s * v.appTop.hom.mapMatrix r,?_,?_⟩
  · rw [det_mul,← RingHom.map_det]; exact hs.mul (hr.map _)
  · rw [Matrix.map_mul,a,Matrix.mul_assoc]; rfl

theorem basis_frame (e : Index) (x : Y ⟶ chart) : IsBasis (x ≫ ι e) (frame e x) := by
  intro T v d y eq
  rw [← Category.assoc] at eq
  rw [← frame_comp]
  exact same_of_eq eq.symm

theorem basis_independent (b : IsBasis g B) : Independent B := by
  obtain ⟨v,⟨_,hv⟩,_⟩ := (frames g B).mp b
  rw [← hv]
  exact (full_iff _).mp (by rintro _ ⟨z,rfl⟩; exact ⟨v z,rfl⟩)

theorem basis_unique (b : IsBasis g B) (c : IsBasis h B) : g = h :=
  ((unique_plane (g ≫ structureMap) B).mp (basis_independent b)).unique b c

def Moves (A : Matrix V V Γ(Y, ⊤)) (g h : Y ⟶ scheme) : Prop :=
  ∀ {T : Scheme.{0}} (v : T ⟶ Y) (i : Index) (x : T ⟶ chart),
    (v ≫ g) = (x ≫ ι i) → IsBasis (v ≫ h) (A.map v.appTop.hom * frame i x)

theorem Moves.comp (a : Moves A g h) (v : Z ⟶ Y) :
    Moves (A.map v.appTop.hom) (v ≫ g) (v ≫ h) := by
  intro T w i x eq
  rw [← Category.assoc] at eq
  have b : IsBasis _ _ := a (w ≫ v) i x eq
  rw [Category.assoc,Scheme.Hom.comp_appTop] at b
  exact @b

theorem Moves.unique {k : Y ⟶ scheme} (a : Moves A g h) (b : Moves A g k) : h = k := by
  apply (data.openCover.pullback₁ g).hom_ext
  intro i
  let x := pullback.snd g (ι i)
  exact basis_unique (a _ i x pullback.condition) (b _ i x pullback.condition)

theorem moves_exists (A : Matrix V V Γ(Y, ⊤)) (ha : IsUnit A.det) (g : Y ⟶ scheme) :
    ∃! h, Moves A g h := by
  let c : Y.OpenCover.{0} := data.openCover.pullback₁ g
  let x (i : c.I₀) : c.X i ⟶ chart := pullback.snd g (ι i)
  have eq (i : c.I₀) : (c.f i ≫ g) = (x i ≫ ι i) := pullback.condition
  let F (i : c.I₀) := A.map (c.f i).appTop.hom * frame i (x i)
  have ex (i : c.I₀) : ∃! h, IsBasis h (F i) := by
    apply (unique_plane (c.f i ≫ g ≫ structureMap) (F i)).mp
    intro z
    let f := ((c.X i).Γevaluation z).hom
    have u : IsUnit (f.mapMatrix ((c.f i).appTop.hom.mapMatrix A)).det := by
      rw [← RingHom.map_det,← RingHom.map_det]; exact (ha.map _).map _
    unfold F
    rw [Matrix.map_mul]
    refine (Matrix.rank_mul_eq_right_of_isUnit_det _ _ u).trans ?_
    exact basis_independent (basis_frame i (x i)) z
  choose H hH _ using ex
  have together (i j : c.I₀) :
      (pullback.fst (c.f i) (c.f j) ≫ H i) = (pullback.snd _ _ ≫ H j) := by
    let l := pullback.fst (c.f i) (c.f j)
    let r := pullback.snd (c.f i) (c.f j)
    have w : (l ≫ c.f i) = (r ≫ c.f j) := pullback.condition
    have e : ((l ≫ x i) ≫ ι i) = ((r ≫ x j) ≫ ι j) := by
      rw [Category.assoc,Category.assoc,← eq,← eq,← Category.assoc,w,Category.assoc]
    obtain ⟨t,ht,et⟩ := same_of_eq e
    have a : IsBasis _ _ := basis_mul (basis_comp (hH i) l) t ht
    apply basis_unique a
    have b : IsBasis _ _ := basis_comp (hH j) r
    have key : (F j).map r.appTop.hom = (F i).map l.appTop.hom * t := by
      unfold F
      rw [Matrix.map_mul,Matrix.map_mul,← frame_comp,← frame_comp,et,← Matrix.mul_assoc]
      have q := congrArg (fun z => A.map (Scheme.Hom.appTop z).hom) w
      rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at q
      exact congrArg (fun m => m * frame i (l ≫ x i) * t) q.symm
    rwa [key] at b
  let k := Scheme.Cover.glueMorphisms c H together
  have kf (i : c.I₀) : (c.f i ≫ k) = H i := by
    unfold k
    exact Scheme.Cover.ι_glueMorphisms c H together i
  have mk : Moves A g k := by
    intro T v i y e
    let u : T ⟶ c.X i := pullback.lift v y e
    have hv : (u ≫ c.f i) = v := pullback.lift_fst ..
    have hy : (u ≫ x i) = y := pullback.lift_snd ..
    have a : IsBasis _ _ := basis_comp (hH i) u
    rw [← kf,← Category.assoc,hv] at a
    have key : (F i).map u.appTop.hom = A.map v.appTop.hom * frame i y := by
      unfold F
      rw [Matrix.map_mul,← frame_comp,hy]
      conv_rhs => lhs; rw [← hv,Scheme.Hom.comp_appTop]
      rfl
    rw [← key]; exact @a
  exact ⟨k,mk,fun _ b => b.unique mk⟩

theorem Moves.reverse (a : Moves A g h) (D : Matrix V V Γ(Y, ⊤)) (hd : D * A = 1) :
    Moves D h g := by
  intro T v j y ey S w i x ex
  have b : IsBasis _ _ := a (w ≫ v) i x (by rw [Category.assoc,ex])
  obtain ⟨r,hr,eq⟩ := b (𝟙 S) j (w ≫ y)
    (by rw [Category.id_comp,Category.assoc,ey,Category.assoc])
  rw [Scheme.Hom.id_appTop] at eq
  change A.map (w ≫ v).appTop.hom * frame i x = _ at eq
  refine ⟨r⁻¹,r.isUnit_nonsing_inv_det hr,?_⟩
  have inv : D.map (w ≫ v).appTop.hom * A.map (w ≫ v).appTop.hom = 1 := by
    rw [← Matrix.map_mul,hd,Matrix.map_one _ (map_zero _) (map_one _)]
  have key := congrArg (fun M : Matrix V U Γ(S, ⊤) =>
    D.map (w ≫ v).appTop.hom * M * r⁻¹) eq
  rw [← Matrix.mul_assoc,inv,Matrix.one_mul,Matrix.mul_assoc _ _ r⁻¹,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv r hr,Matrix.mul_one] at key
  rw [Matrix.map_mul,← frame_comp]
  rw [Scheme.Hom.comp_appTop] at key
  exact key.symm

#print axioms moves_exists
#print axioms Moves.reverse
end H4.Generic.IncidenceChart.Gr
end
