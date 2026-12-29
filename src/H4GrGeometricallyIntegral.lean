import H4GrReflection
import H4Work10CoordinatesGround

/-! # 対角模型の幾何的整性
任意の体上の二つの非空開を、一般点の上の同じ標準座標で結ぶ。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix Kap15
namespace H4.Generic.IncidenceChart.Gr
open H4.LM.Segre
local infixr:80 " ≫ₛ " => CategoryStruct.comp
open H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Curve
variable {R S : Type} [CommRing R] [CommRing S] {Y Z : Scheme.{0}}
def IsFrame (e : Index) (b : V → R) (x : Matrix W U R) : Prop :=
  FrameEq (fun j => b (e (.inr j))) (fun i => -b (e (.inl i))) (fun i j => x j i)

theorem isFrame_map (e : Index) (f : R →+* S) {b : V → R} {x : Matrix W U R}
    (h : IsFrame e b x) : IsFrame e (f ∘ b) (x.map f) := by
  have t := frame_map f h
  unfold IsFrame
  simpa only [Function.comp_def,map_neg,Matrix.map_apply] using t

theorem chart_eq (e : Index) (b : V → R) (x : Matrix W U R) :
    ((graph x).submatrix e.symm id)ᵀ * diagonal b * (graph x).submatrix e.symm id = 0 ↔ IsFrame e b x := by
  rw [← Matrix.ext_iff]
  unfold IsFrame FrameEq
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [Matrix.mul_apply,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.submatrix_apply,
    e.symm_apply_apply,id_eq,Matrix.zero_apply,graph,fromRows_apply_inl,fromRows_apply_inr,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have comm : (∑ k, x k i * b (e (.inr k)) * x k j) =
      dot (fun k => b (e (.inr k))) (fun k => x k i) (fun k => x k j) := by
    unfold dot
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (x k i)]
  rw [comm]
  by_cases t : i = j <;> simp [t,add_eq_zero_iff_eq_neg']

theorem orth_iff (e : Index) (x : Y ⟶ Gr.chart) (b : V → Γ(Y, ⊤)) :
    orthogonal (diagonal b) (x ≫ₛ ι e) ↔ IsFrame e b (coords.map x.appTop.hom) := by
  rw [← chart_eq,← frame_eq]
  constructor
  · intro h
    have z := h (𝟙 _) e x (Category.id_comp _)
    simpa using z
  · intro h T v d y eq
    obtain ⟨r,_,hr⟩ := (same_of_eq ((Category.assoc v x (ι e)).trans eq))
    rw [hr,frame_comp]
    have z := congrArg (fun M => Matrix.map M v.appTop.hom) h
    have zz : Matrix.map (0 : Matrix U U Γ(Y, ⊤)) v.appTop.hom = 0 := by ext; simp
    simp only [Matrix.map_mul,transpose_map,zz] at z
    rw [transpose_mul]
    simp only [Matrix.mul_assoc] at z ⊢
    rw [← Matrix.mul_assoc ((diagonal b).map v.appTop.hom) _ r,
        ← Matrix.mul_assoc _ _ r,z,Matrix.zero_mul,Matrix.mul_zero]

abbrev up (R : Type) [CommRing R] := (Scheme.ΓSpecIso (.of R)).inv.hom
abbrev down (R : Type) [CommRing R] := (Scheme.ΓSpecIso (.of R)).hom.hom
abbrev arrow (f : R →+* S) := Spec.map (CommRingCat.ofHom f)

@[simp] theorem ud (v : Γ(Spec (.of R), ⊤)) : up R (down R v) = v := by
  change (((Scheme.ΓSpecIso (.of R)).hom ≫ₛ (Scheme.ΓSpecIso (.of R)).inv) v) = _
  simp

theorem nat (f : R →+* S) (v : R) :
    (arrow f).appTop.hom (up R v) = up S (f v) := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ₛ (arrow f).appTop) v = _
  rw [← Scheme.ΓSpecIso_inv_naturality]; rfl

variable {K : Type} [Field K] {F : Type} [Field F]
abbrev vals (x : Spec (.of K) ⟶ Gr.chart) :=
  (coords.map x.appTop.hom).map (down K)

theorem values_at (e : Index) (p : Spec (.of K) ⟶ ground)
    (x : Spec (.of K) ⟶ Gr.chart) (hx : p ≫ₛ groundPlane = x ≫ₛ ι e) :
    IsFrame e (fun i => down K (H4.LM.Segre.read (p ≫ₛ groundMap) (coeff₀ i))) (vals x) := by
  have h : orthogonal (form (p ≫ₛ groundMap)) (x ≫ₛ ι e) := by
    rw [← hx, form_comp]
    intro T v i y h
    rw [← Category.assoc] at h
    have k := ground_valid (v ≫ₛ p) i y h
    rw [Scheme.Hom.comp_appTop] at k
    exact k
  exact isFrame_map e (down K) ((orth_iff e x _).mp h)

theorem recover (v : Spec (.of K) ⟶ Gr.chart) (z : Matrix W U R)
    (g : Spec (.of R) ⟶ base) (f : R →+* K) (eq : z.map f = vals v) :
    arrow f ≫ₛ vector g (z.map (up R)) = v := by
  apply AffineSpace.hom_ext
  · apply read_mono; exact Subsingleton.elim _ _
  rintro ⟨i,j⟩
  have h := congrArg (fun M : Matrix W U Γ(Spec (.of R), ⊤) => M i j)
    (coords_vector g (z.map (up R)))
  change (vector g (z.map (up R))).appTop.hom (coords i j) = up R (z i j) at h
  rw [Scheme.Hom.comp_appTop]
  change (arrow f).appTop.hom ((vector g _).appTop.hom (coords i j)) = v.appTop.hom (coords i j)
  rw [h,nat]
  have t : f (z i j) = down K (v.appTop.hom (coords i j)) :=
    congrArg (fun M : Matrix W U K => M i j) eq
  rw [t,ud]

theorem ground_ext {p q : Y ⟶ ground} (h : p ≫ₛ groundMap = q ≫ₛ groundMap)
    (h' : p ≫ₛ groundPlane = q ≫ₛ groundPlane) : p = q := by
  have k : orthogonal (form (q ≫ₛ groundMap)) (q ≫ₛ groundPlane) := by
    rw [form_comp]
    intro T v i y hv
    rw [← Category.assoc] at hv
    have z := ground_valid (v ≫ₛ q) i y hv
    rw [Scheme.Hom.comp_appTop] at z
    exact z
  exact ((ground_points _ _).mp k).unique ⟨h,h'⟩ ⟨rfl,rfl⟩

theorem ev_zero : arrow (atZero (K := K)) ≫ₛ arrow const = 𝟙 _ := by
  unfold arrow
  rw [← Spec.map_comp,show CommRingCat.ofHom const ≫ₛ CommRingCat.ofHom (atZero (K := K)) =
    𝟙 _ by ext; apply at_const0,Spec.map_id]
theorem ev_one : arrow (atOne (K := K)) ≫ₛ arrow const = 𝟙 _ := by
  unfold arrow
  rw [← Spec.map_comp,show CommRingCat.ofHom const ≫ₛ CommRingCat.ofHom (atOne (K := K)) =
    𝟙 _ by ext; apply at_const1,Spec.map_id]

/-- 同一標準開内の二つの体値点を結ぶ。 -/
theorem connect (e : Index) (p q : Spec (.of K) ⟶ ground)
    (eq : p ≫ₛ groundMap = q ≫ₛ groundMap)
    (x y : Spec (.of K) ⟶ Gr.chart) (hx : p ≫ₛ groundPlane = x ≫ₛ ι e)
    (hy : q ≫ₛ groundPlane = y ≫ₛ ι e) :
    ∃ c : Spec (.of (PathRing K)) ⟶ ground, c ≫ₛ groundMap = arrow const ≫ₛ p ≫ₛ groundMap ∧
      arrow atZero ≫ₛ c = p ∧ arrow atOne ≫ₛ c = q := by
  let f : K₀ →+* K := (down K).comp (H4.LM.Segre.read (p ≫ₛ groundMap))
  have := charZero_stage f
  let b := f ∘ coeff₀
  have ne (j : V) : b j ≠ 0 := (map_ne_zero f).mpr (coeff₀_ne j)
  have h := values_at e p x hx
  have t := values_at e q y hy
  rw [← eq] at t
  obtain ⟨z,hz,ez,eo⟩ := Curve.join (K:=K) (a:=fun j => b (e (.inr j)))
    (d:=fun i => -b (e (.inl i))) (X:=fun i j => vals x j i) (Y:=fun i j => vals y j i)
    (fun _ => ne _) (fun _ => neg_ne_zero.mpr (ne _)) h t
  let A : Matrix W U (PathRing K) := Matrix.of fun j i => z i j
  have A0 : A.map atZero = vals x := by ext j i; exact congrFun (ez i) j
  have A1 : A.map atOne = vals y := by ext j i; exact congrFun (eo i) j
  let B := arrow const ≫ₛ x ≫ₛ toBase
  let M := vector B (A.map (up (PathRing K)))
  let g := arrow const ≫ₛ p ≫ₛ groundMap
  have frameA : IsFrame e (const ∘ b) A := by
    unfold IsFrame
    simpa only [Function.comp_def,map_neg,A,Matrix.of_apply] using hz
  have co : (H4.LM.Segre.read g ∘ coeff₀) = up (PathRing K) ∘ const ∘ b := by
    ext i
    rw [Function.comp_apply, read_comp]
    change (arrow const).appTop.hom _ = up (PathRing K) (const (down K (H4.LM.Segre.read (p ≫ₛ groundMap) (coeff₀ i))))
    rw [← nat (const (K := K)),ud]
  have good : orthogonal (form g) (M ≫ₛ ι e) := by
    unfold form
    rw [orth_iff,co]
    unfold M
    rw [coords_vector]
    exact isFrame_map e _ frameA
  obtain ⟨c,⟨hc,pc⟩,_⟩ := (ground_points _ _).mp good
  refine ⟨c,hc,?_,?_⟩
  · apply ground_ext
    · rw [Category.assoc,hc,← Category.assoc,ev_zero,Category.id_comp]
    · rw [Category.assoc,pc,← Category.assoc,show M = vector B (A.map (up (PathRing K))) from rfl,recover x A B atZero A0,hx]
  · apply ground_ext
    · rw [Category.assoc,hc,← Category.assoc,ev_one,Category.id_comp,eq]
    · rw [Category.assoc,pc,← Category.assoc,show M = vector B (A.map (up (PathRing K))) from rfl,recover y A B atOne A1,hy]
/-- 一般点の上の二点を共通の剰余体に移してから曲線を作る。 -/
theorem meet (f : Spec (.of F) ⟶ initial)
    (u : Z ⟶ ground) (v : Z ⟶ Spec (.of F)) (pb : IsPullback u v groundMap f)
    [IsIntegral ground] (s t : Set Z) (hs : IsOpen s) (ht : IsOpen t)
    (x y : Z) (ex : u x = genericPoint ground) (ey : u y = genericPoint ground)
    (xs : x ∈ s) (yt : y ∈ t) : (s ∩ t).Nonempty := by
  obtain ⟨e,l,hl⟩ := data.ι_jointly_surjective (groundPlane (genericPoint ground))
  obtain ⟨z,zx,zy⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback v v) x y (Subsingleton.elim _ _)
  let K : Type := (pullback v v).residueField z
  let : Field K := inferInstanceAs (Field ((pullback v v).residueField z))
  let a : Spec (.of K) ⟶ pullback v v := (pullback v v).fromSpecResidueField z
  let p := a ≫ₛ pullback.fst v v
  let q := a ≫ₛ pullback.snd v v
  have px (k : Spec (.of K)) : p k = x := by
    rw [show p k = pullback.fst v v (a k) from rfl, show a k = z from Scheme.fromSpecResidueField_apply z k,zx]
  have qy (k : Spec (.of K)) : q k = y := by
    rw [show q k = pullback.snd v v (a k) from rfl, show a k = z from Scheme.fromSpecResidueField_apply z k,zy]
  have ev : p ≫ₛ v = q ≫ₛ v := by
    simp only [p,q,Category.assoc,pullback.condition (f:=v) (g:=v)]
  have fac (r : Spec (.of K) ⟶ Z) (h : ∀ k, u (r k) = genericPoint ground) :
      ∃ b, (r ≫ₛ u) ≫ₛ groundPlane = b ≫ₛ ι e := by
    have hsub : Set.range ⇑((r ≫ₛ u) ≫ₛ groundPlane) ⊆ Set.range ⇑(ι e) := by
      rintro _ ⟨k,rfl⟩
      exact ⟨l,by change (ι e) l = groundPlane (u (r k)); rw [h]; exact hl⟩
    exact ⟨_,(IsOpenImmersion.lift_fac (ι e) _ hsub).symm⟩
  obtain ⟨b,hb⟩ := fac p (by intro k; rw [px,ex])
  obtain ⟨d,hd⟩ := fac q (by intro k; rw [qy,ey])
  obtain ⟨c,hc,hp,hq⟩ := connect e (p ≫ₛ u) (q ≫ₛ u)
    (by simp only [Category.assoc,pb.w]; rw [← Category.assoc,ev,Category.assoc]) b d hb hd
  let m := pb.lift c (arrow const ≫ₛ p ≫ₛ v) (by rw [hc]; simp only [Category.assoc,pb.w])
  have m0 : arrow atZero ≫ₛ m = p := by
    apply pb.hom_ext
    · rw [Category.assoc,pb.lift_fst,hp]
    · rw [Category.assoc,pb.lift_snd,← Category.assoc,ev_zero,Category.id_comp]
  have m1 : arrow atOne ≫ₛ m = q := by
    apply pb.hom_ext
    · rw [Category.assoc,pb.lift_fst,hq]
    · rw [Category.assoc,pb.lift_snd,← Category.assoc,ev_one,Category.id_comp,ev]
  let k := genericPoint (Spec (.of K))
  have h := PreirreducibleSpace.isPreirreducible_univ (X:=↑(Spec (.of (PathRing K))))
  obtain ⟨w,_,ws,wt⟩ := h (m ⁻¹' s) (m ⁻¹' t) (hs.preimage m.continuous)
    (ht.preimage m.continuous)
    ⟨arrow atZero k,trivial,by change (arrow atZero ≫ₛ m) k ∈ s; rw [m0]; exact (px k).symm ▸ xs⟩
    ⟨arrow atOne k,trivial,by change (arrow atOne ≫ₛ m) k ∈ t; rw [m1]; exact (qy k).symm ▸ yt⟩
  exact ⟨m w,ws,wt⟩

end Curve

theorem geometric_ground : GeometricallyIntegral groundMap := by
  have := H4.Work.T10.Family.integral_ground
  constructor
  intro F _ f Z u v pb
  have : Smooth v := MorphismProperty.of_isPullback pb inferInstance
  have : Flat u := MorphismProperty.of_isPullback pb.flip inferInstance
  have := Hironaka.isReduced_of_smooth v
  have ne : Nonempty Z := by
    obtain ⟨z,_,_⟩ := Scheme.exists_preimage_of_isPullback pb (genericPoint ground)
      (genericPoint (Spec (.of F))) (Subsingleton.elim _ _)
    exact ⟨z⟩
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def]
    refine ⟨Set.univ_nonempty,?_⟩
    rintro s t hs ht ⟨x,_,hx⟩ ⟨y,_,hy⟩
    obtain ⟨x',gx,ex⟩ := Flat.generalizingMap u (genericPoint_specializes (u x))
    obtain ⟨y',gy,ey⟩ := Flat.generalizingMap u (genericPoint_specializes (u y))
    obtain ⟨w,hw⟩ := Curve.meet f u v pb s t hs ht x' y' ex ey (gx.mem_open hs hx) (gy.mem_open ht hy)
    exact ⟨w,trivial,hw⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

#print axioms geometric_ground
end H4.Generic.IncidenceChart.Gr
end
