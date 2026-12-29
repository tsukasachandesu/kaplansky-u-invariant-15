import H4A3LocalFrames
import H4Work05SpanChart
import H4FlagPlane
import H4TwoCommute

/-!
# 六平面の射影閉包と超平面束の局所自明化

開集合上の枠を一つ選ぶ。自由な七つの座標は先頭とグラフの六行であり、
残りの九行はその一次結合となる。任意の基底変換で同じ復元式を使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.Two.Six.Local
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
section

variable {T S : Scheme.{0}} (e : Gr.Index)

def index : Fin 7 → Fin 16 := Fin.cons 0 (fun j : U => (e (.inl j)).succ)

def pick (s : Family T 15) : Family T 6 := fun i => s (index e i)

def extend (x : T ⟶ Gr.chart) (s : Family T 6) : Family T 15 :=
  Fin.cons (s 0) (fun i : V => fun t =>
    ∑ j : U, T.presheaf.germ ⊤ t trivial (Gr.frame e x i j) * s j.succ t)

theorem pivot (x : T ⟶ Gr.chart) (v : U → Γ(T,⊤)) (j : U) :
    (Gr.frame e x *ᵥ v) (e (.inl j)) = v j := by
  change (Gr.rows e (Gr.frame e x) *ᵥ v) j = v j
  rw [Gr.rows_self, Matrix.one_mulVec]

theorem pick_extend (x : T ⟶ Gr.chart) (s : Family T 6) :
    pick e (extend e x s) = s := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    funext t
    have h (k : U) : Gr.frame e x (e (.inl j)) k = (1 : Matrix U U Γ(T,⊤)) j k :=
      congrArg (fun a : Matrix U U Γ(T,⊤) => a j k) (Gr.rows_self e x)
    simp [pick,index,extend,h,Matrix.one_apply]

theorem extend_spans (x : T ⟶ Gr.chart) {s : Family T 6} :
    Spans (extend e x s) ↔ Spans s := by
  constructor
  · intro h t
    obtain ⟨i,hi⟩ := h t
    cases i using Fin.cases with
    | zero => exact ⟨0,hi⟩
    | succ k =>
      rw [extend,Fin.cons_succ] at hi
      obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum hi
      exact ⟨j.succ,isUnit_of_mul_isUnit_right hj⟩
  · intro h t
    obtain ⟨i,hi⟩ := h t
    refine ⟨index e i,?_⟩
    change IsUnit (pick e (extend e x s) i t)
    rwa [pick_extend]

theorem extend_same (x : T ⟶ Gr.chart) {s v : Family T 6} (h : Same s v) :
    Same (extend e x s) (extend e x v) := by
  intro t
  obtain ⟨u,hu⟩ := h t
  refine ⟨u,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact hu 0
  | succ k =>
    simp only [extend,Fin.cons_succ,hu,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem pick_same {s v : Family T 15} (h : Same s v) : Same (pick e s) (pick e v) := by
  intro t
  obtain ⟨u,hu⟩ := h t
  exact ⟨u,fun i => hu (index e i)⟩

theorem extend_read (x : T ⟶ Gr.chart) (s : Family T 6) (g : S ⟶ T) :
    Homogeneous.read g (extend e x s) = extend e (g ≫ₘ x) (Homogeneous.read g s) := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ k =>
    simp only [Homogeneous.read,extend,Fin.cons_succ,Gr.frame_comp,Matrix.map_apply,map_sum,map_mul]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (· * _) (g.germ_stalkMap_apply ⊤ t trivial (Gr.frame e x k j))

theorem pick_read (s : Family T 15) (g : S ⟶ T) :
    Homogeneous.read g (pick e s) = pick e (Homogeneous.read g s) := rfl

/-- 係数は定数に限らず、基底上の任意の正則関数でよい。 -/
theorem combination {ι : Type} [Fintype ι] {L : Line T} (s : ι → Values T)
    (h : ∀ i, L.IsSection (s i)) (a : ι → Γ(T,⊤)) :
    L.IsSection (fun t => ∑ j, T.presheaf.germ ⊤ t trivial (a j) * s j t) := by
  intro t
  choose W ht v hv using fun j => h j t
  let D := ⨅ j, W j
  have mem : t ∈ D := by
    change t ∈ ((⨅ j, W j : T.Opens) : Set T)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr ht
  have le (j : ι) : D ≤ W j := iInf_le _ j
  refine ⟨D,mem,∑ j, T.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op (a j) *
    T.presheaf.map (homOfLE (le j)).op (v j),fun z hz => ?_⟩
  simp only [map_sum,map_mul,T.presheaf.germ_res_apply,hv,Finset.sum_mul,mul_assoc]

theorem extend_regular (x : T ⟶ Gr.chart) {L : Line T} {s : Family T 6}
    (h : ∀ i, L.IsSection (s i)) (i : Fin 16) : L.IsSection (extend e x s i) := by
  cases i using Fin.cases with
  | zero => exact h 0
  | succ j =>
    rw [extend,Fin.cons_succ]
    exact combination (fun k : U => s k.succ) (fun k => h _) (Gr.frame e x j)

theorem extend_row (x : T ⟶ Gr.chart) (w : Fin 7 → Γ(T,⊤)) :
    extend e x (row w) =
      row (Fin.cons (w 0) (Gr.frame e x *ᵥ (fun j : U => w j.succ))) := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ k =>
    simp only [extend,Fin.cons_succ,row,Matrix.mulVec,dotProduct,map_sum,map_mul]

#print axioms extend_read
#print axioms extend_regular
end

/- ## 六平面の射影閉包上での座標の復元。無限遠の点も含む。 -/
open H4.Work.T04.Hyperplane
open H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
section

attribute [local instance] MvPolynomial.gradedAlgebra
variable {T S : Scheme.{0}} (e : Gr.Index)

theorem contains_frame (x : T ⟶ Gr.chart) (v : U → Γ(T,⊤)) :
    Contains (x ≫ₘ Gr.ι e) (Gr.frame e x *ᵥ v) := by
  intro R f d y w
  rw [← Category.assoc] at w
  obtain ⟨r,_,hr⟩ := (Gr.same_of_eq w).symm
  refine ⟨r *ᵥ (f.appTop.hom ∘ v),?_⟩
  rw [Matrix.mulVec_mulVec,← hr,Gr.frame_comp]
  exact funext fun j => RingHom.map_mulVec _ _ _ j

theorem row_recovery (x : T ⟶ Gr.chart) (w : Fin 16 → Γ(T,⊤))
    (h : Contains (x ≫ₘ Gr.ι e) (fun j : V => w j.succ)) :
    extend e x (pick e (row w)) = row w := by
  obtain ⟨v,hv⟩ := h (𝟙 _) e x (Category.id_comp _)
  have vec : (fun j : V => w j.succ) = Gr.frame e x *ᵥ v := by
    simpa [Function.comp_def] using hv
  have roots : (fun j : U => w (index e j.succ)) = v := by
    funext j
    exact (congrFun vec (e (.inl j))).trans (pivot e x v j)
  change extend e x (row (w ∘ index e)) = row w
  rw [extend_row]
  apply congrArg row
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [Fin.cons_succ,Function.comp_apply,roots]
    exact congrFun vec.symm j

end

/-- 普遍部分束を引き戻す正方形。通常の Gr、一般ファイバー、旗の六段で共通。 -/
structure Plane (K : Type) [Field K] where
  X : Scheme.{0}
  Y : Scheme.{0}
  field : Y ⟶ Spec (.of K)
  ground : Y ⟶ Gr.scheme
  π : X ⟶ Y
  vector : X ⟶ Taut.total
  square : IsPullback π vector ground Taut.bundle
  noeth : AlgebraicGeometry.IsNoetherian X
  reduced : AlgebraicGeometry.IsReduced X

namespace Plane
attribute [local instance] Plane.noeth Plane.reduced MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] (z : Plane K) {T S : Scheme.{0}}

abbrev pointAt := intoAffine z.π z.vector ≫ₘ Box.point z.field
abbrev second := pullback.snd z.field (projectiveMap K 15)
abbrev embed := intoAffine z.π z.vector ≫ₘ Box.affine z.field
abbrev closure := (embed z).image
abbrev affine := (embed z).toImage
abbrev projective := (embed z).imageι ≫ₘ Box.base z.field
abbrev homogeneous := (embed z).imageι ≫ₘ second z
abbrev O1 := H4.Work.T04.Hyperplane.bundle (homogeneous z)

theorem embed_fst : (embed z ≫ₘ Box.base z.field) = z.π := by
  rw [embed,Category.assoc,Box.affine_base]
  exact vector_base ..

theorem embed_snd : (embed z ≫ₘ second z) = pointAt z ≫ₘ Box.ι K := by
  rw [embed,Box.affine,Category.assoc,Category.assoc,second,Box.patch,pullback.lift_snd,
    Box.right,Box.tab,pullback.lift_snd_assoc,pointAt,Category.assoc]

theorem point_coord (m : V) : Segre.coord (m:=15) (i:=0) (k:=K) (pointAt z) m.succ =
    Taut.read z.vector m := by
  rw [pointAt,Segre.coord_comp,Box.point,Segre.coord_make,Box.vec,Fin.cons_succ]
  exact congrFun (vector_coord _ _) m

theorem point_base : (pointAt z ≫ₘ Box.ι K ≫ₘ projectiveMap K 15) = z.π ≫ₘ z.field := by
  rw [← Category.assoc,← embed_snd,Category.assoc,second,← pullback.condition,
    ← Category.assoc,← Box.base,embed_fst]

abbrev incl (K : Type) [Field K] (j : Fin 16) := Segre.chart (m:=15) K j
abbrev here {j : Fin 16} (u : T ⟶ Spec (.of (Segre.RingAt (m:=15) K j))) :=
  Segre.coord (m:=15) (k:=K) (i:=j) u

theorem point_read (u : T ⟶ z.X) (m : V) :
    here (j:=0) (u ≫ₘ pointAt z) m.succ = Taut.read (u ≫ₘ z.vector) m := by
  rw [here,Segre.coord_comp,point_coord,Taut.read_comp]
  rfl

theorem proj_ext {u v : T ⟶ closure z} (h : u ≫ₘ projective z = v ≫ₘ projective z)
    (e : u ≫ₘ homogeneous z = v ≫ₘ homogeneous z) : u = v := by
  apply (cancel_mono (embed z).imageι).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]; exact h
  · rw [Category.assoc,Category.assoc]; exact e

theorem proj_base : homogeneous z ≫ₘ projectiveMap K 15 = projective z ≫ₘ z.field := by
  rw [homogeneous,projective,Category.assoc,Category.assoc,second,pullback.condition]

theorem chart_vector {j : Fin 16} (p : T ⟶ closure z) [IsOpenImmersion p]
    (u : T ⟶ Spec (.of (Segre.RingAt (m:=15) K j))) (e : u ≫ₘ incl K j = p ≫ₘ homogeneous z) :
    Contains (p ≫ₘ projective z ≫ₘ z.ground) (fun m : V => here (j:=j) u m.succ) := by
  have := image_dense (embed z)
  have := IsSchemeTheoreticallyDominant.isReduced (affine z)
  have := isReduced_of_isOpenImmersion p
  let a := pullback.fst p (affine z)
  let b := pullback.snd p (affine z)
  have ab : a ≫ₘ p = b ≫ₘ affine z := pullback.condition
  apply Chart.contains_dense _ _ a
  have h : (a ≫ₘ u) ≫ₘ incl K j = (b ≫ₘ pointAt z) ≫ₘ incl K 0 := by
    have h0 : affine z ≫ₘ homogeneous z = pointAt z ≫ₘ incl K 0 := by
      rw [affine,homogeneous,← Category.assoc,Scheme.Hom.toImage_imageι]
      exact embed_snd z
    rw [Category.assoc,e,← Category.assoc,ab,Category.assoc,h0,Category.assoc b (pointAt z)]
  have eq : a.appTop.hom ∘ (fun m : V => here (j:=j) u m.succ) =
      here (j:=j) (a ≫ₘ u) 0 • Taut.read (b ≫ₘ z.vector) := by
    funext m
    change a.appTop (here u m.succ) = here (j:=j) (a ≫ₘ u) 0 * Taut.read (b ≫ₘ z.vector) m
    rw [here,← Segre.coord_comp,← point_read]
    exact Segre.transition (m:=15) (k:=K) (i:=j) (j:=0) _ _ h m.succ
  rw [eq,← Category.assoc,ab,Category.assoc,← Category.assoc (affine z)]
  have base : affine z ≫ₘ projective z = z.π := by
    rw [affine,projective,← Category.assoc,Scheme.Hom.toImage_imageι,embed_fst]
  rw [base,z.square.w,← Category.assoc]
  change _ ∈ sections ((b ≫ₘ z.vector) ≫ₘ Taut.bundle)
  exact (sections _).smul_mem _ (Taut.mem _)

theorem vec_lift (b : T ⟶ z.Y) (v : V → Γ(T, ⊤)) (hv : Contains (b ≫ₘ z.ground) v) :
    ∃ u : T ⟶ z.X, u ≫ₘ z.π = b ∧ Taut.read (u ≫ₘ z.vector) = v := by
  obtain ⟨t,⟨ht,et⟩,_⟩ := Taut.represents _ _ hv
  let u := z.square.lift b t ht.symm
  have e : (u ≫ₘ z.vector) = t := z.square.lift_snd ..
  exact ⟨u,z.square.lift_fst ..,by rw [e,et]⟩

#print axioms chart_vector
section
variable (e : Gr.Index)

theorem recover (p : T ⟶ closure z) [IsOpenImmersion p]
    (x : T ⟶ Gr.chart) (base : p ≫ₘ projective z ≫ₘ z.ground = x ≫ₘ Gr.ι e) :
    Same (extend e x (pick e (std (p ≫ₘ homogeneous z)))) (std (p ≫ₘ homogeneous z)) := by
  let f := p ≫ₘ homogeneous z
  let W (j : Fin 16) := patch f j
  let 𝒰 := T.openCoverOfIsOpenCover W (by
    apply top_unique
    exact fun t _ => TopologicalSpace.Opens.mem_iSup.mpr (exists_chart f t))
  apply Same.localize 𝒰
  intro j
  let b := (W j).ι
  let u := H4.Work.T04.Hyperplane.lift f (show W j ≤ patch f j from le_rfl)
  have hu : u ≫ₘ incl K j = b ≫ₘ f := lift_chart ..
  have he : u ≫ₘ incl K j = (b ≫ₘ p) ≫ₘ homogeneous z := by rw [hu,Category.assoc]
  have hv : Contains ((b ≫ₘ p) ≫ₘ projective z ≫ₘ z.ground) (fun m : V => here (j:=j) u m.succ) :=
    chart_vector z (b ≫ₘ p) u he
  rw [Category.assoc,base,← Category.assoc] at hv
  have h := row_recovery e (b ≫ₘ x) (here (j:=j) u) hv
  change Same (Homogeneous.read b (extend e x (pick e (std f)))) (Homogeneous.read b (std f))
  rw [extend_read,pick_read,std_read,← hu]
  have a := chart_row (k:=K) (n:=15) (j:=j) u
  have w := extend_same e (b ≫ₘ x) (pick_same e a)
  rw [h] at w
  exact w.trans a.symm

theorem dense_lift (f : T ⟶ z.Y) (g : T ⟶ projectiveSpace K 15)
    (hg : g ≫ₘ projectiveMap K 15 = f ≫ₘ z.field)
    (j : S ⟶ T) [IsSchemeTheoreticallyDominant j] (v : S ⟶ z.X)
    (hv : v ≫ₘ z.π = j ≫ₘ f)
    (h : v ≫ₘ pointAt z ≫ₘ incl K 0 = j ≫ₘ g) :
    ∃ t : T ⟶ closure z, t ≫ₘ projective z = f ∧ t ≫ₘ homogeneous z = g := by
  let m := pullback.lift f g hg.symm
  have em : j ≫ₘ m = v ≫ₘ embed z := by
    apply pullback.hom_ext
    · change (j ≫ₘ m) ≫ₘ Box.base _ = (v ≫ₘ embed z) ≫ₘ Box.base _
      rw [Category.assoc,Category.assoc v,embed_fst,hv]
      exact congrArg (j ≫ₘ ·) (pullback.lift_fst ..)
    · change (j ≫ₘ m) ≫ₘ second z = (v ≫ₘ embed z) ≫ₘ second z
      rw [Category.assoc,Category.assoc v,embed_snd,h]
      exact congrArg (j ≫ₘ ·) (pullback.lift_snd ..)
  have le : (embed z).imageι.ker ≤ m.ker := by
    have eq : (j ≫ₘ m).ker = m.ker := by
      rw [Scheme.Hom.ker_comp,j.ker_eq_bot,Scheme.IdealSheafData.map_bot]
    rw [← eq,em,show (embed z).imageι.ker = (embed z).ker from Scheme.IdealSheafData.ker_subschemeι _]
    exact Scheme.Hom.le_ker_comp _ _
  let t := IsClosedImmersion.lift (embed z).imageι m le
  have et : t ≫ₘ (embed z).imageι = m := IsClosedImmersion.lift_fac ..
  exact ⟨t,by rw [projective,← Category.assoc,et]; exact pullback.lift_fst ..,
    by rw [homogeneous,← Category.assoc,et]; exact pullback.lift_snd ..⟩

#print axioms recover
#print axioms dense_lift
end

/-
## 七つの標準座標から六平面の射影閉包への射を構成

先頭座標が単元である標準開では、グラフの六係数をベクトル束の点として
読み取れる。その開のスキーム論的稠密性を平坦な基底変換で保ち、
線形写像全体が閉包を経由することを示す。
-/
section

attribute [local instance] MvPolynomial.gradedAlgebra
variable (e : Gr.Index)

abbrev zeroChart (K : Type) [Field K] : Spec (.of (Segre.RingAt (m:=6) K 0)) ⟶ projectiveSpace K 6 := Segre.chart (m:=6) K 0

theorem zero_dense (K : Type) [Field K] : IsSchemeTheoreticallyDominant (zeroChart K) := by
  let k := Segre.make (i:=(0 : Fin 7)) (m:=6) (𝟙 (Spec (.of K))) (fun _ => 1) rfl
  have : Nonempty (Spec (.of (Segre.RingAt (m:=6) K 0))) := ⟨k (genericPoint _)⟩
  have : IsDominant (zeroChart K) :=
    ⟨(zeroChart K).isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant _

theorem make_on_open (x : T ⟶ Gr.chart) (f : T ⟶ z.Y)
    (base : f ≫ₘ z.ground = x ≫ₘ Gr.ι e)
    (b : T ⟶ projectiveSpace K 6) [Flat b]
    (g : T ⟶ projectiveSpace K 15)
    (hg : g ≫ₘ projectiveMap K 15 = f ≫ₘ z.field)
    (w : Same (extend e x (std b)) (std g)) :
    ∃ t : T ⟶ closure z, t ≫ₘ projective z = f ∧ t ≫ₘ homogeneous z = g := by
  let j := pullback.fst b (zeroChart K)
  let k := pullback.snd b (zeroChart K)
  have jk : j ≫ₘ b = k ≫ₘ (zeroChart K) := pullback.condition
  have := zero_dense K
  have : IsSchemeTheoreticallyDominant j := by unfold j; infer_instance
  let c := Segre.coord (m:=6) (k:=K) (i:=0) k
  let y := j ≫ₘ x
  let d := Gr.frame e y *ᵥ (fun m : U => c m.succ)
  have hd : Contains ((j ≫ₘ f) ≫ₘ z.ground) d := by
    rw [Category.assoc,base,← Category.assoc]
    exact contains_frame e y _
  obtain ⟨v,hv,ev⟩ := vec_lift z (j ≫ₘ f) d hd
  apply dense_lift z f g hg j v hv
  apply hom_ext
  · rw [Category.assoc j g,hg,Category.assoc v,Category.assoc (pointAt z) (incl K 0)]
    have ep : pointAt z ≫ₘ incl K 0 ≫ₘ projectiveMap K 15 =
        z.π ≫ₘ z.field := point_base z
    rw [ep,← Category.assoc,hv,Category.assoc]
  have ww := w.base j
  rw [extend_read,std_read,std_read,jk] at ww
  have a := extend_same e y (chart_row (k:=K) (n:=6) (j:=0) k)
  change Same _ (extend e y (row c)) at a
  rw [extend_row] at a
  have eq : Fin.cons (c 0) d = here (j:=0) (v ≫ₘ pointAt z) := by
    funext m
    cases m using Fin.cases with
    | zero => exact (Segre.coord_self k).trans (Segre.coord_self (v ≫ₘ pointAt z)).symm
    | succ m =>
      rw [Fin.cons_succ,point_read,ev]
  rw [← Category.assoc]
  refine (chart_row (k:=K) (n:=15) (j:=0) (v ≫ₘ pointAt z)).trans ?_
  change Same (row (here (j:=0) (v ≫ₘ pointAt z))) _
  rw [← eq]
  exact a.symm.trans ww

theorem make (u : T ⟶ z.Y) (x : T ⟶ Gr.chart)
    (base : u ≫ₘ z.ground = x ≫ₘ Gr.ι e) :
    let b := pullback.fst (projectiveMap K 6) (u ≫ₘ z.field)
    let d := pullback.snd (projectiveMap K 6) (u ≫ₘ z.field)
    ∃ t : pullback (projectiveMap K 6) (u ≫ₘ z.field) ⟶ closure z,
      t ≫ₘ projective z = d ≫ₘ u ∧
      Same (extend e (d ≫ₘ x) (std b)) (std (t ≫ₘ homogeneous z)) := by
  intro b d
  let f := d ≫ₘ u
  have h := extend_regular e (d ≫ₘ x) (std_regular b)
  have gen := (extend_spans e (d ≫ₘ x)).mpr (std_spans b)
  obtain ⟨g,⟨hg,w⟩,_⟩ := classify (f ≫ₘ z.field) h gen
  have hf : f ≫ₘ z.ground = (d ≫ₘ x) ≫ₘ Gr.ι e := by
    rw [Category.assoc,base,Category.assoc]
  have : Flat b := by unfold b; infer_instance
  obtain ⟨t,ht,et⟩ := make_on_open z e (d ≫ₘ x) f hf b g hg w
  exact ⟨t,ht,by rw [et]; exact w⟩

#print axioms zero_dense
#print axioms make
end

/- ## 各段の局所座標と一般ファイバーへの適用 -/
attribute [local instance] MvPolynomial.gradedAlgebra
variable (e : Gr.Index)

/-- 無限遠への制限でも使えるように、七つの座標を特定しておく。 -/
theorem frame_coordinates (u : T ⟶ z.Y) [IsOpenImmersion u]
    (x : T ⟶ Gr.chart) (base : u ≫ₘ z.ground = x ≫ₘ Gr.ι e) :
    let p := pullback.fst (projective z) u
    let q := pullback.snd (projective z) u
    let L := (Work.T04.asLine (O1 z)).pull p
    let s := pick e (std (p ≫ₘ homogeneous z))
    (∀ i, L.IsSection (s i)) ∧ Spans s ∧ Represents q s := by
  let p := pullback.fst (projective z) u
  let q := pullback.snd (projective z) u
  have eq : p ≫ₘ projective z = q ≫ₘ u := pullback.condition
  let g := p ≫ₘ homogeneous z
  let s := pick e (std g)
  have recov : Same (extend e (q ≫ₘ x) s) (std g) :=
    recover z e p (q ≫ₘ x) (by rw [← Category.assoc,eq,Category.assoc,base,Category.assoc])
  refine ⟨?_,?_,?_⟩
  · intro j
    have h := section_read (std_regular (homogeneous z) (index e j)) p
    change (Work.T04.asLine (O1 z) |>.pull p).IsSection (Homogeneous.read p (std (homogeneous z)) (index e j)) at h
    rw [std_read] at h
    exact h
  · apply (extend_spans e (q ≫ₘ x)).mp
    intro t
    obtain ⟨j,hj⟩ := std_spans g t
    exact ⟨j,(recov.unit j t).mpr hj⟩
  intro R f L v sec gen
  let w := u ≫ₘ z.field
  let b := pullback.fst (projectiveMap K 6) w
  let d := pullback.snd (projectiveMap K 6) w
  obtain ⟨t,ht,ct⟩ := make z e u x base
  obtain ⟨l,⟨hl,cl⟩,_⟩ := classify (f ≫ₘ w) sec gen
  let j := pullback.lift l f hl
  have jb : j ≫ₘ b = l := pullback.lift_fst ..
  have jd : j ≫ₘ d = f := pullback.lift_snd ..
  have ef : (j ≫ₘ t) ≫ₘ projective z = f ≫ₘ u := by
    rw [Category.assoc,ht,← Category.assoc]
    exact congrArg (· ≫ₘ u) jd
  let m := pullback.lift (j ≫ₘ t) f ef
  have mp : m ≫ₘ p = j ≫ₘ t := pullback.lift_fst ..
  have mq : m ≫ₘ q = f := pullback.lift_snd ..
  have cm : Same v (Homogeneous.read m s) := by
    have h := pick_same e ct
    rw [pick_extend] at h
    have hj := h.base j
    change Same (Homogeneous.read j (std b)) _ at hj
    rw [std_read,jb,pick_read,std_read] at hj
    change Same v (Homogeneous.read m (pick e (std (p ≫ₘ homogeneous z))))
    rw [pick_read,std_read,← Category.assoc,mp,Category.assoc]
    exact cl.trans hj
  refine ⟨m,⟨mq,cm⟩,?_⟩
  rintro n ⟨hn,cn⟩
  refine pullback.hom_ext ?_ (hn.trans mq.symm)
  have sameBase : (n ≫ₘ p) ≫ₘ projective z = (m ≫ₘ p) ≫ₘ projective z := by
    rw [Category.assoc,Category.assoc,eq,← Category.assoc,← Category.assoc,hn,mq]
  apply proj_ext z sameBase
  apply hom_ext
  · rw [Category.assoc (n ≫ₘ p),Category.assoc (m ≫ₘ p),proj_base,
      ← Category.assoc (n ≫ₘ p),sameBase,Category.assoc (m ≫ₘ p)]
  have a := recov.base n
  have c := recov.base m
  rw [extend_read,std_read,← Category.assoc,hn] at a
  rw [extend_read,std_read,← Category.assoc,mq] at c
  rw [Category.assoc,Category.assoc]
  exact a.symm.trans ((extend_same e (f ≫ₘ x) (cn.symm.trans cm)).trans c)

theorem in_frame (u : T ⟶ z.Y) [IsOpenImmersion u]
    (x : T ⟶ Gr.chart) (base : u ≫ₘ z.ground = x ≫ₘ Gr.ι e) :
    InFrame (pullback.snd (projective z) u)
      ((Work.T04.asLine (O1 z)).pull (pullback.fst (projective z) u)) 6 :=
  ⟨_,frame_coordinates z e u x base⟩

theorem charts :
    Fiber.Charts (z.field) (projective z) (Work.T06.frames (Work.T04.asLine (O1 z))) 6 := by
  apply Homogeneous.charts _ _ _ (Gr.cover.pullback₁ (z.ground))
  intro (j : Gr.cover.I₀)
  let b := pullback.snd (z.ground) (Gr.cover.f j)
  let a := pullback.fst (z.ground) (Gr.cover.f j)
  apply in_frame z (Gr.perm j) a (b ≫ₘ Gr.part j)
  rw [Category.assoc]
  exact pullback.condition

end Plane

variable {i : I} {a : Level i.val} (z : StageOver a)

abbrev atStage (hi : i.val < 6) : Plane Chart.F where
  X := totalSpace i z
  Y := z.Y
  field := field i z
  ground := Chart.ground z
  π := q i z
  vector := vector z
  square := squares z
  noeth := inferInstance
  reduced := by
    have := (rankTotal z hi).integral
    have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
    infer_instance

theorem charts (hi : i.val < 6) :
    Fiber.Charts (field i z) (projective z) (Work.T06.frames (Work.T04.asLine (O1 z))) 6 :=
  Plane.charts (atStage z hi)

end H4.Stacks433.Two.Six.Local

namespace H4.Stacks433.Two.Six
open H4.Work.T05.OnFiber.Compactification

theorem charts : Fiber.Charts Gr.scalar space.f (Work.T06.frames line) 6 :=
  Local.charts (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)

#print axioms Local.charts
#print axioms charts
end H4.Stacks433.Two.Six
end
