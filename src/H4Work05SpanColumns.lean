import H4Work05SpanPlane
import H4SeedMinor

/-! # 独立な六列が同じ平面に入ればその基底である -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {X Y Z : Scheme.{0}} {s : Diagonal.Stage X scheme}

/-- すべての局所グラフ上でその像に入る切断。 -/
def Contains (g : Y ⟶ scheme) (a : V → Γ(Y, ⊤)) : Prop :=
  ∀ {T : Scheme.{0}} (v : T ⟶ Y) (e : Gr.Index) (x : T ⟶ chart),
    (v ≫ g) = (x ≫ ι e) → ∃ u : U → Γ(T, ⊤), v.appTop.hom ∘ a = frame e x *ᵥ u

def sections (g : Y ⟶ scheme) : Submodule Γ(Y, ⊤) (V → Γ(Y, ⊤)) where
  carrier := {a | Contains g a}
  zero_mem' := by
    intro T v e x _
    exact ⟨0,by funext j; simp⟩
  add_mem' := by
    intro a b ha hb T v e x h
    obtain ⟨u,hu⟩ := ha v e x h
    obtain ⟨w,hw⟩ := hb v e x h
    refine ⟨u+w,?_⟩
    rw [Matrix.mulVec_add,← hu,← hw]
    funext j; exact map_add _ _ _
  smul_mem' := by
    intro c a ha T v e x h
    obtain ⟨u,hu⟩ := ha v e x h
    refine ⟨v.appTop.hom c • u,?_⟩
    rw [Matrix.mulVec_smul,← hu]
    funext j; exact map_mul _ _ _

def first (A : Diagonal.Mat Γ(Y, ⊤)) : Matrix V U Γ(Y, ⊤) := A.submatrix id (prior (6 : I))

theorem basis_mem {g : Y ⟶ scheme} {A : Diagonal.Mat Γ(Y, ⊤)} (h : IsBasis g (first A))
    (k : I) (hk : k.val < 6) : Contains g (A.col k) := by
  intro T v e x hx
  obtain ⟨r,_,hr⟩ := h v e x hx
  let j : U := ⟨k.val,hk⟩
  exact ⟨r.col j,congrArg (fun B : Matrix V U Γ(T, ⊤) => B.col j) hr⟩

theorem basis_fresh {g : Y ⟶ scheme} {A : Diagonal.Mat Γ(Y, ⊤)} (h : IsBasis g (first A))
    (k : I) (hk : k.val < 6) (z : Y) : Fresh A k (A.col k) z := by
  obtain ⟨u,⟨_,hu⟩,_⟩ := (frames g _).mp h
  have hr := (full_iff (u ≫ full.ι)).mp (by rintro _ ⟨y,rfl⟩; exact ⟨u y,rfl⟩) z
  rw [hu] at hr
  let B := (first A).map (Y.Γevaluation z).hom
  have hi : LinearIndependent (Y.residueField z) B.col := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← Matrix.rank_eq_finrank_span_cols]
    exact hr.symm
  let j : U := ⟨k.val,hk⟩
  intro hmem
  apply hi.notMem_span_image (show j ∉ {i : U | i.val < k.val} from lt_irrefl k.val)
  refine Submodule.span_mono (s:=((Y.Γevaluation z).hom.mapMatrix A).col '' before k) ?_ hmem
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨⟨l.val,lt_trans hl hk⟩,hl,rfl⟩

def Matches (s : Diagonal.Stage X scheme) (n : ℕ) (g : Y ⟶ scheme)
    (A : Diagonal.Mat Γ(Y, ⊤)) (f : Y ⟶ X) : Prop :=
  (f ≫ s.π) = g ∧ ∀ k : I, k.val < n → (s.cols f).col k = A.col k

/-- 六枠にまで延びている入力についてのみ持ち上げを要する。 -/
structure Prefix (s : Diagonal.Stage X scheme) (n : ℕ) : Prop where
  mem : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) (k : I), k.val < n →
    Contains (f ≫ s.π) ((s.cols f).col k)
  fresh : FreshThrough s n
  lift : ∀ {Y : Scheme.{0}} (g : Y ⟶ scheme) (A : Diagonal.Mat Γ(Y, ⊤)), IsBasis g (first A) →
    ∃! f : Y ⟶ X, Matches s n g A f

theorem Prefix.basis (h : Prefix s 6) (f : Y ⟶ X) :
    IsBasis (f ≫ s.π) (first (s.cols f)) := by
  intro T v e x he
  let B := s.cols (v ≫ f)
  have ha : (first (s.cols f)).map v.appTop.hom = first B := by
    simp only [B,first,Diagonal.Stage.cols,Scheme.Hom.comp_appTop]; rfl
  rw [ha]
  have col (j : U) : ∃ u : U → Γ(T, ⊤), (first B).col j = frame e x *ᵥ u :=
    h.mem f (prior (6 : I) j) j.isLt v e x he
  choose u hu using col
  let r := Matrix.of fun i j => u j i
  have hr : first B = frame e x * r := by
    ext i j
    exact congrFun (hu j) i
  refine ⟨r,?_,hr⟩
  apply T.toRingedSpace.isUnit_of_isUnit_germ
  intro z hz
  obtain ⟨d,hd⟩ := block_cover_of_fresh (i:=(6:I)) h.fresh (v ≫ f) z
  let p := (T.Γevaluation z).hom
  let M := (frame e x).submatrix d id
  have hb : block s (6:I) d (v ≫ f) = M * r := by
    change (first B).submatrix d id = M * r
    rw [hr,Matrix.submatrix_mul _ _ d id id Function.bijective_id,Matrix.submatrix_id_id]
  have hn := (T.evaluation_ne_zero_iff_mem_basicOpen z hz _).mpr hd
  rw [hb,det_mul,map_mul] at hn
  exact (T.mem_basicOpen r.det z hz).mp ((T.evaluation_ne_zero_iff_mem_basicOpen z hz _).mp
    (right_ne_zero_of_mul hn))

theorem Prefix.terminal (h : Prefix s 6) :
    ∃ e : X ≅ Stiefel, (e.hom ≫ plane) = s.π ∧ values (e.hom ≫ full.ι) = first s.G := by
  have hb : IsBasis ((𝟙 X) ≫ s.π) (first (s.cols (𝟙 X))) := h.basis (𝟙 X)
  rw [Category.id_comp,Diagonal.Stage.cols,Scheme.Hom.id_appTop] at hb
  obtain ⟨w,⟨hw,hc⟩,_⟩ := (frames s.π (first s.G)).mp hb
  have iso : IsIso w := by
    apply isIso_of_yoneda_map_bijective
    intro Y
    rw [Function.bijective_iff_existsUnique]
    intro v
    let A := values (v ≫ full.ι)
    let B : Diagonal.Mat Γ(Y, ⊤) := Matrix.of fun i j => if hj : j.val < 6 then A i ⟨j.val,hj⟩ else 0
    have eq (j : I) (hj : j.val < 6) : B.col j = A.col ⟨j.val,hj⟩ := by
      funext i; exact dif_pos hj
    have he : first B = A := by
      ext i j
      exact congrFun (eq (prior (6:I) j) j.isLt) i
    have basis : IsBasis (v ≫ plane) (first B) := by rw [he]; exact isBasis v
    have iff (f : Y ⟶ X) : (f ≫ w) = v ↔ Matches s 6 (v ≫ plane) B f := by
      have read : values ((f ≫ w) ≫ full.ι) = first (s.cols f) := by
        rw [Category.assoc,values_comp,hc]; rfl
      constructor
      · intro a
        rw [a] at read
        refine ⟨by rw [← a,Category.assoc,hw],fun k hk => ?_⟩
        rw [eq k hk]
        exact congrArg (fun C : Matrix V U Γ(Y, ⊤) => C.col ⟨k.val,hk⟩) read.symm
      · intro a
        apply (cancel_mono full.ι).mp
        apply values_ext
        rw [read]
        ext i j
        exact congrFun ((a.2 (prior (6:I) j) j.isLt).trans (eq _ j.isLt)) i
    exact (existsUnique_congr iff).mpr (h.lift _ _ basis)
  exact ⟨asIso w,hw,hc⟩

#print axioms Prefix.terminal
end H4.Work.T05
end
