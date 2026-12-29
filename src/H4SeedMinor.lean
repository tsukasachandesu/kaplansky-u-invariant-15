import H4SeedSpan

/-!
# 基底の先頭の列の小行列式

各点で可逆な行を選び、その小行列式で定まる開集合上で係数を復元する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Matrix Module
namespace H4.Generic.Cycles.Diagonal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {P X E Z Y : Scheme.{0}} {p : P ⟶ Spec (.of K₀)} {D : Planes p}
  {s : Stage X P} {i : I}

abbrev Rows (i : I) := Fin i.val → I

def block (s : Stage X P) (i : I) (r : Rows i) (q : E ⟶ X) :=
  (s.cols q).submatrix r (prior i)

theorem block_pull (s : Stage X P) (i : I) (r : Rows i) (q : E ⟶ X) (f : Z ⟶ E) :
    block s i r (f ≫ q) = f.appTop.hom.mapMatrix (block s i r q) := by
  simp only [block,Stage.cols,Scheme.Hom.comp_appTop]; rfl

theorem block_open (s : Stage X P) (i : I) (r : Rows i) (q : E ⟶ X) (f : Z ⟶ E) :
    Z.basicOpen (block s i r (f ≫ q)).det = f ⁻¹ᵁ E.basicOpen (block s i r q).det := by
  rw [block_pull,← RingHom.map_det,Scheme.Hom.preimage_basicOpen]
  rfl

/-- 各段での独立性だけを使う。通常の Gr の六列にも適用する。 -/
def FreshThrough (s : Stage X P) (n : ℕ) : Prop :=
  ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (k : I), k.val < n →
    ∀ z : Z, Fresh (s.cols f) k ((s.cols f).col k) z

theorem independent_prefix_of_fresh (h : FreshThrough s i.val) (q : E ⟶ X) (z : E) :
    LinearIndependent (E.residueField z)
      (((E.Γevaluation z).hom.mapMatrix (s.cols q)).col ∘ prior i) := by
  let v := ((E.Γevaluation z).hom.mapMatrix (s.cols q)).col
  have lin (n : ℕ) (hn : n ≤ i.val) :
      LinearIndepOn (E.residueField z) v {j : I | j.val < n} := by
    induction n with
    | zero => simp
    | succ n ih =>
      let k : I := ⟨n,by omega⟩
      have e : {j : I | j.val < n+1} = insert k (before k) := by
        ext l; simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,before,Fin.ext_iff,k]; omega
      rw [e]
      exact (ih (by omega)).insert (h q k hn z)
  let f : Fin i.val → before i := fun j => ⟨prior i j,j.isLt⟩
  exact (lin i.val le_rfl).linearIndependent.comp f
    (fun a b he => Fin.ext (congrArg (fun t : before i => t.val.val) he))

theorem independent_prefix (h : Good D s i.val) (q : E ⟶ X) (z : E) :
    LinearIndependent (E.residueField z)
      (((E.Γevaluation z).hom.mapMatrix (s.cols q)).col ∘ prior i) :=
  independent_prefix_of_fresh h.fresh q z

theorem block_cover_of_fresh (h : FreshThrough s i.val) (q : E ⟶ X) (z : E) :
    ∃ r : Rows i, z ∈ E.basicOpen (block s i r q).det := by
  let e := (E.Γevaluation z).hom
  let A := (e.mapMatrix (s.cols q)).submatrix id (prior i)
  have dim : finrank (E.residueField z)
      (Submodule.span (E.residueField z) (Set.range A.row)) = i.val := by
    have li : LinearIndependent (E.residueField z) A.col := independent_prefix_of_fresh h q z
    rw [← A.rank_eq_finrank_span_row,A.rank_eq_finrank_span_cols,finrank_span_eq_card li,
      Fintype.card_fin]
  have ex := Submodule.exists_fun_fin_finrank_span_eq (E.residueField z) (Set.range A.row)
  rw [dim] at ex
  obtain ⟨v,hv,-,hl⟩ := ex
  choose r hr using hv
  refine ⟨r,(E.evaluation_ne_zero_iff_mem_basicOpen z (show z ∈ (⊤ : E.Opens) from trivial) (block s i r q).det).mp ?_⟩
  change e _ ≠ 0
  rw [e.map_det]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
  have ee : (e.mapMatrix (block s i r q)).row = v := funext hr
  rwa [ee]

theorem block_cover (h : Good D s i.val) (q : E ⟶ X) (z : E) :
    ∃ r : Rows i, z ∈ E.basicOpen (block s i r q).det :=
  block_cover_of_fresh h.fresh q z

theorem block_unit (s : Stage X P) (i : I) (r : Rows i) (q : E ⟶ X) :
    IsUnit (block s i r ((E.basicOpen (block s i r q).det).ι ≫ q)).det := by
  let U := E.basicOpen (block s i r q).det
  apply U.toScheme.toRingedSpace.isUnit_of_isUnit_germ
  intro z hz
  apply (U.toScheme.mem_basicOpen _ z hz).mp
  rw [block_open]
  exact z.property

def solve (s : Stage X P) (i : I) (r : Rows i) (q : E ⟶ X) (v : I → Γ(E, ⊤)) :
    Fin i.val → Γ(E, ⊤) := (block s i r q)⁻¹ *ᵥ (v ∘ r)

theorem recover (q : E ⟶ X) (v : I → Γ(E, ⊤)) (r : Rows i)
    (u : IsUnit (block s i r q).det) (f : Z ⟶ E) (c : Fin i.val → Γ(Z, ⊤))
    (e : f.appTop.hom ∘ v = combination s i (f ≫ q) c) :
    f.appTop.hom ∘ solve s i r q v = c := by
  let a := block s i r q
  have t : (f.appTop.hom.mapMatrix a) *ᵥ c = f.appTop.hom ∘ (v ∘ r) := by
    funext l
    change (f.appTop.hom.mapMatrix a *ᵥ c) l = (f.appTop.hom ∘ v) (r l)
    unfold a
    rw [e,combination_apply,← block_pull]
    simp only [mulVec,dotProduct,block,submatrix_apply,Stage.cols]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have g : IsUnit (f.appTop.hom.mapMatrix a).det := by rw [← RingHom.map_det]; exact u.map _
  apply Matrix.mulVec_injective_of_isUnit ((f.appTop.hom.mapMatrix a).isUnit_iff_isUnit_det.mpr g)
  rw [t]
  have inv : a *ᵥ solve s i r q v = v ∘ r := by
    change a *ᵥ (a⁻¹ *ᵥ (v ∘ r)) = _
    rw [mulVec_mulVec,a.mul_nonsing_inv u,one_mulVec]
  exact funext fun l => (f.appTop.hom.map_mulVec a (solve s i r q v) l).symm.trans
    (congrArg f.appTop.hom (congrFun inv l))


/-- 線形結合の写像は、周囲のベクトル束が分離的なら閉埋め込み。 -/
theorem closed_combination_of_fresh (h : FreshThrough s i.val)
    (q : E ⟶ X) [IsSeparated q] (v : I → Γ(E, ⊤)) (b : Small i X ⟶ E)
    (hb : (b ≫ q) = (𝔸(Fin i.val; X) ↘ X))
    (hv : b.appTop.hom ∘ v =
      combination s i (𝔸(Fin i.val; X) ↘ X) (AffineSpace.coord X)) :
    IsClosedImmersion b := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro z
  obtain ⟨r,hr⟩ := block_cover_of_fresh h q z
  let U := E.basicOpen (block s i r q).det
  let V := b ⁻¹ᵁ U
  let f := b ∣_ U
  let proj := (𝔸(Fin i.val; X) ↘ X)
  let w := U.ι.appTop.hom ∘ v
  let k := AffineSpace.homOfVector (U.ι ≫ q) (solve s i r (U.ι ≫ q) w)
  have hk : (k ≫ proj) = (U.ι ≫ q) := AffineSpace.homOfVector_over _ _
  have eq : (f ≫ U.ι) = (V.ι ≫ b) := morphismRestrict_ι b U
  have base : (f ≫ U.ι ≫ q) = (V.ι ≫ proj) := by
    rw [← Category.assoc,eq,Category.assoc,hb]
  have point : f.appTop.hom ∘ w =
      combination s i (f ≫ U.ι ≫ q) (V.ι.appTop.hom ∘ AffineSpace.coord X) := by
    rw [base,combination_pull,← hv]
    change f.appTop.hom ∘ U.ι.appTop.hom ∘ v = _
    have pull := congrArg Scheme.Hom.appTop eq
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at pull
    exact congrArg (fun m => CommRingCat.Hom.hom m ∘ v) pull
  have section_eq : (f ≫ k) = V.ι := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc,hk,base]
    · intro l
      rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
      exact (congrArg f.appTop.hom (AffineSpace.homOfVector_appTop_coord _ _ l)).trans
        (congrFun (recover _ _ _ (block_unit s i r q) f _ point) l)
  have lands : Set.range k ⊆ Set.range V.ι := by
    have key : (k ≫ b) ⁻¹ᵁ U = ⊤ := by
      unfold U
      rw [← block_open,Category.assoc,hb,hk]
      exact Scheme.basicOpen_of_isUnit _ (block_unit s i r q)
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    exact (show t ∈ (k ≫ b) ⁻¹ᵁ U from by rw [key]; trivial)
  let l := IsOpenImmersion.lift V.ι k lands
  have hl : (l ≫ V.ι) = k := IsOpenImmersion.lift_fac _ _ _
  have se : (f ≫ l) = 𝟙 V.toScheme := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,hl,section_eq,Category.id_comp]
  have : IsSeparated (l ≫ V.ι ≫ proj) := by
    rw [← Category.assoc,hl,hk]; infer_instance
  have : IsSeparated l := IsSeparated.of_comp l (V.ι ≫ proj)
  have : IsClosedImmersion (f ≫ l) := by rw [se]; infer_instance
  exact ⟨U,hr,IsClosedImmersion.of_comp f l⟩

theorem closed_combination (h : Good D s i.val)
    (q : E ⟶ X) [IsSeparated q] (v : I → Γ(E, ⊤)) (b : Small i X ⟶ E)
    (hb : (b ≫ q) = (𝔸(Fin i.val; X) ↘ X))
    (hv : b.appTop.hom ∘ v =
      combination s i (𝔸(Fin i.val; X) ↘ X) (AffineSpace.coord X)) :
    IsClosedImmersion b :=
  closed_combination_of_fresh h.fresh q v b hb hv

theorem closed_inclusion (h : Good D s i.val) :
    IsClosedImmersion (VectorSpaceStep.inclusion s i) :=
  closed_combination h (𝔸(I; X) ↘ X) (AffineSpace.coord X) _
    (AffineSpace.homOfVector_over _ _) (funext fun l => AffineSpace.homOfVector_appTop_coord _ _ l)


/-- 六列までの部分束側でも、ベクトルを表現する束と部分加群への所属から
    係数空間の閉埋め込みを構成できる。 -/
theorem tautological (h : Good D s i.val) (hi : i.val < 6)
    (q : E ⟶ X) [IsSeparated q] (v : I → Γ(E, ⊤))
    (mem : ∀ {Z : Scheme.{0}} (a : Z ⟶ E),
      D.contains ((a ≫ q) ≫ s.π) (a.appTop.hom ∘ v))
    (sub : ∀ {Z : Scheme.{0}} (u : Z ⟶ P),
      ∃ N : Submodule Γ(Z, ⊤) (I → Γ(Z, ⊤)), ∀ w, D.contains u w ↔ w ∈ N)
    (vec : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (w : I → Γ(Z, ⊤)), D.contains (f ≫ s.π) w →
      ∃! a : Z ⟶ E, (a ≫ q) = f ∧ a.appTop.hom ∘ v = w) :
    Nonempty (VectorSpaceStep D s i q) := by
  let proj := (𝔸(Fin i.val; X) ↘ X)
  obtain ⟨N,hN⟩ := sub (proj ≫ s.π)
  have hm : D.contains (proj ≫ s.π) (combination s i proj (AffineSpace.coord X)) := by
    apply (hN _).mpr
    exact N.sum_mem fun l _ => N.smul_mem _ ((hN _).mp
      (h.mem proj (prior i l) l.isLt (lt_trans l.isLt hi)))
  obtain ⟨b,⟨hb,hv⟩,-⟩ := vec proj _ hm
  have := closed_combination h q v b hb hv
  exact ⟨{
    v := v
    mem := fun a _ => mem a
    vector := fun f w t => vec f w (t hi)
    b := b
    project := hb
    coeff := hv }⟩

/-- 後半九段は相対アフィン空間上に実現される。 -/
def completion (h : Good D s i.val) (hi : 6 ≤ i.val) :
    VectorSpaceStep D s i (𝔸(I; X) ↘ X) := by
  have := closed_inclusion h
  exact VectorSpaceStep.free D s i hi

#print axioms tautological
#print axioms completion


end H4.Generic.Cycles.Diagonal
end
