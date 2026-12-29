import H4OG

/-! 等方旗 Q ← Fl(1,r;q) → OGr(r,q) と点に対応する Schubert 条件。 -/
noncomputable section
open Module QuadraticMap Projectivization
namespace H4.Orthogonal
variable {k : Type} [Field k] {n r : ℕ} {q : Form k n}

namespace Incidence

private theorem same {a b : Incidence q r} (h : a.x.val = b.x.val) (g : a.W = b.W) : a = b := by
  have e : a.x = b.x := Subtype.ext h
  cases a; cases b; cases e; cases g; rfl

/-- 右射影のファイバー。-/
def overPlane (W : OGr q r) : {a : Incidence q r // a.W = W} ≃ Projectivization k W.U where
  toFun a := mk'' (a.val.x.val.submodule.comap W.U.subtype) (by
    have h : a.val.x.val.submodule ≤ W.U := a.val.le.trans (congrArg OGr.U a.property).le
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr h,
      finrank_submodule])
  invFun x := by
    let P := x.submodule.map W.U.subtype
    let p := mk'' P ((Submodule.finrank_map_subtype_eq _ _).trans x.finrank_submodule)
    have le : p.submodule ≤ W.U := by
      unfold p
      rw [submodule_mk'']
      exact Submodule.map_subtype_le _ _
    exact ⟨⟨⟨p, fun y hy => W.iso y (le hy)⟩, W, le⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨x,U,h⟩,rfl⟩
    apply Subtype.ext
    apply same
    case g => rfl
    apply submodule_injective
    dsimp only
    rw [submodule_mk'',submodule_mk'',Submodule.map_comap_subtype,inf_eq_right.mpr h]
  right_inv x := by
    apply submodule_injective
    dsimp only
    rw [submodule_mk'',submodule_mk'',Submodule.comap_map_eq_of_injective W.U.subtype_injective]

/-- 左射影のファイバーを V 上へ写すと、重複なしで点を含む部分空間が得られる。 -/
def overPoint (p : QuadricPoints q) :
    {a : Incidence q r // a.x = p} ≃ {W : OGr q r // p.val.submodule ≤ W.U} where
  toFun a := ⟨a.val.W, (congrArg (fun x : QuadricPoints q => x.val.submodule) a.property).ge.trans a.val.le⟩
  invFun W := ⟨⟨p,W.val,W.property⟩,rfl⟩
  left_inv := by rintro ⟨⟨x,W,h⟩,rfl⟩; rfl
  right_inv _ := rfl

/-- 拡大体の座標とテンソル積の座標で入射条件は一致する。 -/
theorem overExtension [NeZero (2 : k)] (L : Type) [Field L] [Algebra k L]
    (hn : 1 ≤ n) (hr : r ≤ n) (p : QuadricPoints (OG.extendForm q L))
    (W : OGr (OG.extendForm q L) r) :
    ((OG.extensionEquiv q L hn) (asLine p)).val.toSubmodule ≤
      ((OG.extensionEquiv q L hr) W).val.toSubmodule ↔ p.val.submodule ≤ W.U :=
  OG.extensionEquiv_le_iff q L hn hr (asLine p) W

/-- 二点の入射条件の積集合。 -/
theorem two_points (p t : QuadricPoints q) :
    {W : OGr q r | p.val.submodule ≤ W.U} ∩ {W | t.val.submodule ≤ W.U} =
      {W | p.val.submodule ⊔ t.val.submodule ≤ W.U} :=
  by ext W; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sup_le_iff]

theorem orthogonal (W : OGr q r) {x y} (hx : x ∈ W.U) (hy : y ∈ W.U) :
    q.polarBilin x y = 0 := by
  change q (x+y) - q x - q y = 0
  rw [W.iso _ (W.U.add_mem hx hy), W.iso _ hx, W.iso _ hy, sub_zero, sub_zero]

theorem disjoint_of_nonorthogonal (p t : QuadricPoints q)
    (h : q.polarBilin p.val.rep t.val.rep ≠ 0) :
    Disjoint {W : OGr q r | p.val.submodule ≤ W.U} {W | t.val.submodule ≤ W.U} := by
  apply Set.disjoint_left.mpr
  intro W hp ht
  apply h
  exact orthogonal W (hp (by rw [submodule_eq]; exact Submodule.mem_span_singleton_self _))
    (ht (by rw [submodule_eq]; exact Submodule.mem_span_singleton_self _))

/-- B は p と直交しない等方 r+1 平面。p を含む条件と
    dim(W ∩ B) ≥ r という補完 Schubert 条件の交点は p + (B ∩ pᗮ)。 -/
theorem opposite (p : QuadricPoints q) (B : OGr q (r+1))
    (h : ¬ B.U ≤ LinearMap.ker (q.polarBilin p.val.rep)) :
    ∃! W : OGr q (r+1), p.val.submodule ≤ W.U ∧ r ≤ finrank k (W.U ⊓ B.U : Submodule k _) := by
  let f := q.polarBilin p.val.rep
  let A := B.U ⊓ LinearMap.ker f
  have dA : finrank k A = r := by
    have he := (f.domRestrict B.U).finrank_range_add_finrank_ker
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq B.U,
      Submodule.map_comap_subtype, B.dim] at he
    have lo := Submodule.finrank_mono (show (f.domRestrict B.U).range ≤ ⊤ from le_top)
    rw [finrank_top, finrank_self] at lo
    have hi := Submodule.finrank_lt_finrank_of_lt
      (show A < B.U from lt_of_le_not_ge inf_le_left (fun he => h (he.trans inf_le_right)))
    rw [B.dim] at hi
    change _ + finrank k A = _ at he
    omega
  have he : p.val.rep ∈ p.val.submodule := by
    rw [submodule_eq]; exact Submodule.mem_span_singleton_self _
  have dis : p.val.submodule ⊓ A = ⊥ := by
    by_contra hne
    have lt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
    rw [finrank_bot] at lt
    have le := Submodule.eq_of_le_of_finrank_le (show p.val.submodule ⊓ A ≤ p.val.submodule from
      inf_le_left) (by rw [finrank_submodule]; omega)
    have hb : p.val.rep ∈ B.U := (show p.val.submodule ≤ B.U from
      le.ge.trans (inf_le_right.trans inf_le_left)) he
    exact h fun _ hy => orthogonal B hb hy
  let U := p.val.submodule ⊔ A
  have dU : finrank k U = r+1 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq p.val.submodule A
    rw [dis,finrank_bot,finrank_submodule,dA,add_zero,add_comm] at e
    exact e
  have iso : ∀ z ∈ U, q z = 0 := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    have e : q.polarBilin x y = 0 := by
      rw [submodule_eq] at hx
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, LinearMap.smul_apply, show q.polarBilin p.val.rep y = 0 from hy.2, smul_zero]
    change q (x+y) - q x - q y = 0 at e
    rwa [p.property _ hx, B.iso _ hy.1,sub_zero,sub_zero] at e
  refine ⟨⟨U,dU,iso⟩, ⟨le_sup_left, dA.ge.trans (Submodule.finrank_mono
    (le_inf le_sup_right inf_le_left))⟩, ?_⟩
  rintro W ⟨hp,hd⟩
  have eq := Submodule.eq_of_le_of_finrank_le (show W.U ⊓ B.U ≤ A from
    le_inf inf_le_right (fun x hx => orthogonal W (hp he) hx.1)) (dA.le.trans hd)
  have le : U ≤ W.U := sup_le hp (eq.ge.trans inf_le_left)
  exact OGr.quotient_injective (Grassmannian.ext
    (Submodule.eq_of_le_of_finrank_le le (W.dim.le.trans dU.ge)).symm)

end Incidence
end H4.Orthogonal
#print axioms H4.Orthogonal.Incidence.overPlane
#print axioms H4.Orthogonal.Incidence.overPoint
#print axioms H4.Orthogonal.Incidence.overExtension
#print axioms H4.Orthogonal.Incidence.opposite
end
