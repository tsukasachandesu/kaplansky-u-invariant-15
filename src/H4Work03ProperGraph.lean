import H4Work03NormImage
import H4ProjectiveCharts

/-! # 射影直線の座標と有理関数のグラフの点

座標は標準開上でだけ指定する。開の外の値は使わない。
グラフの閉包を取る前に、グラフ上の一般点と剰余体を比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
namespace H4.Work.T03
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {k : Type} [Field k] {X Y S T W : Scheme.{0}}

def readAt (f : X ⟶ Y) (x : X) (v : ∀ y : Y, LocalRing y) : LocalRing x :=
  (f.stalkMap x).hom (v (f x))

theorem readAt_comp (i : S ⟶ X) (f : X ⟶ Y) (x : S) (v : ∀ y : Y, LocalRing y) :
    readAt (i ≫ f) x v = (i.stalkMap x).hom (readAt f (i x) v) := by
  unfold readAt
  rw [Scheme.Hom.stalkMap_comp]
  rfl

theorem coordinate_germ (j : X ⟶ Y) [IsOpenImmersion j] (a : Γ(X,⊤)) :
    ∃ v : ∀ y : Y, LocalRing y, ∀ c : X, readAt j c v = X.presheaf.germ ⊤ c trivial a := by
  classical
  let F (c : X) : LocalRing (j c) := inv (j.stalkMap c) (X.presheaf.germ ⊤ c trivial a)
  have aux (y : Y) : ∃ t : LocalRing y, ∀ (c : X) (h : j c = y), t = h ▸ F c := by
    by_cases e : ∃ c : X, j c = y
    · obtain ⟨c,rfl⟩ := e
      refine ⟨F c,?_⟩
      intro d h
      cases j.isOpenEmbedding.injective h
      rfl
    · exact ⟨0,fun c h => (e ⟨c,h⟩).elim⟩
  choose v hv using aux
  refine ⟨v,fun c => ?_⟩
  rw [readAt,hv _ c rfl]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id (j.stalkMap c))) _

theorem germ_chart (k : Type) [Field k] :
    ∃ v : ∀ y : projectiveSpace k 1, LocalRing y,
      ∀ {S : Scheme.{0}} (s : S ⟶ Spec (.of k)) (a : Γ(S,⊤)),
      ∃ b : S ⟶ projectiveSpace k 1, b ≫ projectiveMap k 1 = s ∧
        ∀ c : S, readAt b c v = S.presheaf.germ ⊤ c trivial a := by
  let j := Segre.chart k (0 : Fin (1+1))
  obtain ⟨v,hv⟩ := coordinate_germ j (Segre.coord (𝟙 _) 1)
  refine ⟨v,?_⟩
  intro S s a
  let t : Fin (1+1) → Γ(S,⊤) := ![1,a]
  let b := Segre.make (i := (0 : Fin (1+1))) s t rfl
  refine ⟨b ≫ j,by rw [Category.assoc]; exact Segre.make_base ..,fun c => ?_⟩
  rw [readAt_comp,hv]
  have he : b.appTop (Segre.coord (𝟙 _) 1) = a := by
    rw [← Segre.coord_comp,Category.comp_id,Segre.coord_make]
    rfl
  exact (b.germ_stalkMap_apply ⊤ c trivial _).trans
    (congrArg (S.presheaf.germ ⊤ c trivial).hom he)

theorem reflected (i : S ⟶ T) (c : S) (a b : LocalRing (i c))
    (h : (i.stalkMap c).hom a = (i.stalkMap c).hom b) :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b := by
  apply (i.residueFieldMap c).hom.injective
  have e (t : LocalRing (i c)) :
      (i.residueFieldMap c).hom (IsLocalRing.residue _ t) =
      (S.residue c).hom ((i.stalkMap c).hom t) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap i c)) t
  rw [e,e,h]

theorem graph_point (s : X ⟶ Spec (.of k)) (r : T ⟶ X) (g : T ⟶ projectiveSpace k 1)
    (sq : IsPullback r g s (projectiveMap k 1)) :
    ∃ v : ∀ y : projectiveSpace k 1, LocalRing y,
      ∀ (x : X) (u : ∀ t : X, LocalRing t), ∃ w : T,
        r w = x ∧ r.residueDegree w = 1 ∧
        IsLocalRing.residue _ (readAt r w u) = IsLocalRing.residue _ (readAt g w v) := by
  obtain ⟨v,hv⟩ := germ_chart k
  refine ⟨v,fun x u => ?_⟩
  obtain ⟨U,hx,a,ha⟩ := X.presheaf.exists_germ_eq (u x)
  change X.Opens at U
  let c : U.toScheme := ⟨x,hx⟩
  have l : ⊤ ≤ U.ι ⁻¹ᵁ U := fun t _ => t.property
  obtain ⟨b,hb,hc⟩ := hv (U.ι ≫ s) (U.ι.appLE U ⊤ l a)
  let i := sq.lift U.ι b hb.symm
  have er : i ≫ r = U.ι := sq.lift_fst ..
  have eg : i ≫ g = b := sq.lift_snd ..
  refine ⟨i c,by rw [← Scheme.Hom.comp_apply,er]; rfl,?_,?_⟩
  · change residueDegree r (i c) = 1
    apply Nat.eq_one_of_dvd_one
    refine ⟨residueDegree i c,?_⟩
    rw [← H4.Generic.Cycles.residueDegree_comp,er,residueDegree_one]
  · apply reflected i c
    rw [← readAt_comp,← readAt_comp,er,eg,hc]
    change U.ι.stalkMap c (u x) = _
    rw [← ha]
    exact (U.ι.germ_stalkMap_apply U c hx a).trans
      (U.toScheme.presheaf.germ_res_apply (homOfLE l) c trivial (U.ι.app U a)).symm

#print axioms graph_point
end H4.Work.T03
end
