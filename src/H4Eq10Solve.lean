import H4Eq10Graph

/-! # ピボット座標が 1 のとき残りの方程式の値を自由に指定する -/
noncomputable section
open Kap15 H4.Stacks433.TowerDelta
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
variable {k R S : Type} [Field k] [CommRing R] [CommRing S]

def keep (j : Fin 4) : Short → Axis :=
  Sum.elim az (fun l => ay (j.succAbove l))

def short (d : Fin 8 → R) (a : Axis → R) (t : Param → R) (j : Fin 4) :=
  move d a t ∘ keep j

/-- 第 j 行と第 j 列の非対角部分以外を固定する。 -/
def Fixed {A : Type} (j : Fin 4) (s t : Param → A) : Prop :=
  (∀ i, i ≠ j → mAt s i = mAt t i) ∧
  ∀ i l, ¬ (l = j ∧ i ≠ j) → bAt s i l = bAt t i l

theorem solve (d : Fin 8 → R) (a : Axis → R) (t : Param → R)
    (j : Fin 4) (hj : a (ax j) = 1) (w : Short → R) (c : Fin 3 → R) :
    ∃ s : Param → R, Fixed j s t ∧ cAt s = c ∧ short d a s j = w := by
  let x := a ∘ ax
  let z := fun l => a (az l) - w (.inl l)
  let m := Graph.row (mAt t) x j z
  let v := Fin.insertNth (α:=fun _ => R) j 0
    (fun l => a (ay (j.succAbove l)) + corr d m (w ∘ Sum.inl) (j.succAbove l) - w (.inr l))
  let b := Graph.col d (mAt t) (bAt t) x j z v
  let s := params m b c
  have ew (l : Fin 8) : wAt a s l = w (.inl l) := by
    change a (az l) - Graph.z (Graph.row (mAt t) x j z) x l = _
    rw [Graph.row_z _ _ _ hj]; exact sub_sub_cancel ..
  refine ⟨s,⟨?_,?_⟩,rfl,?_⟩
  · intro i hi
    funext l
    change m i l = _
    simp [m,Graph.row,hi]
  · intro i l hl
    change b i l = _
    simp [b,Graph.col,hl]
  funext l
  rcases l with l|l
  · exact ew l
  change a (ay (j.succAbove l)) - Graph.y d m b x (j.succAbove l) +
    corr d m (wAt a s) (j.succAbove l) = _
  rw [Graph.col_y _ _ _ _ _ hj _ _ _ (Fin.succAbove_ne j l),
    show wAt a s = w ∘ Sum.inl from funext ew]
  simp only [v,Fin.insertNth_apply_succAbove]
  ring

theorem unique (d : Fin 8 → R) (a : Axis → R) (j : Fin 4) (hj : a (ax j) = 1)
    {s t : Param → R} (h : Fixed j s t) (hc : cAt s = cAt t)
    (he : short d a s j = short d a t j) : s = t := by
  let x := a ∘ ax
  have hw : wAt a s = wAt a t := funext fun l => congrFun he (.inl l)
  have hz : Graph.z (mAt s) x = Graph.z (mAt t) x :=
    funext fun l => sub_right_inj.mp (congrFun hw l)
  have em : mAt s = mAt t := by
    obtain ⟨e,_⟩ := Graph.unique d x j hj (m:=mAt s) (n:=mAt t) (b:=bAt t) (c:=bAt t)
      h.1 (fun _ _ _ => rfl) hz (by
        intro i hi
        unfold Graph.y
        rw [h.1 i hi,hz])
    exact e
  have hy (i) (hi : i ≠ j) : Graph.y d (mAt s) (bAt s) x i = Graph.y d (mAt t) (bAt t) x i := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
    have ev : vAt d a s (j.succAbove l) = vAt d a t (j.succAbove l) := congrFun he (.inr l)
    simp only [vAt,hw,em,add_left_inj,sub_right_inj] at ev
    rw [em]
    exact ev
  obtain ⟨_,eb⟩ := Graph.unique d x j hj h.1 h.2 hz hy
  funext l
  rcases l with ⟨i,l⟩|⟨i,l⟩|l
  · exact congrFun (congrFun em i) l
  · exact congrFun (congrFun eb i) l
  · exact congrFun hc l

#print axioms solve
#print axioms unique
end H4.Stacks433.Eq10
end
