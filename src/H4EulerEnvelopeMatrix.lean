import H4EulerSixAtlas

/-!
# 分裂する線形写像を一つの斉次座標を加えて使う

第一座標はそのまま保ち、残りの行には底スキーム上の行列を作用させる。
線形結合の正則性は六平面用に証明した補題から取る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
variable {k : Type} [Field k] {m n r : ℕ} {X Y S T Z D : Scheme.{0}}

def mix (A : Matrix (Fin n) (Fin m) Γ(S,⊤)) (u : T ⟶ S)
    (s : Family T m) : Family T n :=
  Fin.cons (s 0) fun i : Fin n => fun t =>
    ∑ j : Fin m, T.presheaf.germ ⊤ t trivial (u.appTop (A i j)) * s j.succ t

variable (A : Matrix (Fin n) (Fin m) Γ(S,⊤)) (u : T ⟶ S)

theorem mix_regular {L : Line T} {s : Family T m}
    (hs : ∀ i, L.IsSection (s i)) (j : Fin (n+1)) : L.IsSection (mix A u s j) := by
  cases j using Fin.cases with
  | zero => exact hs 0
  | succ i =>
    rw [mix,Fin.cons_succ]
    exact H4.Stacks433.Two.Six.Local.combination
      (fun j : Fin m => s j.succ) (fun _ => hs _) (fun j => u.appTop (A i j))

theorem mix_same {s w : Family T m} (h : Same s w) : Same (mix A u s) (mix A u w) := by
  intro t
  obtain ⟨b,hb⟩ := h t
  refine ⟨b,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact hb 0
  | succ j =>
    simp only [mix,Fin.cons_succ,hb,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem mix_read (s : Family T m) (g : Z ⟶ T) :
    Homogeneous.read g (mix A u s) = mix A (g ≫ₘ u) (Homogeneous.read g s) := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Homogeneous.read,mix,Fin.cons_succ,Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,map_mul,map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (· * _) (g.germ_stalkMap_apply ⊤ t trivial (u.appTop (A i j)))

theorem mix_row (w : Fin (m+1) → Γ(T,⊤)) :
    mix A u (row w) =
      row (Fin.cons (w 0) ((A.map u.appTop.hom) *ᵥ (fun j : Fin m => w j.succ))) := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp only [mix,Fin.cons_succ,row,Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul]

theorem mix_units {s : Family T m} (h : Spans (mix A u s)) : Spans s := by
  intro t
  obtain ⟨i,hi⟩ := h t
  cases i using Fin.cases with
  | zero => exact ⟨0,hi⟩
  | succ j =>
    rw [mix,Fin.cons_succ] at hi
    obtain ⟨l,_,hl⟩ := IsLocalRing.exists_of_isUnit_sum hi
    exact ⟨l.succ,isUnit_of_mul_isUnit_right hl⟩

#print axioms mix_regular
#print axioms mix_read
#print axioms mix_row


theorem mix_inverse (L : Matrix (Fin m) (Fin n) Γ(S,⊤)) (e : L * A = 1)
    (s : Family T m) : mix L u (mix A u s) = s := by
  funext i t
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    let φ := (T.presheaf.germ ⊤ t trivial).hom.comp u.appTop.hom
    let v := fun j : Fin m => s j.succ t
    change ((L.map φ) *ᵥ ((A.map φ) *ᵥ v)) i = v i
    rw [Matrix.mulVec_mulVec,← Matrix.map_mul, e, Matrix.map_one, Matrix.one_mulVec] <;> simp

theorem mix_spans (L : Matrix (Fin m) (Fin n) Γ(S,⊤)) (e : L * A = 1)
    {s : Family T m} (h : Spans s) : Spans (mix A u s) := by
  apply mix_units L u
  rwa [mix_inverse A u L e]

#print axioms mix_inverse
#print axioms mix_spans

end H4.Stacks433.EulerGeometry.Envelope
end
