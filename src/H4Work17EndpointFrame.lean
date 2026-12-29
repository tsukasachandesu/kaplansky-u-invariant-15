import H4Work17EndpointSection
import H4SplitDiagonal

/-! # OGr(6,15) の分裂枠から二重構造の三つのベクトルを定める
基礎体上で一度だけベクトルを選び、非被約な試験環にも移す。
-/
noncomputable section
open QuadraticMap Module Kap15 H4.Orthogonal H4.Orthogonal.BigCell
namespace H4.Work.T17.Double
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {K R : Type} [Field K] [CommRing R] {a : Fin 15 → K}
    (e : Frame (Diag a) 5) (i : K →+* R)

def normal : Fin 15 → K := e.e (0,0,Pi.single 0 1)
def mate : Fin 15 → K := e.e (0,Pi.single 0 1,0)

theorem on_frame :
    Diag a (direction e) = 0 ∧ Diag a (normal e) = 1 ∧
    polar (Diag a) (mate e) (direction e) = 1 ∧
    polar (Diag a) (normal e) (direction e) = 0 := by
  simp only [polar,normal,mate,direction,← map_add,e.split]
  simp [form,dot,Pi.single_apply]

abbrev extended := weightedSumSquares R (i ∘ a)

theorem base_diag (x : Fin 15 → K) :
    extended (a:=a) i (i ∘ x) = i (Diag a x) := by
  simp only [extended,Diag,weightedSumSquares_apply,smul_eq_mul,Function.comp_apply,
    map_sum,map_mul]

theorem base_polar (x y : Fin 15 → K) :
    polar (extended (a:=a) i) (i ∘ x) (i ∘ y) = i (polar (Diag a) x y) := by
  have h : (i ∘ x) + (i ∘ y) = i ∘ (x+y) := funext fun k => (map_add i (x k) (y k)).symm
  simp only [polar,h,base_diag,map_sub]

theorem on_ring :
    extended (a:=a) i (i ∘ direction e) = 0 ∧
    extended (a:=a) i (i ∘ normal e) = 1 ∧
    polar (extended (a:=a) i) (i ∘ mate e) (i ∘ direction e) = 1 ∧
    polar (extended (a:=a) i) (i ∘ normal e) (i ∘ direction e) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := on_frame e
  simp only [base_diag,base_polar,h₁,h₂,h₃,h₄,map_zero,map_one,and_self]

def ogrSection [Invertible (2 : R)] :
    ({r : R // r ^ 2 = 0} ×
      {P : Grassmannian R (Fin 15 → R) 9 //
       onPlane (extended (a:=a) i) P.toSubmodule ∧ (i ∘ direction e) ∈ P.toSubmodule}) ≃
    {P : Grassmannian R (Fin 15 → R) 9 //
      onPlane (extended (a:=a) i) P.toSubmodule ∧ vanishes (i ∘ direction e) (i ∘ normal e) P} :=
  sectionEquiv 9 (on_ring e i).1 (on_ring e i).2.1 (on_ring e i).2.2.1 (on_ring e i).2.2.2

variable {S : Type} [CommRing S] (j : R →+* S)

theorem move_baseChange (t : R) (v : Fin 15 → R) :
    j ∘ (move (extended (a:=a) i) (i ∘ normal e) (i ∘ mate e) t v) =
    move (extended (a:=a) (j.comp i)) (j.comp i ∘ normal e) (j.comp i ∘ mate e)
      (j t) (j ∘ v) := by
  have p (x y : Fin 15 → R) :
      j (polar (extended (a:=a) i) x y) =
      polar (extended (a:=a) (j.comp i)) (j ∘ x) (j ∘ y) := by
    simp only [polar,extended,weightedSumSquares_apply,smul_eq_mul,Function.comp_apply,
      RingHom.comp_apply,Pi.add_apply,map_sub,map_sum,map_mul,map_add]
  change j ∘ (v + t • (polar (extended (a:=a) i) (i ∘ mate e) v • (i ∘ normal e) -
      polar (extended (a:=a) i) (i ∘ normal e) v • (i ∘ mate e))) = _
  funext k
  rw [Function.comp_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
  simp only [smul_eq_mul,map_add,map_mul,map_sub,p]
  rfl

/-- 平面の像を生成する全ベクトルを基底変換する。平坦性は不要。 -/
def extendPlane (P : Submodule R (Fin 15 → R)) : Submodule S (Fin 15 → S) :=
  Submodule.span S ((fun x => j ∘ x) '' (P : Set (Fin 15 → R)))

theorem move_plane (t : R) (P : Submodule R (Fin 15 → R)) :
    extendPlane j (P.map (move (extended (a:=a) i) (i ∘ normal e) (i ∘ mate e) t)) =
    (extendPlane j P).map (move (extended (a:=a) (j.comp i))
      (j.comp i ∘ normal e) (j.comp i ∘ mate e) (j t)) := by
  unfold extendPlane
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,(move_baseChange e i j t v).symm⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,move_baseChange e i j t v⟩

#print axioms move_plane
#print axioms ogrSection
end H4.Work.T17.Double
end
