import H4TowerCayleyGeneric
import H4TowerCayleyWitt
import H4Work09IndexDegree

/-! # 直交条件で切り出した閉点の次数

超越次数は基礎体に対する台の点で測る。次数は一般変換を定義した
有理関数体に対して測る。両体を混同せず、剰余体に入る二つの射を使う。
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Kap15 Kap15.Subform QuadraticMap H4.Generic.Cycles H4.Work.T09.IndexDegree

theorem gram [NeZero (2 : F)] {a : Fin d → F} {b : Fin n → F}
    (f : (Diag a).Isometry (Diag b)) :
    Gram b (fun i => f (Pi.single i 1)) a := by
  intro i j
  have hp (x y) : B b (f x) (f y) = B a x y := by
    apply mul_left_cancel₀ (NeZero.ne (2 : F))
    rw [← polar_diag,← polar_diag]
    change polar (Diag b) (f x) (f y) = polar (Diag a) x y
    rw [polar,polar,← map_add,f.map_app,f.map_app,f.map_app]
  rw [hp]
  by_cases h : i = j
  · subst j
    simp [B, Pi.single_apply]
  · simp [B, Pi.single_apply,h,Ne.symm h]

theorem frame_degree [CharZero F] {a : Fin (2*(n+1)+1) → F}
    {b : Fin (2*(n+1)+2) → F} (ha : ∀ i, a i ≠ 0)
    (idx : IndexBound F d (OddEven (n := n+1) a))
    (hb : ∀ i, b i ≠ 0) (hd : IsSquare ((-1:F)^(n+2) * ∏ i, b i))
    {g : Fin (2*(n+1)+1) → Fin (2*(n+1)+2) → F} (hg : Gram b g a)
    (p : F →+* L) {u : Fin n → Fin (2*(n+1)+2) → L}
    (hi : LinearIndependent L u) (ho : ∀ i j, B (p ∘ b) (u i) (u j) = 0)
    {y : Fin (2*(n+1)+2) → L} (hy : Diag (p ∘ b) y = 0)
    (avoid : y ∉ Submodule.span L (Set.range u)) (hp : ∀ i, B (p ∘ b) y (u i) = 0) :
    2^d ∣ fieldDegree p := by
  have : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) p.injective
  have hds : IsSquare ((-1:L)^(n+2) * ∏ i, p (b i)) := by
    simpa only [map_mul,map_pow,map_neg,map_one,map_prod] using hd.map p
  obtain ⟨v,vli,vorth⟩ := orthogonal (n := n) (fun i => (map_ne_zero p).mpr (hb i)) hds
    (hg.map p) hi ho hy avoid hp
  have h := frame_dvd (k := n+1) ha idx p ⟨v,vli,vorth⟩ (le_refl _)
  simpa using h

theorem generic_degree [CharZero F] [Algebra F E] [Algebra F L]
    {a : Fin (2*(n+1)+1) → F} {b : Fin (2*(n+1)+2) → F}
    (ha : ∀ i, a i ≠ 0)
    (idx : IndexBound (FieldOf F (2*(n+1)+2)) d
      (OddEven (n := n+1) (algebraMap F (FieldOf F (2*(n+1)+2)) ∘ a)))
    (hb : ∀ i, b i ≠ 0) (hd : IsSquare ((-1:F)^(n+2) * ∏ i, b i))
    (f : (Diag a).Isometry (Diag b))
    (p : FieldOf F (2*(n+1)+2) →ₐ[F] L) (j : E →ₐ[F] L)
    (htr : Algebra.trdeg F E ≤ ↑n)
    {u : Fin n → Fin (2*(n+1)+2) → E}
    (hi : LinearIndependent E u)
    (ho : ∀ i k, B (algebraMap F E ∘ b) (u i) (u k) = 0)
    {x : Fin (2*(n+1)+2) → E} (hx : x ≠ 0) (hz : Diag (algebraMap F E ∘ b) x = 0)
    (hp : ∀ i, B (algebraMap F L ∘ b)
       (move (algebraMap F L ∘ b) (p ∘ parameter F _) (j ∘ x)) (j ∘ u i) = 0) :
    2^d ∣ fieldDegree p.toRingHom := by
  let N := 2*(n+1)+2
  let M := FieldOf F N
  let q := algebraMap F M
  have : CharZero M := (RingHom.charZero_iff q.injective).mp inferInstance
  have : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap F L).injective
  have e : p.toRingHom ∘ (q ∘ b) = algebraMap F L ∘ b :=
    funext fun i => p.commutes (b i)
  have e' : j.toRingHom ∘ (algebraMap F E ∘ b) = algebraMap F L ∘ b :=
    funext fun i => j.commutes (b i)
  have hds : IsSquare ((-1:M)^(n+2) * ∏ i, q (b i)) := by
    simpa only [map_mul,map_pow,map_neg,map_one,map_prod] using hd.map q
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) (algebraMap F E).injective
  have hil := Kap15.Hilbert.OddSection.map_row_li hi j.toRingHom
  have hn := not_span hb p j htr (r := n) (by omega) hx u
  apply frame_degree (n := n) (F := M) (fun i => (map_ne_zero q).mpr (ha i)) idx
    (fun i => (map_ne_zero q).mpr (hb i)) hds ((gram f).map q) p.toRingHom hil _ _ hn _
  · intro i k
    change B (p.toRingHom ∘ (q ∘ b)) _ _ = _
    rw [e,← e']
    exact (Bmap j.toRingHom _ _ _).symm.trans
      (by rw [ho,map_zero])
  · change Diag (p.toRingHom ∘ (q ∘ b)) _ = _
    rw [e,(equation_map hb p (j ∘ x)).isometry,← e',diag_Q]
    exact (Qmap j.toRingHom _ _).symm.trans (by rw [← diag_Q,hz,map_zero])
  · intro i
    change B (p.toRingHom ∘ (q ∘ b)) _ _ = _
    rw [e]
    exact hp i

#print axioms gram
#print axioms frame_degree
#print axioms generic_degree
end H4.Tower.Cayley
end
