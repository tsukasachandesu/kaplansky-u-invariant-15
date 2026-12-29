import H4TowerCayleyCut

/-! # 十五変数の一般直交変換で切った閉点の指数

一般変換の有理関数体は指数の下界を保つ。全等方六平面の直交補に入る
動いた直線は六平面に含まれず、七本目の枠を直接与える。
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15 Kap15.Line Kap15.Subform Cardinal
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T09.IndexDegree
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {F L : Type} [Field F] [Field L] {h : ℕ}

/-- 証人となる斜体を各段で同じ行列サイズのまま基底変換する。 -/
theorem keep_index (n : ℕ) {A : Type} [Ring A] [Algebra F A] (hi : IndexBound F h A) :
    IndexBound (FieldOf F n) h (FieldOf F n ⊗[F] A) := by
  induction hi with
  | @division D _ _ _ _ _ r hr hd =>
    have : NoZeroDivisors (FieldOf F n ⊗[F] D) := Index.mvPoly_noZeroDivisors (n*n) F D
    have dim : Module.finrank (FieldOf F n) (FieldOf F n ⊗[F] D) = 4 ^ r :=
      Module.finrank_baseChange.trans hd
    have : Nontrivial (FieldOf F n ⊗[F] D) :=
      Module.nontrivial_of_finrank_pos (R := FieldOf F n) (by rw [dim]; positivity)
    exact .division hr dim
  | @matrix D _ _ _ ih => exact .equiv (Index.matrixTensorEquiv F _ D) (.matrix ih)
  | equiv e _ ih => exact .equiv (extendEquiv _ e) ih

theorem meets_fifteen [CharZero F] {q : Fin 15 → F}
    (hq : ∀ i, q i ≠ 0) (idx : IndexBound F h (EvenAlg q))
    {g : FieldOf F 15 →+* L} (hg : Meets 6 q g) : 2^h ∣ fieldDegree g := by
  obtain ⟨E,_,_,_,p,j,u,x,rfl,htr,hi,ho,hx,hz,hp⟩ := hg
  let M := FieldOf F 15
  let b := algebraMap F M
  have : CharZero M := (RingHom.charZero_iff b.injective).mp inferInstance
  have : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap F L).injective
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) (algebraMap F E).injective
  have hM : IndexBound M h (EvenAlg (b ∘ q)) :=
    .equiv (Index.cliffordEvenBaseChange q) (keep_index 15 idx)
  let y := move (algebraMap F L ∘ q) (p ∘ parameter F 15) (j ∘ x)
  let w := fun i => j ∘ u i
  have li := (Kap15.Hilbert.OddSection.map_row_li hi j.toRingHom).finCons
    (not_span hq p j htr (r := 6) (by decide) hx u)
  have e : p.toRingHom ∘ (b ∘ q) = algebraMap F L ∘ q :=
    funext fun i => p.commutes (q i)
  have e' : j.toRingHom ∘ (algebraMap F E ∘ q) = algebraMap F L ∘ q :=
    funext fun i => j.commutes (q i)
  have hy : Diag (algebraMap F L ∘ q) y = 0 := by
    unfold y
    rw [(equation_map hq p (j ∘ x)).isometry,← e',diag_Q]
    exact (Qmap j.toRingHom _ _).symm.trans (by rw [← diag_Q,hz,map_zero])
  have frame : HasFrame (m := 7) (b ∘ q) p.toRingHom 7 := by
    refine ⟨Fin.cons y w,li,?_⟩
    intro i k
    change B (p.toRingHom ∘ (b ∘ q)) (Fin.cons (α := fun _ => Fin 15 → L) y w i)
      (Fin.cons (α := fun _ => Fin 15 → L) y w k) = 0
    rw [e]
    cases i using Fin.cases <;> cases k using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · simpa only [B,diag_Q,Q,sq,mul_assoc] using hy
    · exact hp _
    · rw [Bsym]
      exact hp _
    · rw [← e']
      exact (Bmap j.toRingHom _ _ _).symm.trans (by rw [ho,map_zero])
  exact frame_dvd (m := 7) (k := 7) (fun i => (map_ne_zero b).mpr (hq i)) hM p.toRingHom
    frame (by decide)

theorem eight_off [CharZero F] {q : Fin 15 → F} (hq : ∀ i, q i ≠ 0)
    (idx : IndexBound F 3 (EvenAlg q))
    {X U : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Spec (.of (FieldOf F 15))) [IsProper f] (desc : DivisorCriterion f)
    (i : U ⟶ X) [IsOpenImmersion i]
    (hit : ∀ x : X, IsClosed ({x} : Set X) → x ∉ Set.range i → Meets 6 q (atPoint f x))
    (a : CH X 0) (ha : Low.openChow i 0 a = 0) :
    (8:ℤ) ∣ cycleDegree f desc a := by
  apply degree_off f desc i _ _ a ha
  intro x hcl hx
  exact_mod_cast (show 8 ∣ fieldDegree (atPoint f x) from meets_fifteen hq idx (hit x hcl hx))

#print axioms keep_index
#print axioms meets_fifteen
#print axioms eight_off
end H4.Tower.Cayley
end
