import H4TowerOddGraph
import H4LastIndex

/-! # 命題 5 の九次元形式を十次元形式に埋め込む

指数低下から得た偶 Clifford 代数の準同型だけを使う。
拡大体、斜体の保存、等長埋め込みはいずれも結論に含む。
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open QuadraticMap
variable {K : Type} [Field K] {a : Fin 9 → K} {b : Fin 10 → K}

def Aligned (a : Fin 9 → K) (b : Fin 10 → K) : Prop :=
  ∃ (L : Type) (_ : Field L) (p : K →+* L),
    ChartPath K L p [19,17,15,13,11,9,7,5,3] ∧ KeepsDivision a p ∧
    Aniso (fun i => p (b i)) ∧
    ∃ e : (Diag (fun i => p (a i))).Isometry (Diag (fun i => p (b i))),
      Function.Injective e

theorem align [NeZero (2 : K)] (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (NineAlg a))
    (hb : ∀ i, b i ≠ 0) (f : even (Diag b) →ₐ[K] NineAlg a) : Aligned a b := by
  obtain ⟨L,inst,p,path,div,space⟩ :=
    Small.path (n := 9) ha hd (difference_ne ha hb) (small_difference ha hb f)
  have h := aniso_after ha hb f p div
  rw [difference_map] at space
  obtain ⟨e⟩ := graph h space
  refine ⟨L, inst, p, path, div, h, e, ?_⟩
  have : NeZero (2 : L) := path.neTwo
  let : Invertible (2 : L) := invertibleOfNonzero (NeZero.ne _)
  have : NoZeroDivisors (NineAlg (fun i => p (a i))) := div
  obtain ⟨_, hr, _⟩ := cliffordEven_finrank_and_center (n := 4)
    (fun i => p (a i)) (fun i => (map_ne_zero p).mpr (ha i))
  have : Nontrivial (NineAlg (fun i => p (a i))) :=
    Module.nontrivial_of_finrank_pos (R := L) (by rw [hr]; decide)
  have han := aniso_of_even_map (m := 6) (b := fun i => p (a i))
    (fun i => (map_ne_zero p).mpr (ha i)) (AlgHom.id L (NineAlg (fun i => p (a i))))
  change Function.Injective e.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply han
  change e x = 0 at hx
  have z := (e.map_app x).symm
  rw [hx, map_zero] at z
  simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,_root_.sq] using z

open Kap15.H4Index
variable {F : Type} [Field F] {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : Indices f t} (l : d.LastChart)

theorem last_drop (h : d.s 4 < 4) : Aligned l.nine l.ten := by
  obtain ⟨u, _⟩ := (l.tenData h).2.2.2
  exact align l.nz9 l.division l.nz u

theorem last_cases : d.s 4 = 4 ∨ (d.s 4 = 3 ∧ Aligned l.nine l.ten) := by
  rcases d.sLast with high | low
  · exact Or.inl high
  · exact Or.inr ⟨low.1,last_drop l (by rw [low.1]; decide)⟩

#print axioms align
#print axioms last_drop
#print axioms last_cases
end H4.Tower.Compare
end
