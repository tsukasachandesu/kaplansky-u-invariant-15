import JointImageRank
import RegularLetters

/-! The conic and the nine-dimensional quadric contribute twelve powers of two. -/
noncomputable section
namespace Kap15.Hilbert.Fiber
open Module Filter Algebra.TensorProduct
open Kap15.Hilbert.Graded (dim)
open scoped TensorProduct Pointwise
variable {F L D : Type} [Field F] [Field L] [Algebra F L] [Ring D] [Algebra F D]
  {c : Fin 3 → F} {b : Fin 11 → F} {x : Fin 3 → L} {y : Fin 11 → L}
  {U : Submodule F L}

def HasPair (D : Type) [Ring D] [Algebra F D] (c : Fin 3 → F) (b : Fin 11 → F) :=
  ∃ (u : Fin 3 → D) (v : Fin 11 → D), Letters c u ∧ Letters b v ∧
    ∀ j i, v j * u i = u i * v j

abbrev CB (c : Fin 3 → F) (b : Fin 11 → F) :=
  OddEven (n := 1) c ⊗[F] OddEven (n := 5) b

theorem hasPair [NeZero (2:F)] (hc : ∀ i, c i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    finrank F (CB c b) = 4096 ∧ HasPair (CB c b) c b := by
  obtain ⟨hf,hr,_⟩ := Index.cliffordEven_finrank_and_center (n := 1) c hc
  obtain ⟨hf',hr',_⟩ := Index.cliffordEven_finrank_and_center (n := 5) b hb
  constructor
  · unfold CB OddEven
    rw [Module.finrank_tensorProduct,hr,hr']
    decide
  obtain ⟨u,hu⟩ := letters_odd (m:=1) hc
  obtain ⟨v,hv⟩ := letters_odd (m:=5) hb
  refine ⟨_,_,hu.map (includeLeft : OddEven (n:=1) c →ₐ[F] CB c b),
    hv.map (includeRight : OddEven (n:=5) b →ₐ[F] CB c b),fun j i => ?_⟩
  simp only [includeLeft_apply,includeRight_apply,tmul_mul_tmul,one_mul,mul_one]

theorem eventually_unsucc {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n+1)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hm (n-1) (by omega)

theorem commute_lr (u v : D) :
    Algebra.lmul F D u * LinearMap.mulRight F v =
      LinearMap.mulRight F v * Algebra.lmul F D u := by
  ext w
  exact (mul_assoc u w v).symm

theorem pair_4096 [NeZero (2:F)] [NoZeroDivisors D]
    (hr : finrank F D = 4096) (hp : HasPair D c b)
    (hx : (∑ i, algebraMap F L (c i)*x i^2) = 0)
    (hy : (∑ i, algebraMap F L (b i)*y i^2) = 0)
    (xd : TailDeg 2 (growth (space F x))) (yd : TailDeg 10 (growth (space F y)))
    (hu : U.FG) : ∀ᶠ n in atTop, 4096 ∣ biValue 1 9
      (fun i j => dim ((space F x)^i * ((space F y)^j * U))) n := by
  have hD : 0 < finrank F D := hr.symm ▸ (by decide : 0 < (4096:ℕ))
  haveI : FiniteDimensional F D := Module.finite_of_finrank_pos hD
  haveI : Nontrivial D := Module.nontrivial_of_finrank_pos (R := F) hD
  obtain ⟨u,v,ug,vg,comm⟩ := hp
  let f := fun i => LinearMap.mulRight F (u i)
  let g := fun i => LinearMap.mulRight F (v i)
  have h₁ := ug.right.contracting x hx (fun i => closed_layer U (f i))
  have h₂ := vg.right.contracting y hy (fun j => (closed_layer U (g j)).image
    (g:=f) (fun i => right_commuting (comm j i)) x)
  apply eventually_unsucc
  filter_upwards [h₁.double_rank h₂ (space_fg _) xd (space_fg _) yd hu] with n hn
  let A := (space F x)^n * ((space F y)^n * U)
  let N := nextImage (nextImage (layer D A) f x) g y
  have hs (d : D) : ClosedBy N (Algebra.lmul F D d) :=
    ((closed_layer A _).image (g:=f) (fun i => commute_lr d (u i)) x).image
      (g:=g) (fun j => commute_lr d (v j)) y
  have dd := ActionRank.division (ActionRank.restrict
    (extended_action L (Algebra.lmul F D)) N hs)
  have eq : biValue 1 9 (fun i j => dim ((space F x)^i * ((space F y)^j * U))) (n+1) =
      (finrank F N : ℤ) := by
    apply mul_left_cancel₀ (by decide : (4096:ℤ) ≠ 0)
    rw [hr] at hn
    exact hn
  rw [eq]
  rw [hr] at dd
  exact_mod_cast dd

#print axioms pair_4096
#print axioms hasPair
end Kap15.Hilbert.Fiber
end
