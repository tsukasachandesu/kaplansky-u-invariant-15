import H4EulerAxisFlag

/-!
# 剰余体での旗を保つ十三本の接方向

T17.Double.motion は平面全体の直交性を保つ。
各方向に動かした列を剰余体に戻すと元の 6 列になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Homogeneous
open PointCut H4.Stacks433.EulerGeometry.LocalCut
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable (e : Adapted f)
open H4.LM.BaseChange
variable {K : Type} [Field K]
open QuadraticMap
abbrev intoDual (b : F →+* K) : F →+* DualNumber K := (Motion.base K).comp b
variable (b : F →+* K)

theorem eps_sq : (DualNumber.eps : DualNumber K)^2 = 0 := by
  rw [pow_two,DualNumber.eps_mul_eps]

def turn (i : V) := Double.motion (quadratic f (intoDual b))
  (intoDual b ∘ basis e i) (intoDual b ∘ Double.mate e) eps_sq

abbrev shift (i : V) (x : V → K) : V → DualNumber K :=
  turn e b i (Motion.base K ∘ x)

theorem fixed (i : V) (x : V → K) :
    Motion.reduce K ∘ shift e b i x = x := by
  let v := Motion.base K ∘ x
  let s := Double.skew (quadratic f (intoDual b)) (intoDual b ∘ basis e i)
    (intoDual b ∘ Double.mate e) v
  change Motion.reduce K ∘ (v + (DualNumber.eps : DualNumber K) • s) = x
  funext j
  change Motion.reduce K (v j + (DualNumber.eps : DualNumber K) * s j) = _
  rw [map_add,map_mul,show Motion.reduce K DualNumber.eps = 0 from rfl,zero_mul,add_zero]
  rfl

theorem shift_iso (i : V) (x : V → K) (h : quadratic f b x = 0) :
    quadratic f (intoDual b) (shift e b i x) = 0 := by
  rw [shift,turn,Double.preserves,intoDual,quadratic_map,h,map_zero]

theorem shift_axis {i : V} (hi : i ∈ cuts) :
    coords e (intoDual b) (shift e b i (b ∘ direction e)) =
      Pi.single 0 1 + (DualNumber.eps : DualNumber K) • (Pi.single i 1 : V → DualNumber K) := by
  have h := (Double.on_ring e (intoDual b)).2.2.1
  have w : polar (quadratic f (intoDual b)) (intoDual b ∘ basis e i) (intoDual b ∘ direction e) = 0 := by
    rw [quadratic,Double.base_polar,basis_pair e ((mem_cuts i).mp hi).2,map_zero]
  change coords _ _ (turn e b i (intoDual b ∘ direction e)) = _
  rw [turn,Double.axis _ _ _ _ h w]
  have a := (bases e (intoDual b)).1
  have c := coords_basis e (intoDual b) i
  unfold coords at *
  rw [mulVec_add,mulVec_smul,a,c]

def moved (i : V) (A : Matrix V Col K) : Matrix V Col (DualNumber K) :=
  Matrix.of fun k j => shift e b i (A.col j) k

theorem moved_fixed (i : V) (A : Matrix V Col K) :
    (moved e b i A).map (Motion.reduce K) = A := by
  ext k j
  exact congrFun (fixed e b i (A.col j)) k

theorem moved_rank (i : V) {A : Matrix V Col K} {j : Gr.Index} (h : Gr.rows j A = 1) :
    IsUnit (Gr.rows j (moved e b i A)).det := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (Motion.reduce K (Gr.rows j (moved e b i A)).det)
  rw [RingHom.map_det]
  change IsUnit (Gr.rows j ((moved e b i A).map (Motion.reduce K))).det
  rw [moved_fixed,h,Matrix.det_one]
  exact isUnit_one

theorem sum_cols (A : Matrix V Col R) (w : Col → R) :
    A *ᵥ w = ∑ i, w i • A.col i := by
  funext j
  simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem moved_mul (i : V) (A : Matrix V Col K) (w : Col → K) :
    moved e b i A *ᵥ (Motion.base K ∘ w) = shift e b i (A *ᵥ w) := by
  have h : Motion.base K ∘ (A *ᵥ w) = A.map (Motion.base K) *ᵥ (Motion.base K ∘ w) :=
    funext (RingHom.map_mulVec (Motion.base K) _ _)
  rw [shift,h,sum_cols,sum_cols,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rfl

#print axioms shift_axis
#print axioms moved_rank
#print axioms moved_mul

theorem pair_eq_zero (b : F →+* R) (x y : V → R)
    (hx : quadratic f b x = 0) (hy : quadratic f b y = 0)
    (h : quadratic f b (x+y) = 0) :
    ∑ k, b (coeff f k) * x k * y k = 0 := by
  have := charZero_stage f
  have u : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2:F) ≠ 0 by norm_num)).map b
  apply u.mul_right_inj.mp
  rw [mul_zero]
  have e : 2 * ∑ k, b (coeff f k) * x k * y k =
      quadratic f b (x+y) - quadratic f b x - quadratic f b y := by
    simp only [quadratic,Double.extended,weightedSumSquares_apply,Function.comp_apply,
      smul_eq_mul,Pi.add_apply,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e,h,hx,hy,sub_zero,sub_zero]

theorem moved_orthogonal (i : V) (A : Matrix V Col K) (q : ∀ w, quadratic f b (A *ᵥ w) = 0)
    (j l : Col) :
    ∑ k, intoDual b (coeff f k) * moved e b i A k j * moved e b i A k l = 0 := by
  have all (w : Col → K) :
      quadratic f (intoDual b) (moved e b i A *ᵥ (Motion.base K ∘ w)) = 0 := by
    rw [moved_mul,shift_iso _ _ _ _ (q w)]
  have a (j : Col) : Motion.base K ∘ (Pi.single j 1 : Col → K) =
      (Pi.single j 1 : Col → DualNumber K) := by
    funext k
    simp [Pi.single_apply,apply_ite (Motion.base K)]
  apply pair_eq_zero _ ((moved e b i A).col j) ((moved e b i A).col l)
  · simpa only [a,mulVec_single_one] using all (Pi.single j 1)
  · simpa only [a,mulVec_single_one] using all (Pi.single l 1)
  have z := all (Pi.single j 1 + Pi.single l 1)
  rw [show Motion.base K ∘ (Pi.single j 1 + Pi.single l 1 : Col → K) =
        Motion.base K ∘ Pi.single j 1 + Motion.base K ∘ Pi.single l 1 from funext
          (fun k => map_add _ _ _),a,a,mulVec_add,mulVec_single_one,mulVec_single_one] at z
  exact z

#print axioms moved_orthogonal

end H4.Stacks433.Two.Ground.AxisCut
end
