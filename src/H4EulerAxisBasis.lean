import H4EulerLocalPush
import H4EulerPointNumber
import H4Work17EndpointFrame

/-!
# 指定した等方直線に合わせた座標

BigCell の分裂枠を動かし、第 0 成分を指定したベクトルに取る。
基底変換を行列で書くと、茎と双対数環にもそのまま使える。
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
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell QuadraticMap
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
abbrev Adapted (f : K₀ →+* F) := BigCell.Frame (Diag (coeff f)) 5
variable (e : Adapted f)

theorem closed_frame (f : K₀ →+* F) [IsAlgClosed F] (v : V → F) (hv : v ≠ 0)
    (iso : Diag (coeff f) v = 0) : ∃ e : Adapted f, direction e = v := by
  have := charZero_stage f
  choose r hr using fun i => IsAlgClosed.exists_eq_mul_self (coeff f i)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_eq_mul_self (-1:F)
  obtain ⟨a⟩ := frame_of_roots (m:=5) (coeff f) (coeff_ne f) r
    (fun i => by rw [_root_.sq,← hr]) u (by rw [_root_.sq,← hu])
  exact a.aim (diagonal_nondegenerate _ (coeff_ne f)) v hv iso

def adapt : (V → F) ≃ₗ[F] (V → F) := e.e.symm.trans (flatten 5 F)

def basis (i : V) : V → F := (adapt e).symm (Pi.single i 1)

theorem flatten_x (x : Ambient 5 F) :
    flatten 5 F x (0 : V) = x.1 0 := by rfl
theorem flatten_y (x : Ambient 5 F) :
    flatten 5 F x (6 : V) = x.2.1 0 := by rfl
theorem flatten_z (x : Ambient 5 F) :
    flatten 5 F x (12 : V) = x.2.2 0 := by rfl

theorem read_pair (x : V → F) : polar (Diag (coeff f)) x (direction e) = adapt e x 6 := by
  obtain ⟨x,rfl⟩ := e.e.surjective x
  rw [polar,direction,← map_add,e.split,e.split,e.split]
  change _ = flatten 5 F (e.e.symm (e.e x)) (6:V)
  rw [e.e.symm_apply_apply,flatten_y]
  simp [form,BigCell.dot,Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul]

theorem basis_pair {i : V} (hi : i ≠ 6) :
    polar (Diag (coeff f)) (basis e i) (direction e) = 0 := by
  rw [read_pair,basis,LinearEquiv.apply_symm_apply]
  simp [Ne.symm hi]

def transform : Matrix V V F := LinearMap.toMatrix' (adapt e).toLinearMap
def coords (b : F →+* R) (x : V → R) : V → R := (transform e).map b *ᵥ x

theorem coords_base (b : F →+* R) (x : V → F) :
    coords e b (b ∘ x) = b ∘ adapt e x := by
  funext i
  rw [coords,← RingHom.map_mulVec,transform,LinearMap.toMatrix'_mulVec]
  rfl

theorem coords_basis (b : F →+* R) (i : V) :
    coords e b (b ∘ basis e i) = Pi.single i 1 := by
  rw [coords_base,basis,LinearEquiv.apply_symm_apply]
  funext j
  simp [Pi.single_apply,apply_ite b]

theorem coords_map (b : F →+* R) (j : R →+* S) (x : V → R) :
    j ∘ coords e b x = coords e (j.comp b) (j ∘ x) := by
  funext i
  simp only [coords,Function.comp_apply,RingHom.map_mulVec]
  rfl

theorem coords_inj (b : F →+* R) : Function.Injective (coords e b) := by
  let N := LinearMap.toMatrix' (adapt e).symm.toLinearMap
  have h : N * transform e = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,transform,LinearMap.toMatrix'_mulVec,one_mulVec]
    rw [LinearMap.toMatrix'_mulVec]
    exact (adapt e).symm_apply_apply _
  have left (x : V → R) : N.map b *ᵥ coords e b x = x := by
    rw [coords,mulVec_mulVec,← Matrix.map_mul,h,Matrix.map_one _ (map_zero b) (map_one b),one_mulVec]
  exact Function.LeftInverse.injective (show Function.LeftInverse (N.map b *ᵥ ·)
    (coords e b) from left)

#print axioms closed_frame
#print axioms basis_pair
#print axioms coords_inj

theorem basis_zero : basis e 0 = direction e := by
  apply (adapt e).injective
  rw [basis,LinearEquiv.apply_symm_apply,direction,adapt,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  funext i
  fin_cases i <;> rfl

theorem basis_six : basis e 6 = Double.mate e := by
  apply (adapt e).injective
  rw [basis,LinearEquiv.apply_symm_apply,Double.mate,adapt,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  funext i
  fin_cases i <;> rfl

theorem basis_twelve : basis e 12 = Double.normal e := by
  apply (adapt e).injective
  rw [basis,LinearEquiv.apply_symm_apply,Double.normal,adapt,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  funext i
  fin_cases i <;> rfl

theorem zero_ne : direction e ≠ 0 := by
  rw [← basis_zero,basis,map_ne_zero_iff _ (adapt e).symm.injective]
  intro h
  have := congrFun h 0
  simp at this

theorem bases (b : F →+* R) :
    coords e b (b ∘ direction e) = Pi.single 0 1 ∧
    coords e b (b ∘ Double.mate e) = Pi.single 6 1 ∧
    coords e b (b ∘ Double.normal e) = Pi.single 12 1 := by
  rw [← basis_zero,← basis_six,← basis_twelve]
  exact ⟨coords_basis e b _,coords_basis e b _,coords_basis e b _⟩

#print axioms bases

end H4.Stacks433.Two.Ground.AxisCut
end
