import H4SeedIncidenceBundle
import H4EulerEnvelopeMatrix

/-!
# 入射束の 99 変数を 120 座標に埋め込む分裂行列

H4SeedSplitting の基底変換と普遍対称行列をそのまま使う。
成分の個別展開を避け、二つの線形写像の合成で左逆性を証明する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open Matrix OAI.NumberTheory.BirchSwinnertonDyer.Matrix
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope.Incidence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000
variable {R S : Type} [CommRing R] [CommRing S]
    {i : Matrix V U R} {p : Matrix W V R} (e : Splitting i p)

def index : Fin 120 ≃ Symmetric.Entries := (Fintype.equivFinOfCardEq Symmetric.entries_card).symm
def free : Fin 99 ≃ IncidenceChart.Coord := (Fintype.equivFinOfCardEq coord_card).symm

def vec (M : Matrix V V R) : Fin 120 → R :=
  fun j => M (index j).val.1 (index j).val.2

def decode (x : Fin 120 → R) : Matrix V V R :=
  Matrix.of fun a b => x (index.symm ⟨(min a b,max a b),(min_le_left a b).trans (le_max_left a b)⟩)

omit [CommRing R] in
theorem decode_vec (M : Matrix V V R) (h : M.IsSymm) : decode (vec M) = M := by
  ext a b
  simp only [decode,Matrix.of_apply,vec,Equiv.apply_symm_apply]
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab,max_eq_right hab]
  rw [min_eq_right hab,max_eq_left hab,h.apply]

theorem vec_map (M : Matrix V V R) (φ : R →+* S) :
    vec (M.map φ) = φ ∘ vec M := rfl

def put : (Fin 99 → R) →ₗ[R] (Fin 120 → R) where
  toFun x := vec (writeForm e (x ∘ free.symm))
  map_add' a b :=
    congrArg (fun y : IncidenceChart.Fiber i => vec y.val.val)
      (map_add (trivialize e).symm (a ∘ free.symm) (b ∘ free.symm))
  map_smul' a x :=
    congrArg (fun y : IncidenceChart.Fiber i => vec y.val.val)
      (map_smul (trivialize e).symm a (x ∘ free.symm))

def get : (Fin 120 → R) →ₗ[R] (Fin 99 → R) where
  toFun x := IncidenceChart.read ((fromCols i e.s)ᵀ * decode x * fromCols i e.s) ∘ free
  map_add' a b := by
    rw [show decode (a + b) = decode a + decode b from rfl,Matrix.mul_add,Matrix.add_mul]
    funext j
    simp only [Function.comp_apply,Pi.add_apply]
    cases free j <;> rfl
  map_smul' a x := by
    rw [show decode (a • x) = a • decode x from rfl,Matrix.mul_smul,Matrix.smul_mul]
    funext j
    simp only [Function.comp_apply,Pi.smul_apply,RingHom.id_apply]
    cases free j <;> rfl

theorem get_put (x : Fin 99 → R) : get e (put e x) = x := by
  let y := x ∘ free.symm
  change IncidenceChart.read ((fromCols i e.s)ᵀ * decode (vec (writeForm e y)) * fromCols i e.s) ∘ free = x
  rw [decode_vec _ (writeForm_mem e y).1]
  change (trivialize e ((trivialize e).symm y)) ∘ free = x
  rw [LinearEquiv.apply_symm_apply]
  funext j
  exact congrArg x (free.symm_apply_apply j)

#print axioms get_put


def writeMatrix : Matrix (Fin 120) (Fin 99) R := LinearMap.toMatrix' (put e)
def readMatrix : Matrix (Fin 99) (Fin 120) R := LinearMap.toMatrix' (get e)

theorem left : readMatrix e * writeMatrix e = 1 := by
  have eq : (get e).comp (put e) = LinearMap.id :=
    LinearMap.ext (get_put e)
  rw [readMatrix,writeMatrix,← LinearMap.toMatrix'_comp,eq,LinearMap.toMatrix'_id]

theorem natural (φ : R →+* S) (x : Fin 99 → R) :
    φ ∘ put e x = put (e.map φ) (φ ∘ x) := by
  change φ ∘ vec (writeForm e (x ∘ free.symm)) =
    vec (writeForm (e.map φ) ((φ ∘ x) ∘ free.symm))
  rw [← vec_map,writeForm_map]
  rfl

theorem writeMatrix_map (φ : R →+* S) : (writeMatrix e).map φ = writeMatrix (e.map φ) := by
  ext a b
  have h := congrFun (natural e φ (Pi.single b 1)) a
  have unit : φ ∘ Pi.single b 1 = Pi.single b 1 := by
    funext j
    simp [Pi.single_apply,apply_ite φ]
  rw [unit] at h
  simp only [writeMatrix,Matrix.map_apply,LinearMap.toMatrix'_apply]
  exact h

theorem write_mul (φ : R →+* S) (x : Fin 99 → S) :
    ((writeMatrix e).map φ) *ᵥ x = vec (writeForm (e.map φ) (x ∘ free.symm)) := by
  rw [writeMatrix_map,writeMatrix,LinearMap.toMatrix'_mulVec]
  rfl

#print axioms left
#print axioms write_mul

end H4.Stacks433.EulerGeometry.Envelope.Incidence
end
