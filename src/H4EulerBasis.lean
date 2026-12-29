import H4A3Projective
import H4EighthPlane

/-!
# 射影空間の座標旗と超平面の冪

座標旗から得る r+1 個の生成元と、三角形をなす r+1 個の順像を使う。
射影束の各ファイバーでは、束の切断を底上に延長する必要がない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.FlagProbe.Plane
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Projective

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {r : ℕ}

/-- 有限個の作用を足し合わせる。 -/
def columns (v : Fin (r+1) → A →+ B) : (Fin (r+1) → A) →+ B where
  toFun x := ∑ i, v i (x i)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem column (v : Fin (r+1) → A →+ B) (i : Fin (r+1)) (x : A) :
    columns v (Pi.single i x) = v i x := by
  change ∑ j, v j ((Pi.single i x : Fin (r+1) → A) j) = _
  rw [Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  exact fun h => (h (Finset.mem_univ _)).elim

variable (r : ℕ) (u : A →+ B) (h : AddMonoid.End B) (p : B →+ A)

/-- 先頭の列を最高次にする。 -/
def powers : (Fin (r+1) → A) →+ B :=
  columns (fun i => (h^(r-i.val)).comp u)

def pushes : B →+ (Fin (r+1) → A) :=
  AddMonoidHom.pi (fun i => p.comp (h^i.val))

variable (norm : ∀ j : ℕ, j ≤ r → ∀ x, p ((h^j) (u x)) = if j = r then x else 0)

include norm in
theorem entry (i j : Fin (r+1)) (hij : i ≤ j) (x : A) :
    pushes r h p ((h^(r-j.val)) (u x)) i = if i = j then x else 0 := by
  change p (((h^i.val)*(h^(r-j.val))) (u x)) = _
  rw [← pow_add,norm _ (by omega)]
  exact if_congr (by omega) rfl rfl

include norm in
theorem onto (N : AddSubgroup B) (gen : ∀ j : ℕ, j ≤ r → ∀ x, (h^j) (u x) ∈ N)
    (v : Fin (r+1) → A) : ∃ z ∈ N, pushes r h p z = v := by
  have step (k : ℕ) (hk : k ≤ r+1) :
      ∃ z ∈ N, ∀ i : Fin (r+1), i.val < k → pushes r h p z i = v i := by
    induction k with
    | zero => exact ⟨0,N.zero_mem,fun i e => (Nat.not_lt_zero _ e).elim⟩
    | succ k ih =>
      obtain ⟨z,hz,e⟩ := ih (by omega)
      let j : Fin (r+1) := ⟨k,hk⟩
      have hj : j.val = k := rfl
      let y := v j - pushes r h p z j
      refine ⟨z + (h^(r-j.val)) (u y),N.add_mem hz (gen _ (by omega) y),?_⟩
      intro i hi
      have le : i ≤ j := Nat.le_of_lt_succ hi
      rw [map_add,Pi.add_apply,entry r u h p norm i j le]
      split
      · rename_i eq
        subst i
        exact add_sub_cancel _ _
      rw [add_zero,e i (by omega)]
  obtain ⟨z,hz,e⟩ := step (r+1) le_rfl
  exact ⟨z,hz,funext fun i => e i i.isLt⟩

include norm in
theorem independent : Function.Injective ((pushes r h p).comp (powers r u h)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have step (k : ℕ) : ∀ i : Fin (r+1), i.val < k → v i = 0 := by
    induction k with
    | zero => exact fun i e => (Nat.not_lt_zero _ e).elim
    | succ k ih =>
      intro i hi
      have e := congrFun (show (pushes r h p) (powers r u h v) = 0 from hv) i
      change pushes r h p (∑ j : Fin (r+1), (h^(r-j.val)) (u (v j))) i = 0 at e
      rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i] at e
      · rwa [entry r u h p norm i i le_rfl,if_pos rfl] at e
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with lt|gt
        · rw [ih j (by omega),map_zero,map_zero,map_zero]
          rfl
        rw [entry r u h p norm i j gt.le,if_neg hj.symm]
      exact fun a => (a (Finset.mem_univ _)).elim
  exact funext fun i => step (r+1) _ i.isLt

#print axioms onto
#print axioms independent
end

section
variable (K : Type) [Field K] (r : ℕ)

/-- 無限遠の旗のセル分解から r+1 個の生成元を取る。 -/
theorem face_surjective :
    ∃ F : (Fin (r+1) → ℤ) →+ CH (projectiveSpace K r) 0, Function.Surjective F := by
  let G : Fin (r+1) → ℤ →+ CH (projectiveSpace K r) 0 :=
    fun i => AddMonoidHom.mk' (fun n => n • prime 0 (face K r i.val)) (fun a b => add_zsmul _ a b)
  let F := columns G
  let S := {x : projectiveSpace K r | prime 0 x ∈ F.range}
  have cell : Cells (projectiveSpace K r) S (r+1) := by
    apply face_cells K r (𝟙 _)
    intro j hj
    let i : Fin (r+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    refine ⟨Pi.single i 1,(column G i 1).trans ?_⟩
    exact one_zsmul _
  refine ⟨F,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  exact of_primes F.range z fun t _ => cell.primes F.range (fun _ h => h) t

/-- 射影空間上では、低次と最高次の交点数だけで冪が整数生成系と分かる。 -/
theorem field_span [Infinite K] {L : H4.Generic.Cycles.Frames (projectiveSpace K r)}
    (norm : Fiber.Normalized K r L) (N : AddSubgroup (CH (projectiveSpace K r) 0))
    (gen : ∀ j : ℕ, j ≤ r →
      (Work.T04.first L 0 (qp K r) ^ j) (prime 0 (eta K r)) ∈ N)
    (x : CH (projectiveSpace K r) 0) : x ∈ N := by
  let h := Work.T04.first L 0 (qp K r)
  let u : ℤ →+ CH (projectiveSpace K r) 0 :=
    AddMonoidHom.mk' (fun a => a • prime 0 (eta K r)) (fun a b => add_zsmul _ a b)
  let p := cycleDegree (projectiveMap K r) (Work.T03.criterion (𝟙 _) (projectiveMap K r))
  let R := pushes r h p
  have eq (j : ℕ) (hj : j ≤ r) (a : ℤ) :
      p ((h^j) (u a)) = if j = r then a else 0 := by
    change p ((h^j) (a • prime 0 (eta K r))) = _
    rw [map_zsmul,map_zsmul,show p ((h^j) (prime 0 (eta K r))) = _ from norm j hj]
    split <;> simp
  have mem (j : ℕ) (hj : j ≤ r) (a : ℤ) : (h^j) (u a) ∈ N := by
    change (h^j) (a • prime 0 (eta K r)) ∈ N
    rw [map_zsmul]
    exact N.zsmul_mem (gen j hj) _
  have sur := onto r u h p eq N mem
  obtain ⟨F,hF⟩ := face_surjective K r
  have inj : Function.Injective (R.comp F) := by
    apply IsNoetherian.injective_of_surjective_endomorphism (R.comp F).toIntLinearMap
    intro v
    obtain ⟨y,_,hy⟩ := sur v
    obtain ⟨w,rfl⟩ := hF y
    exact ⟨w,hy⟩
  obtain ⟨y,hy,e⟩ := sur (R x)
  obtain ⟨z,rfl⟩ := hF x
  obtain ⟨w,rfl⟩ := hF y
  have k : w = z := inj e
  exact k ▸ hy

#print axioms face_surjective
#print axioms field_span
end

end Projective
end H4.Stacks433.EulerGeometry
end
