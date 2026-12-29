import H4SeedChern
import H4Truncated
import H4Resolution

/-!
# 補正 Chern 作用素の三成分

整数係数の作用素を法 8 に降ろし、t と t² の二項を添える。
M を保つことは滑らかな固有モデルの基本類で確かめればよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Truncated
open Generic.Cycles Generic.Cycles.Frame Generic.Cycles.Product Corrected
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

theorem congr_mod8 (q : AddMonoid.End (CH P 0)) {x y : CH P 0}
    (h : reduce 8 x = reduce 8 y) : reduce 8 (q x) = reduce 8 (q y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,reduce_exact]
  obtain ⟨z,hz⟩ := (reduce_exact 8 (x-y)).mp (by rw [map_sub,h,sub_self])
  exact ⟨q z,by rw [hz,map_zsmul]⟩

def mod8End (q : AddMonoid.End (CH P 0)) : AddMonoid.End (CH P 8) :=
  let g := Function.surjInv (reduce_surjective (T:=P) 8)
  have e : ∀ z, reduce 8 (g z) = z := Function.surjInv_eq _
  AddMonoidHom.mk' (fun z => reduce 8 (q (g z))) (by
    intro x y
    rw [← map_add,← map_add]
    apply congr_mod8
    rw [map_add,e,e,e])

theorem mod8End_reduce (q : AddMonoid.End (CH P 0)) (z : CH P 0) :
    mod8End q (reduce 8 z) = reduce 8 (q z) :=
  congr_mod8 q (Function.surjInv_eq (reduce_surjective (T:=P) 8) _)

/-- t³ = 0 で打ち切った作用素の積。 -/
def multiply (q : AddMonoid.End (CH P 0)) (a b : AddMonoid.End (CH P 8)) :
    AddMonoid.End (Carrier P) :=
  AddMonoidHom.mk' (fun x =>
    (mod8End q x.1, mod8End q x.2.1 + a x.1, mod8End q x.2.2 + a x.2.1 + b x.1))
    (by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]; exact congrArg (Prod.mk _) (Prod.ext (by dsimp; abel) (by dsimp; abel)))

variable {q : AddMonoid.End (CH P 0)} {a b : AddMonoid.End (CH P 8)} {u : Terms p}

theorem multiply_v (x : Carrier P) :
    multiply q a b ((corrected u).v x) = (corrected u).v (multiply q a b x) := by
  change (mod8End q 0, mod8End q ((-2 : ℤ) • x.1) + a 0,
      mod8End q ((-2 : ℤ) • x.2.1) + a ((-2 : ℤ) • x.1) + b 0) =
    (0,(-2 : ℤ) • mod8End q x.1,(-2 : ℤ) • (mod8End q x.2.1 + a x.1))
  simp only [map_zero,map_zsmul,add_zero]
  exact congrArg (fun z : CH P 8 => ((0,(-2 : ℤ) • mod8End q x.1,z) : Carrier P))
    (_root_.smul_add (-2 : ℤ) (mod8End q x.2.1) (a x.1)).symm

theorem multiply_reduce {x : Carrier P} {z : CH P 0}
    (h : (reduction u).red x = reduce 8 z) :
    (reduction u).red (multiply q a b x) = reduce 8 (q z) := by
  change mod8End q ((reduction u).red x) = _
  rw [h,mod8End_reduce]

variable [IsIntegral P]

/-- 作用素の次数を素なモデルから v と v² を含む部分加群へ延長する。 -/
theorem multiply_mem {n i : ℕ} (hn : n+i ≤ 8)
    (on_gen : ∀ W : Source p, 0 ≤ codim W → codim W + i ≤ 14 →
      multiply q a b ((corrected u).gen W) ∈ (corrected u).M (codim W + i))
    {x : Carrier P} (hx : x ∈ (corrected u).M n) :
    multiply q a b x ∈ (corrected u).M (↑(n+i) : ℤ) := by
  let C := corrected u
  have step (j : ℕ) (y : Carrier P) (hy : y ∈ C.M ((↑(n+i):ℤ) + 3*j)) :
      (C.v ^ j) y ∈ C.M (↑(n+i):ℤ) := by
    induction j generalizing y with
    | zero => simpa using hy
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply]
      apply ih
      apply C.v_mem
      rwa [show (↑(n+i):ℤ) + 3*j + 3 = (↑(n+i):ℤ) + 3*↑(j+1) by omega]
  unfold Corrected.M at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨W,j,hj,hw,rfl⟩ := h
    have h := on_gen W (by omega) (by omega)
    rw [show codim W + i = (↑(n+i):ℤ) + 3*j by omega] at h
    have e (k : ℕ) (z : Carrier P) :
        multiply q a b ((C.v ^ k) z) = (C.v ^ k) (multiply q a b z) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,multiply_v,ih]
    rw [e]
    exact step j _ h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul r x _ h =>
    rw [← ZMod.natCast_zmod_val r,Nat.cast_smul_eq_nsmul,map_nsmul]
    exact (C.M _).toAddSubgroup.nsmul_mem h _

variable [Smooth p] [QuasiCompact p] (qp : QuasiProjective p)

def baseSource : Source p where
  Y := P
  f := 𝟙 P
  smooth := by rw [Category.id_comp]; infer_instance
  compact := by rw [Category.id_comp]; infer_instance
  qp := by rw [Category.id_comp]; exact qp

theorem baseSource_unit (u : Terms p) :
    (corrected u).gen (baseSource qp) ∈ (corrected u).M 0 ∧
    (reduction u).red ((corrected u).gen (baseSource qp)) = prime 8 (genericPoint P) := by
  have h : codim (baseSource qp) = 0 := sub_self _
  have d : (baseSource qp).degree = 1 := by
    apply Source.degree_eq_of_birational _ rfl
    exact residueBijectiveOfStalkSurjective (𝟙 P) (genericPoint P) (Scheme.Hom.stalkMap_surjective (𝟙 P) _)
  refine ⟨Submodule.subset_span ⟨baseSource qp,0,by decide,by simp [h],rfl⟩,?_⟩
  rw [Reduction.on_gen,d,one_smul]
  rfl

#print axioms multiply_mem
#print axioms baseSource_unit
end H4.LM.Truncated
end
