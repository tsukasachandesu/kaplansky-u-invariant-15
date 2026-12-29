import H4BertiniDifferential

/-! # 多項式の係数環方向の微分とパラメータ方向の微分 -/
noncomputable section
open TrivSqZeroExt MvPolynomial H4.LM.Bertini
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k K R σ ι : Type} [Field k] [Field K] [CommRing R]
variable [Algebra k R] {A : Type} [CommRing A]

def pair (u : R →+* A) (v : R → A) (z : v 0 = 0) (o : v 1 = 0)
    (add : ∀ x y, v (x+y) = v x + v y)
    (mul : ∀ x y, v (x*y) = u x * v y + v x * u y) :
    R →+* TrivSqZeroExt A A where
  toFun x := ⟨u x,v x⟩
  map_one' := by ext <;> simp [o]
  map_zero' := by ext <;> simp [z]
  map_add' x y := by ext <;> simp [add]
  map_mul' x y := by ext <;> simp [mul]

abbrev PA (σ R : Type) [CommRing R] := MvPolynomial σ R

def prolong (d : Derivation k R R) : PA σ R →+* TrivSqZeroExt (PA σ R) (PA σ R) :=
  eval₂Hom (pair C (fun a => C (d a)) (by simp) (by simp) (by simp)
    (by intro x y; simp [Derivation.leibniz,mul_comm y])) (fun j => inl (X j))

def vertical (d : Derivation k R R) (F : PA σ R) : PA σ R := (prolong d F).snd

theorem vertical_C (d : Derivation k R R) (a : R) :
    vertical d (C a : PA σ R) = C (d a) := by
  rw [vertical,prolong,eval₂Hom_C]; rfl

theorem vertical_add (d : Derivation k R R) (F G : PA σ R) :
    vertical d (F+G) = vertical d F + vertical d G := by simp [vertical]

theorem vertical_mul_X (d : Derivation k R R) (F : PA σ R) (j : σ) :
    vertical d (F * X j) = vertical d F * X j := by
  simp [vertical,prolong]

theorem specialize (d : Derivation k R R) (b : σ → k) (F : PA σ R) :
    eval (algebraMap k R ∘ b) (vertical d F) = d (eval (algebraMap k R ∘ b) F) := by
  induction F using MvPolynomial.induction_on with
  | C => simp [vertical_C]
  | add p q hp hq => simp [vertical_add,hp,hq]
  | mul_X p j hp => simp [vertical_mul_X,hp,Derivation.leibniz,mul_comm]

def vary (u : R →+* K) (x : σ → Dual K) : PA σ R →+* Dual K :=
  eval₂Hom ((inlHom K K).comp u) x

theorem vary_fst (u : R →+* K) (x : σ → Dual K) (F : PA σ R) :
    (vary u x F).fst = eval₂Hom u (fun j => (x j).fst) F := by
  change ((fstHom K K K).toRingHom.comp (vary u x)) F = _
  rw [vary,comp_eval₂Hom]; rfl

theorem split (u : R →+* K) (i : K →+* Dual K) (hi : ∀ z, (i z).fst = z)
    (b : σ → K) (x : σ → Dual K) (hx : ∀ j, i (b j) = x j)
    {n : ℕ} (d : Fin n → Derivation k R R) (c : Fin n → K)
    (hd : ∀ a, (i (u a)).snd = ∑ t, u (d t a) * c t) (F : PA σ R) :
    (i (eval₂Hom u b F)).snd =
      (vary u x F).snd + ∑ t, eval₂Hom u b (vertical (d t) F) * c t := by
  have h : (fun j => (x j).fst) = b := funext fun j => by rw [← hx,hi]
  induction F using MvPolynomial.induction_on with
  | C => simp [vary,hd,vertical_C]
  | add p q hp hq =>
    simp only [map_add,snd_add,vertical_add,add_mul,Finset.sum_add_distrib,hp,hq]
    ring
  | mul_X p j hp =>
    have ex : vary u x (X j) = x j := eval₂Hom_X' ..
    simp only [vertical_mul_X,map_mul,snd_mul,eval₂Hom_X',hi,hx,ex,vary_fst,h,hp]
    simp only [smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,add_mul,Finset.sum_mul]
    rw [show (x j).fst = b j from congrFun h j,← add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring

#print axioms specialize
#print axioms split
end H4.Stacks433.Eq10.Transverse
end
