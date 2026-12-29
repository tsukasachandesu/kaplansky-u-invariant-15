import H4SeedWeights
import H4SeedLift

/-!
# 原稿 §3 補題 4 と改訂案 7 頁の共通分裂基底

J の元は線形空間の次元 l = 8 - i で符号化する。
係数射影を全基底上で定める。残りの持ち上げも同じものを体拡大で移す。
-/
noncomputable section
open Module
namespace H4.Initial
set_option backward.isDefEq.respectTransparency false

abbrev Label := {p : Fin 7 × Finset (Fin 7) // p.1.val + p.2.card ≤ 6}

def Label.degree (p : Label) : ℕ := p.val.1.val + ∑ l ∈ p.val.2, (8 - l.val)

def factors : Finset Label :=
  Finset.univ.filter fun p => p.val.1.val = 0 ∧ p.val.2.card = 1

def factor (l : Fin 7) : Label := ⟨(0,{l}),by simp⟩

theorem factor_degree (l : Fin 7) : (factor l).degree = 8-l.val := by
  simp [factor,Label.degree]

theorem factor_unique {p : Label} (h : p ∈ factors) (e : p.degree = 5) : p = factor 3 := by
  obtain ⟨⟨d,J⟩,hp⟩ := p
  obtain ⟨hd,hj⟩ := (Finset.mem_filter.mp h).2
  change d.val = 0 at hd
  change J.card = 1 at hj
  obtain ⟨l,rfl⟩ := Finset.card_eq_one.mp hj
  simp only [Label.degree,hd,zero_add,Finset.sum_singleton] at e
  have hl : l = 3 := Fin.ext (by change l.val = 3; omega)
  have he : d = 0 := Fin.ext hd
  subst l; subst d; rfl

/-- 入射対応。一次類は H⁶ の像を使う。 -/
structure Incidence where
  A : Theory
  Q : Quadric 13
  corr : Q.Q →+ A
  corr_v : ∀ t, corr (Q.Q.v * t) = A.v * corr t

namespace Incidence
variable (u : Incidence)

def first : u.A := u.corr (u.Q.H ^ 6)

local instance theoryModule (A : Theory) : Module R A := A.coeff.toModule

def named (p : Label) : u.A :=
  u.first ^ p.val.1.val * ∏ l ∈ p.val.2, u.corr (u.Q.plane l.val)

/-- 余次元ごとの通常の Chow 基底と還元。単因子以外の持ち上げは一度だけ選ぶ。
    named の還元条件が必要なのは J が空または一元のときだけ。 -/
structure Paper where
  C : Type
  [group : AddCommGroup C]
  [moduleC : Module Z8 C]
  components : Components u.A C
  chow : Basis Label Z8 C
  ordinary : ∀ p : Label, p.val.2.card ≤ 1 → components.red (u.named p) = chow p
  other : ∀ p : Label, ¬ p.val.2.card ≤ 1 → {x : u.A // components.red x = chow p}

attribute [instance] Paper.group Paper.moduleC

namespace Paper
variable {u} (d : u.Paper)

def chosen (i : Label) : u.A :=
  if h : i.val.2.card ≤ 1 then u.named i else (d.other i h).val

theorem lifts (i : Label) : d.components.red (d.chosen i) = d.chow i := by
  unfold chosen
  split
  · next h => exact d.ordinary _ h
  · next h => exact (d.other i h).property

def lifted : LiftBasis Label u.A d.C := d.components.liftBasis d.chow d.chosen d.lifts

def single : u.A →ₗ[R] R :=
  d.lifted.basis.constr R (fun i => if i ∈ factors then (1 : R) else 0)

theorem on_basis (i : Label) : d.single (d.chosen i) = if i ∈ factors then 1 else 0 := by
  change d.single (d.lifted.e i) = _
  rw [← d.lifted.basis_apply,single,Basis.constr_basis]

theorem pure (k : ℕ) (hk : k ≤ 6) : d.single (u.first ^ k) = 0 := by
  let p : Label := ⟨(⟨k,by omega⟩,∅),by simpa using hk⟩
  simpa [p,chosen,named,factors] using d.on_basis p

theorem mixed (k : ℕ) (hk : k ≤ 5) (l : Fin 7) :
    d.single (u.first ^ k * u.corr (u.Q.plane l.val)) = if k = 0 then 1 else 0 := by
  let p : Label := ⟨(⟨k,by omega⟩,{l}),by simp; omega⟩
  simpa [p,chosen,named,factors] using d.on_basis p

def split : Split where
  A := u.A
  Q := u.Q
  corr := u.corr
  corr_v := u.corr_v
  C₁ := u.first
  single := d.single.toAddMonoidHom
  single_v x := d.single.map_smul R.v x
  plane_coord i hi := by
    simpa using d.mixed 0 (by decide) ⟨i,by omega⟩
  square_coord := d.pure 2 (by decide)

theorem five : d.split.Five where
  pure := d.pure 5 (by decide)
  mixed i k lo hi wt := by
    have h := d.mixed k (by omega) ⟨8-i,by omega⟩
    rw [if_neg (by omega : k ≠ 0)] at h
    exact h

/-- 分裂後の基底の全ての項を同じ添字の項へ移すなら、係数射影も保存される。 -/
theorem natural {u' : Incidence} (d' : u'.Paper) (f : u.A →ₗ[R] u'.A)
    (h : ∀ i, f (d.chosen i) = d'.chosen i) (x : u.A) :
    d'.single (f x) = d.single x := by
  have e : d'.single.comp f = d.single := by
    apply d.lifted.basis.ext
    intro i
    rw [d.lifted.basis_apply,LinearMap.comp_apply]
    change d'.single (f (d.chosen i)) = d.single (d.chosen i)
    rw [h,d'.on_basis,d.on_basis]
  exact DFunLike.congr_fun e x

/-- 同じ係数射影が、旗の体で必要な e₅ の法 2 係数を読む。 -/
theorem read_five (π : d.C →ₗ[Z8] d.C)
    (graded : ∀ i, π (d.chow i) = if i.degree = 5 then d.chow i else 0)
    (x : u.A) (hx : π (d.components.red x) = d.components.red x) :
    R.modTwo (d.single x) =
      bit (down (d.chow.equivFun (d.components.red x) (factor 3))) := by
  have eq := d.split.single_of_basis d.lifted factors d.on_basis x
  change d.single x = _ at eq
  rw [eq]
  exact d.lifted.e5 Label.degree π graded factors (factor 3) (by simp [factors,factor])
    (fun _ h e => factor_unique h e) x hx

#print axioms split
#print axioms five
#print axioms natural
#print axioms read_five
end Paper
end Incidence
end H4.Initial
end
