import H4EulerGraded
import H4EulerBundle

/-!
# 補正付きの三角行列で係数を引き出す

通常成分に対する左下三角の計算を三回使う。
中間で t 倍を割る方法は使わない。t 倍した後の値を部分群に残す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Recovery
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3

section
variable {P Y : Scheme.{0}} (r : ℕ)
    (R : ℕ → Carrier Y →+ Carrier P) (C : ℕ → Carrier P →+ Carrier Y)
    (tri : ∀ i j, i ≤ j → j ≤ r → ∀ x,
      (R i (C j x)).1 = if i = j then x.1 else 0)
    (inj : ∀ z, (∀ i, i ≤ r → (R i z).1 = 0) → z.1 = 0)

include tri inj in
private theorem first_pass (S : ℕ → AddSubgroup (Carrier P)) (N : AddSubgroup (Carrier Y))
    (good : ∀ i j, i ≤ r → j ≤ r → ∀ x ∈ S j, R i (C j x) ∈ S i)
    (col : ∀ j, j ≤ r → ∀ x ∈ S j, C j x ∈ N)
    (z : Carrier Y) (hz : ∀ i, i ≤ r → R i z ∈ S i) :
    ∃ w : Carrier Y, z - timesT w ∈ N ∧ ∀ i, i ≤ r → R i (timesT w) ∈ S i := by
  have aux (n : ℕ) (hn : n ≤ r + 1) :
      ∃ y : Carrier Y, z - y ∈ N ∧ (∀ i, i ≤ r → R i y ∈ S i) ∧
        ∀ i, i < n → (R i y).1 = 0 := by
    induction n with
    | zero => exact ⟨z,by simp,hz,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨y,hy,hs,he⟩ := ih (by omega)
      have e : n ≤ r := by omega
      let v := C n (R n y)
      refine ⟨y - v,?_,?_,?_⟩
      · rw [show z - (y - v) = z - y + v by abel]
        exact N.add_mem hy (col n e _ (hs n e))
      · intro i hi
        rw [map_sub]
        exact (S i).sub_mem (hs i hi) (good i n hi e _ (hs n e))
      intro i hi
      rw [map_sub,Prod.fst_sub,tri i n (by omega) e]
      split
      · subst i
        exact sub_self _
      rw [he i (by omega),sub_zero]
  obtain ⟨y,hy,hs,he⟩ := aux (r+1) le_rfl
  have a := inj y (fun i hi => he i (by omega))
  let w : Carrier Y := (y.2.1,y.2.2,0)
  have b : timesT w = y := Prod.ext a.symm rfl
  exact ⟨w,b.symm ▸ hy,by rw [b]; exact hs⟩
end

def advance {X : Scheme.{0}} : AddMonoid.End (Carrier X) :=
  AddMonoidHom.mk' timesT (fun _ _ => Prod.ext (add_zero _).symm rfl)

private theorem advance_cube {X : Scheme.{0}} (x : Carrier X) : (advance ^ 3) x = 0 := rfl

private theorem map_advance {X Y : Scheme.{0}} (u : Carrier X →+ Carrier Y)
    (h : ∀ x, u (timesT x) = timesT (u x)) (n : ℕ) (x : Carrier X) :
    u ((advance ^ n) x) = (advance ^ n) (u x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (h _).trans (congrArg timesT ih)

theorem recover {P Y : Scheme.{0}} (r : ℕ)
    (R : ℕ → Carrier Y →+ Carrier P) (C : ℕ → Carrier P →+ Carrier Y)
    (tri : ∀ i j, i ≤ j → j ≤ r → ∀ x,
      (R i (C j x)).1 = if i = j then x.1 else 0)
    (inj : ∀ z, (∀ i, i ≤ r → (R i z).1 = 0) → z.1 = 0)
    (r_shift : ∀ i x, R i (timesT x) = timesT (R i x))
    (c_shift : ∀ j x, C j (timesT x) = timesT (C j x))
    (S : ℕ → AddSubgroup (Carrier P)) (N : AddSubgroup (Carrier Y))
    (good : ∀ i j, i ≤ r → j ≤ r → ∀ x ∈ S j, R i (C j x) ∈ S i)
    (col : ∀ j, j ≤ r → ∀ x ∈ S j, C j x ∈ N)
    (z : Carrier Y) (hz : ∀ i, i ≤ r → R i z ∈ S i) : z ∈ N := by
  have aux (a b : ℕ) (eq : a + b = 3) (y : Carrier Y)
      (hy : ∀ i, i ≤ r → R i ((advance ^ a) y) ∈ S i) : (advance ^ a) y ∈ N := by
    induction b generalizing a y with
    | zero =>
      rw [show a = 3 by omega,advance_cube]
      exact N.zero_mem
    | succ b ih =>
      let K := fun i => (S i).comap (advance ^ a)
      let L := N.comap (advance ^ a)
      have g : ∀ i j, i ≤ r → j ≤ r → ∀ x ∈ K j, R i (C j x) ∈ K i := by
        intro i j hi hj x hx
        change (advance ^ a) (R i (C j x)) ∈ S i
        rw [← map_advance _ (r_shift i),← map_advance _ (c_shift j)]
        exact good i j hi hj _ hx
      have c : ∀ j, j ≤ r → ∀ x ∈ K j, C j x ∈ L := by
        intro j hj x hx
        change (advance ^ a) (C j x) ∈ N
        rw [← map_advance _ (c_shift j)]
        exact col j hj _ hx
      have h : ∀ i, i ≤ r → R i y ∈ K i := by
        intro i hi
        change (advance ^ a) (R i y) ∈ S i
        rw [← map_advance _ (r_shift i)]
        exact hy i hi
      obtain ⟨w,hw,hs⟩ := first_pass r R C tri inj K L g c y h
      have next : (advance ^ (a+1)) w ∈ N := by
        apply ih _ (by omega)
        intro i hi
        rw [pow_succ]
        change R i ((advance ^ a) (timesT w)) ∈ S i
        rw [map_advance _ (r_shift i)]
        exact hs i hi
      rw [pow_succ] at next
      have e := L.add_mem hw (show timesT w ∈ L from next)
      rw [sub_add_cancel] at e
      exact e
  exact aux 0 3 rfl z hz

#print axioms recover

end Recovery
end H4.Stacks433.EulerGeometry
end
