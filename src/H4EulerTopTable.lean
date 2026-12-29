import H4EulerTopRules

/-!
# 整数の交点数を有限個の関係から読み取る

表には指数・値・法 2 の消去順・用いた関係・残りの因子を記す。
探索失敗は順番 0 とし、検算に使った全項の存在も Lean 内で示す。
-/
noncomputable section
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option maxHeartbeats 600000

structure Cell where
  val : ℤ
  level : ℕ
  rule : Rule
  rest : Expo

inductive Table
  | leaf
  | node (i : ℕ) (m : Expo) (e : Cell) (l r : Table)

namespace Table

def code (m : Expo) : ℕ :=
  m.a + 64 * (m.b + 16 * (m.c + 16 * (m.d + 16 * (m.e + 16 * (m.f + 16 * (m.g + 16 * m.h))))))

def missing : Cell := ⟨0,0,.s8,point⟩

def lookup (m : Expo) (k : ℕ) : Table → Cell
  | leaf => missing
  | node i x e l r =>
    if k < i then lookup m k l else if k > i then lookup m k r else if m = x then e else missing

def get (t : Table) (m : Expo) : Cell := lookup m (code m) t
def value (t : Table) (m : Expo) : ℤ := (t.get m).val
def order (t : Table) (m : Expo) : ℕ := (t.get m).level

def every (p : Expo → Cell → Bool) : Table → Bool
  | leaf => true
  | node _ m e l r => p m e && every p l && every p r

theorem lookup_ok {p : Expo → Cell → Bool} {t : Table} (ht : t.every p = true)
    (m : Expo) (k : ℕ) (h : 0 < (t.lookup m k).level) : p m (t.lookup m k) = true := by
  induction t with
  | leaf => exact False.elim (Nat.lt_irrefl _ h)
  | node i x e l r ihl ihr =>
    simp only [every,Bool.and_eq_true] at ht
    simp only [lookup] at h ⊢
    split at h
    · rename_i hi
      rw [if_pos hi]
      exact ihl ht.1.2 h
    · rename_i hi
      rw [if_neg hi]
      split at h
      · rename_i hj
        rw [if_pos hj]
        exact ihr ht.2 h
      · rename_i hj
        rw [if_neg hj]
        split at h
        · rename_i hx
          subst m
          rw [if_pos rfl]
          exact ht.1.1
        · exact False.elim (Nat.lt_irrefl _ h)

def valid (t : Table) : Bool :=
  t.every (fun m e => checked t.value t.order m e.rule e.rest)

theorem read {t : Table} (ht : t.valid = true) {v : Expo → ℤ} (hv : Laws v)
    (m : Expo) (hm : 0 < t.order m) : v m = t.value m := by
  refine determine hv t.value t.order (fun x hx => ?_) m hm
  exact ⟨(t.get x).rule,(t.get x).rest,
    lookup_ok (p:=fun y e => checked t.value t.order y e.rule e.rest) (t:=t) ht x (code x) hx⟩

end Table

#print axioms Table.read

end H4.Stacks433.Two.Ground.TopNumbers
end
