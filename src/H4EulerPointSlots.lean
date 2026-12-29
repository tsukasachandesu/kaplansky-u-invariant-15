import H4EulerPointScales

/-!
# 六本の直線に課す 63 個の超平面条件

第 i 列には X の非対角五成分、最後の三成分のうち二つ、Y の第 i 行以降を課す。
最後に Y の対角を切り、各段で三成分の残った一つを重複度二で消す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
abbrev Col := Fin 6
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/-- 引数は列、行の順。extra i 0 の切断だけはパラメータと異なる。 -/
inductive Slot where
  | left (i j : Col)
  | right (i j : Col)
  | extra (i : Col) (k : Fin 3)
  deriving DecidableEq

namespace Slot
def col : Slot → Col
  | left i _ | right i _ | extra i _ => i

def weight : Slot → ℕ
  | extra _ 0 => 2
  | _ => 1

theorem positive (a : Slot) : 0 < a.weight := by
  unfold weight
  split <;> decide

def linear : List Slot := (List.finRange 6).flatMap fun i =>
  (((List.finRange 6).filter fun j => j ≠ i).map (left i)) ++
  [extra i 1,extra i 2] ++ (((List.finRange 6).filter fun j => i < j).map (right i))

def squares : List Slot := (List.finRange 6).map (fun i => extra i 0)
def all : List Slot := linear ++ squares

theorem in_left (i j : Col) : left i j ∈ linear ↔ j ≠ i := by
  simp [linear]
theorem in_right (i j : Col) : right i j ∈ linear ↔ i < j := by
  simp [linear]
theorem in_extra (i : Col) (k : Fin 3) : extra i k ∈ linear ↔ k ≠ 0 := by
  fin_cases k <;> simp [linear]
theorem in_square (i : Col) : extra i 0 ∈ squares := by simp [squares]
theorem extra_all (i : Col) (k : Fin 3) : extra i k ∈ all := by
  by_cases e : k = 0
  · rw [e]; exact List.mem_append_right _ (in_square _)
  exact List.mem_append_left _ ((in_extra i k).mpr e)

theorem left_all (i j : Col) (h : j ≠ i) : left i j ∈ all :=
  List.mem_append_left _ ((in_left i j).mpr h)
theorem right_all (i j : Col) (h : i < j) : right i j ∈ all :=
  List.mem_append_left _ ((in_right i j).mpr h)

theorem nodup : all.Nodup := by decide

theorem count : ∀ i : Col, (all.map col).count i = 5 + (8-i.val) := by decide

theorem multiplicity : (all.map weight).prod = 64 := by decide

#print axioms nodup
#print axioms count
#print axioms multiplicity
end Slot

structure Column (R : Type) where
  x : Col → R
  y : Col → R
  z : Fin 3 → R

variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}

namespace Column
def mul (t : R) (u : Column R) : Column R :=
  ⟨fun i => t * u.x i,fun i => t * u.y i,fun i => t * u.z i⟩
def map (g : R →+* S) (u : Column R) : Column S :=
  ⟨fun i => g (u.x i),fun i => g (u.y i),fun i => g (u.z i)⟩
def axis (R : Type) [CommRing R] (i : Col) : Column R :=
  ⟨fun j => if j = i then 1 else 0,0,0⟩
def pair (d : Fin 3 → R) (u v : Column R) :=
  (∑ i, (u.x i * v.y i + u.y i * v.x i)) + 2 * ∑ i, d i * u.z i * v.z i
def quad (d : Fin 3 → R) (u : Column R) :=
  (∑ i, u.x i * u.y i) + ∑ i, d i * u.z i ^ 2
end Column

namespace Scales
variable (c : Scales f) (r : F →+* R)
def read (v : V → R) : Column R := ⟨c.X r v,c.Y r v,fun j => v (last j)⟩
def write (u : Column R) : V → R := c.vector r u.x u.y u.z
def rest (f : K₀ →+* F) (r : F →+* R) (k : Fin 3) := r (coeff f (last k))
@[simp] theorem read_write (u : Column R) : c.read r (c.write r u) = u := by
  simp [read,write]
@[simp] theorem write_read (v : V → R) : c.write r (c.read r v) = v := by
  apply c.ext r <;> simp [read,write]
theorem read_map (g : R →+* S) (v : V → R) :
    c.read (g.comp r) (g ∘ v) = Column.map g (c.read r v) := by
  simp only [read,Column.map]
  congr 1 <;> funext i <;> simp [X,Y]
theorem read_mul (t : R) (v : V → R) :
    c.read r (t • v) = Column.mul t (c.read r v) := by
  simp only [read,Column.mul]
  congr 1 <;> funext i <;> simp [X,Y] <;> ring
theorem write_mul (t : R) (u : Column R) :
    c.write r (Column.mul t u) = t • c.write r u := by
  calc
    _ = c.write r (c.read r (t • c.write r u)) := by rw [read_mul,read_write]
    _ = _ := c.write_read r _
end Scales

namespace Slot

def param (a : Slot) (u : Column R) : R := match a with
  | left _ j => u.x j
  | right _ j => u.y j
  | extra _ j => u.z j

def eqn (a : Slot) (u : Column R) : R := match a with
  | extra i 0 => u.y i
  | a => a.param u

omit [CommRing R] in
theorem eqn_linear (a : Slot) (h : a ∈ linear) (u : Column R) : a.eqn u = a.param u := by
  cases a with
  | left | right => rfl
  | extra i k =>
    have e := (in_extra i k).mp h
    fin_cases k <;> first | rfl | exact (e rfl).elim

theorem weight_linear (a : Slot) (h : a ∈ linear) : a.weight = 1 := by
  cases a with
  | left | right => rfl
  | extra i k =>
    have e := (in_extra i k).mp h
    fin_cases k <;> first | rfl | exact (e rfl).elim

theorem param_map (a : Slot) (g : R →+* S) (u : Column R) : a.param (u.map g) = g (a.param u) := by
  cases a <;> rfl
theorem param_mul (a : Slot) (t : R) (u : Column R) : a.param (u.mul t) = t * a.param u := by
  cases a <;> rfl
theorem eqn_map (a : Slot) (g : R →+* S) (u : Column R) : a.eqn (u.map g) = g (a.eqn u) := by
  cases a with
  | left | right => rfl
  | extra i k => fin_cases k <;> rfl
theorem eqn_mul (a : Slot) (t : R) (u : Column R) : a.eqn (u.mul t) = t * a.eqn u := by
  cases a with
  | left | right => rfl
  | extra i k => fin_cases k <;> rfl
end Slot

#print axioms Scales.write_mul

end H4.Stacks433.Two.Ground.PointCut
end
