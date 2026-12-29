import H4TowerIndependent

/-! # 下の次数と合わせた生成

直和の第一成分を基底から作り、第二成分は T 倍から四つの変数項を引く。
最後に X₀=1 を使う。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}

variable (h : Ready w N)


theorem atOne_head {M : Submodule (R q) (I → R q)} {y : Fin 5 → I → A q}
    (eq : ∑ i, xi q i • y i = T q • x) (hx : atOne q I x ∈ M)
    (each : ∀ i : Fin 4, atOne q I (y i.succ) ∈ M) :
    atOne q I (y 0) ∈ M := by
  have e := congrArg (atOne q I) eq
  rw [Fin.sum_univ_succ,map_add,map_smulₛₗ,specialize_xi_zero,one_smul,map_sum,
    map_smulₛₗ] at e
  have ht := M.smul_mem (specialize q (T q)) hx
  have hu : ∑ i : Fin 4, atOne q I (xi q i.succ • y i.succ) ∈ M := by
    apply M.sum_mem
    intro i _
    rw [map_smulₛₗ]
    exact M.smul_mem _ (each i)
  rw [←e] at ht
  have hw := M.sub_mem ht hu
  rwa [add_sub_cancel_right] at hw

def Reaches (w : I → ℕ) (N : Submodule (A q) (I → A q))
    (M : Submodule (R q) (I → R q)) (n : ℤ) : Prop :=
  ∀ x ∈ forms w N n, atOne q I x ∈ M

variable {M : Submodule (R q) (I → R q)} (old : Reaches w N M (n-1))

include h old

theorem Ready.reach_zero {x : I → A q} (hx : x ∈ forms w N n)
    (he : read q I x = 0) : atOne q I x ∈ M := by
  obtain ⟨y,hy,fy,rfl⟩ := expand_forms h.quad h.graded h.minimal h.sep hx.1 hx.2 he
  rw [map_sum]
  apply M.sum_mem
  intro i _
  rw [map_smulₛₗ]
  exact M.smul_mem _ (old (y i) ⟨hy i,fy i⟩)

theorem Ready.reach_congr {x y : I → A q} (hx : x ∈ forms w N n)
    (hy : y ∈ forms w N n) (e : read q I x = read q I y)
    (hy' : atOne q I y ∈ M) : atOne q I x ∈ M := by
  have hh := h.reach_zero old ((forms w N n).sub_mem hx hy) (by rw [map_sub,e,sub_self])
  rw [map_sub] at hh
  have h' := M.add_mem hh hy'
  rwa [sub_add_cancel] at h'

variable {U : Submodule K (level w N n)} [Fintype J] (b : Basis J K U)
    (base : ∀ j, atoms b j ∈ M)
include base

theorem Ready.reach_first (v : level w N n) (hv : v ∈ U) :
    atOne q I (rep v) ∈ M := by
  let z : U := ⟨v,hv⟩
  let r := b.repr z
  let y := ∑ j, r j • rep (b j).val
  have hy : y ∈ forms w N n := (forms w N n).sum_mem
    (fun j _ => (forms w N n).smul_mem _ (rep_mem _))
  have e : read q I y = v.val := by
    have he := congrArg (fun u : U => u.val.val) (b.sum_repr z)
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at he
    simpa only [y,map_sum,map_smul,rep_read] using he
  refine h.reach_congr old (rep_mem v) hy ((rep_read _).trans e.symm) ?_
  unfold y
  rw [map_sum]
  apply M.sum_mem
  intro j _
  rw [← IsScalarTower.algebraMap_smul (A q) (r j),map_smulₛₗ]
  exact M.smul_mem _ (base j)

theorem Ready.reach_second (st : ∀ i : Fin 4, ∀ v ∈ U, h.action n i.succ v ∈ U)
    (v : level w N n) (hv : v ∈ U) : atOne q I (rep (h.action n 0 v)) ∈ M := by
  obtain ⟨y,hy,fy,eq⟩ := expand_T h.quad h.graded h.minimal h.sep (rep_mem v).1 (rep_mem v).2
  have read_y (i) : read q I (y i) = (h.action n i v).val := read_coeff eq i
  have each (i : Fin 4) : atOne q I (y i.succ) ∈ M :=
    h.reach_congr old (x:=y i.succ) (y:=rep (h.action n i.succ v))
      ⟨hy _,fy _⟩ (rep_mem _) ((read_y i.succ).trans (rep_read (h.action n i.succ v)).symm)
      (h.reach_first old b base _ (st i v hv))
  apply h.reach_congr old (y:=y 0) (rep_mem (h.action n 0 v)) ⟨hy 0,fy 0⟩
    ((rep_read (h.action n 0 v)).trans (read_y 0).symm)
  exact atOne_head eq (h.reach_first old b base v hv) each

theorem Ready.reach_all (st : ∀ i : Fin 4, ∀ v ∈ U, h.action n i.succ v ∈ U)
    (full : PairSpans (h.action n 0) U ⊤) : Reaches w N M n := by
  intro x hx
  let v : level w N n := ⟨read q I x,x,hx,rfl⟩
  obtain ⟨a,ha,d,hd,e⟩ := full v trivial
  have eq : read q I (rep a + rep (h.action n 0 d)) = read q I x := by
    rw [map_add,rep_read,rep_read]
    exact congrArg Subtype.val e
  refine h.reach_congr old hx ((forms w N n).add_mem (rep_mem a) (rep_mem _)) eq.symm ?_
  rw [map_add]
  exact M.add_mem (h.reach_first old b base a ha) (h.reach_second old b base st d hd)

#print axioms Ready.reach_first
#print axioms Ready.reach_all
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
