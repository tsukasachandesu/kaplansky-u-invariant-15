import H4EulerProducts
import H4EulerTop

/-!
# 六平面上の補正付き切断が生成する部分群

相対次元 6 の前後を含め任意の回数の切断で閉じていることを示す。
中間段の余次元は負でもよい。最終的な余次元が 2 なら
既に有限表示を与えた部分群に入る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.IncidenceChart H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Euler
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

def productsAt (d : ℤ) : AddSubgroup (Carrier Gr.fiber) :=
  if 0 ≤ d then Cuts.products d.toNat else ⊥

theorem products_nat (d : ℕ) : productsAt d = Cuts.products d := by
  rw [productsAt,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]

def cutGroup (d : ℤ) : AddSubgroup (Carrier Gr.fiber) :=
  productsAt d ⊔ (productsAt (d+3) ⊔ (productsAt (d+6)).map vMap).map vMap

theorem cutGroup_two : cutGroup 2 = representatives := by
  change Cuts.products 2 ⊔ (Cuts.products 5 ⊔ (Cuts.products 8).map vMap).map vMap = _
  exact finite_products

theorem cutGroup_iff {x : Carrier Gr.fiber} {d : ℤ} :
    x ∈ cutGroup d ↔
    ∃ a ∈ productsAt d, ∃ b ∈ productsAt (d+3), ∃ c ∈ productsAt (d+6),
      a + vMap (b + vMap c) = x := by
  constructor
  · intro h
    obtain ⟨a,ha,_,⟨w,hw,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp h
    obtain ⟨b,hb,_,⟨c,hc,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hw
    exact ⟨a,ha,b,hb,c,hc,rfl⟩
  rintro ⟨a,ha,b,hb,c,hc,rfl⟩
  exact AddSubgroup.mem_sup.mpr ⟨a,ha,_,⟨_,
    AddSubgroup.mem_sup.mpr ⟨b,hb,_,⟨_,hc,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem cutGroup_unit : Cuts.correctedWord [] ∈ cutGroup 0 :=
  AddSubgroup.mem_sup_left (show Cuts.correctedWord [] ∈ Cuts.products 0 from
    AddSubgroup.subset_closure ⟨[],rfl,by simp,rfl⟩)

theorem cutGroup_v (d : ℤ) {x : Carrier Gr.fiber} (h : x ∈ cutGroup (d+3)) :
    timesV Gr.fiber x ∈ cutGroup d := by
  obtain ⟨a,ha,b,hb,c,_,rfl⟩ := cutGroup_iff.mp h
  rw [show d+3+3 = d+6 by omega] at hb
  refine cutGroup_iff.mpr ⟨0,(productsAt d).zero_mem,a,ha,b,hb,?_⟩
  change 0 + _ = vMap (a + vMap (b + vMap c))
  have e : vMap (vMap (vMap c)) = 0 := by
    change timesV Gr.fiber (timesV Gr.fiber (timesV Gr.fiber c)) = 0
    rw [Truncated.square]
    change ((0,0,(4 : ℤ) • (0 : CH Gr.fiber 8)) : Carrier Gr.fiber) = 0
    rw [smul_zero]
    rfl
  rw [zero_add,map_add,map_add,map_add vMap b,map_add vMap (vMap b),e,add_zero]

abbrev slice (j : ℕ) := cuts Six.space Six.line (chernData D5.genericModels) j

theorem slice_v (j : ℕ) (x : Carrier Gr.fiber) : slice j (vMap x) = vMap (slice j x) :=
  commutes_v _ (cuts_shift Six.space Six.line (chernData D5.genericModels) j) x

theorem slice_append (i : ℕ) (l : List ℕ) :
    slice (6+i) (Cuts.correctedWord l) = Cuts.correctedWord (l ++ [i]) := by
  rw [slice,← actual_op,Cuts.correctedWord,Cuts.correctedWord,one_step,Cuts.tower,Cuts.tower,
    List.foldl_append]
  rfl

theorem slice_positive (i : ℕ) (hi : 0 < i) {d : ℤ} {x : Carrier Gr.fiber}
    (hx : x ∈ productsAt d) : slice (6+i) x ∈ productsAt (d+i) := by
  by_cases h : 0 ≤ d
  · lift d to ℕ using h
    rw [products_nat] at hx
    rw [← Nat.cast_add,products_nat]
    suffices Cuts.products d ≤ (Cuts.products (d+i)).comap (slice (6+i)) from this hx
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,wt,pos,rfl⟩
    change slice (6+i) (Cuts.correctedWord l) ∈ Cuts.products (d+i)
    rw [slice_append]
    refine AddSubgroup.subset_closure ⟨l++[i],by simp [wt],?_,rfl⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact pos a ha
    rwa [List.mem_singleton.mp ha]
  rw [productsAt,if_neg h,AddSubgroup.mem_bot] at hx
  rw [hx,map_zero]
  exact (productsAt _).zero_mem

theorem cutGroup_positive (i : ℕ) (hi : 0 < i) {d : ℤ} {x : Carrier Gr.fiber}
    (hx : x ∈ cutGroup d) : slice (6+i) x ∈ cutGroup (d+i) := by
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := cutGroup_iff.mp hx
  have u := slice_positive i hi hb
  have v := slice_positive i hi hc
  rw [show d+3+i = d+i+3 by omega] at u
  rw [show d+6+i = d+i+6 by omega] at v
  refine cutGroup_iff.mpr ⟨_,slice_positive i hi ha,_,u,_,v,?_⟩
  simp only [map_add,slice_v]

theorem slice_mem (j : ℕ) {d : ℤ} {x : Carrier Gr.fiber} (hx : x ∈ cutGroup d) :
    slice j x ∈ cutGroup (d+j-6) := by
  rcases lt_trichotomy j 6 with lt | eq | gt
  · rw [slice,below_divided Six.space Six.line Six.charts D5.genericModels
      (show 6 = 6-j+j by omega) (by omega)]
    apply cutGroup_v
    rw [show d+j-6+3 = d-↑(6-j : ℕ)+3 by omega]
    exact divided_closed (fun i => slice (6+i)) cutGroup cutGroup_v cutGroup_positive (6-j) hx
  · subst j
    rw [slice,Hyperplane.top_divided Six.space Six.line Six.charts D5.genericModels,
      show d+↑(6 : ℕ)-6 = d by omega]
    exact (cutGroup d).add_mem hx (cutGroup_v d
      (Hyperplane.topLift_closed (fun i => slice (6+i)) cutGroup cutGroup_v cutGroup_positive hx))
  have e : j = 6+(j-6) := by omega
  rw [show d+j-6 = d+↑(j-6 : ℕ) by omega]
  have hh := cutGroup_positive (j-6) (by omega) hx
  rw [← e] at hh
  exact hh

#print axioms cutGroup_two
#print axioms slice_append
#print axioms slice_mem

end H4.Stacks433.Two.Euler
end
