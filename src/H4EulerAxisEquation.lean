import H4EulerAxisBasis

/-!
# 等方直線における最後の切断

指定した方向、相手の軸、長さ 1 の法線を残して十二本を切る。
等方方程式は X₀Y₀ + Z₀² だけになり、X₀ が単元の点で Y₀ は二重の切断になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.AxisCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.Work.T17 H4.Orthogonal H4.Orthogonal.BigCell QuadraticMap
attribute [local instance] noethStage stageIntegral rootsChar
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable (e : Adapted f)

def simple : List V := [1,2,3,4,5,7,8,9,10,11,13,14]
def cuts : List V := simple ++ [12]
def mult (i : V) : ℕ := if i = 12 then 2 else 1
def atIndex (i : V) : V := if i = 12 then 6 else i

theorem mem_simple : ∀ i : V, i ∈ simple ↔ i ≠ 0 ∧ i ≠ 6 ∧ i ≠ 12 := by decide
theorem mem_cuts : ∀ i : V, i ∈ cuts ↔ i ≠ 0 ∧ i ≠ 6 := by decide
theorem positive : ∀ i : V, 0 < mult i := by decide
theorem product : (cuts.map mult).prod = 2 := by decide

abbrev quadratic (f : K₀ →+* F) (b : F →+* R) := Double.extended (a:=coeff f) b

theorem three_axes (b : F →+* R) (x : V → R)
    (h : ∀ i ∈ simple, coords e b x i = 0) :
    x = coords e b x 0 • (b ∘ direction e) + coords e b x 12 • (b ∘ Double.normal e) +
      coords e b x 6 • (b ∘ Double.mate e) := by
  apply coords_inj e b
  obtain ⟨hx,hy,hz⟩ := bases e b
  unfold coords at *
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,hx,hy,hz]
  funext i
  by_cases h0 : i = 0
  · subst i
    simp
  by_cases h6 : i = 6
  · subst i
    simp
  by_cases h12 : i = 12
  · subst i
    simp
  rw [h i ((mem_simple i).mpr ⟨h0,h6,h12⟩)]
  simp [h0,h6,h12]

theorem evaluate_three (b : F →+* R) (x y z : R) :
    quadratic f b (x • (b ∘ direction e) + z • (b ∘ Double.normal e) +
      y • (b ∘ Double.mate e)) = x*y + z^2 := by
  have h := Double.on_ring e b
  have hy : quadratic f b (b ∘ Double.mate e) = 0 := by
    rw [quadratic,Double.base_diag,Double.mate,e.split]
    simp [form,BigCell.dot]
  have hzy : polar (quadratic f b) (b ∘ Double.normal e) (b ∘ Double.mate e) = 0 := by
    rw [quadratic,Double.base_polar,polar,Double.mate,Double.normal,← map_add,e.split,e.split,e.split]
    simp [form,BigCell.dot]
  have hx : quadratic f b (b ∘ direction e) = 0 := h.1
  have hz : quadratic f b (b ∘ Double.normal e) = 1 := h.2.1
  have hxy : polar (quadratic f b) (b ∘ direction e) (b ∘ Double.mate e) = 1 :=
    (polar_comm _ _ _).trans h.2.2.1
  have hxz : polar (quadratic f b) (b ∘ direction e) (b ∘ Double.normal e) = 0 :=
    (polar_comm _ _ _).trans h.2.2.2
  rw [QuadraticMap.map_add (quadratic f b),QuadraticMap.map_add (quadratic f b),polar_add_left]
  simp only [QuadraticMap.map_smul (quadratic f b),polar_smul_left,polar_smul_right,hx,hy,hz,hxy,hxz,hzy,smul_eq_mul]
  ring

theorem residual (b : F →+* R) (x : V → R) (iso : quadratic f b x = 0)
    (h : ∀ i ∈ simple, coords e b x i = 0) :
    coords e b x 0 * coords e b x 6 + coords e b x 12 ^ 2 = 0 :=
  (evaluate_three e b _ _ _).symm.trans ((congrArg (quadratic f b) (three_axes e b x h)).symm.trans iso)

#print axioms residual

theorem quadratic_map (b : F →+* R) (j : R →+* S) (x : V → R) :
    quadratic f (j.comp b) (j ∘ x) = j (quadratic f b x) := by
  simp only [quadratic,Double.extended,weightedSumSquares_apply,smul_eq_mul,
    Function.comp_apply,RingHom.comp_apply,map_sum,map_mul]

theorem residual_mod (b : F →+* R) (x : V → R) (iso : quadratic f b x = 0)
    (I : Ideal R) (h : ∀ i ∈ simple, coords e b x i ∈ I) :
    coords e b x 0 * coords e b x 6 + coords e b x 12 ^ 2 ∈ I := by
  let j := Ideal.Quotient.mk I
  have h' : ∀ i ∈ simple, coords e (j.comp b) (j ∘ x) i = 0 := by
    intro i hi
    rw [← coords_map,Function.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i hi)
  have z := residual e (j.comp b) (j ∘ x) (by rw [quadratic_map,iso,map_zero]) h'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← coords_map] at z
  rw [map_add,map_mul,map_pow]
  exact z

theorem double_cut (b : F →+* R) (x : V → R) (iso : quadratic f b x = 0)
    (u : IsUnit (coords e b x 0)) (I : Ideal R) (h : ∀ i ∈ simple, coords e b x i ∈ I) :
    I ⊔ Ideal.span {coords e b x 6} = I ⊔ Ideal.span {coords e b x 12 ^ 2} := by
  have hm := residual_mod e b x iso I h
  generalize coords e b x 0 = a at *
  generalize coords e b x 6 = c at *
  generalize coords e b x 12 ^ 2 = z at *
  apply le_antisymm <;> apply sup_le le_sup_left <;> rw [Ideal.span_singleton_le_iff_mem]
  · have hh : a * c ∈ I ⊔ Ideal.span {z} := by
      rw [← add_sub_cancel_right (a*c) z]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hm) (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨v,rfl⟩ := u
    simpa using (I ⊔ Ideal.span {z}).mul_mem_left (↑v⁻¹) hh
  rw [← add_sub_cancel_left (a*c) z]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hm)
    (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))

section
variable {K : Type} [Field K]

theorem through (b : F →+* K) (x : V → K) (iso : quadratic f b x = 0)
    (nz : ∃ i, x i ≠ 0) (h : ∀ j ∈ cuts, coords e b x (atIndex j) = 0) :
    coords e b x 0 ≠ 0 ∧ x = coords e b x 0 • (b ∘ direction e) ∧
    ∀ j ∈ cuts, coords e b x j = 0 := by
  have he : ∀ i ∈ simple, coords e b x i = 0 := by
    intro i hi
    obtain ⟨h0,h6,h12⟩ := (mem_simple i).mp hi
    simpa only [atIndex,if_neg h12] using h i ((mem_cuts i).mpr ⟨h0,h6⟩)
  have h6 : coords e b x 6 = 0 := h 12 (by decide)
  have h12 := residual e b x iso he
  rw [h6,mul_zero,zero_add,sq_eq_zero_iff] at h12
  have hx := three_axes e b x he
  rw [h6,h12,zero_smul,zero_smul,add_zero,add_zero] at hx
  refine ⟨?_,hx,?_⟩
  · intro bad
    obtain ⟨i,hi⟩ := nz
    rw [bad,zero_smul] at hx
    exact hi (congrFun hx i)
  intro i hi
  by_cases h12' : i = 12
  · rwa [h12']
  exact he i ((mem_simple i).mpr ⟨((mem_cuts i).mp hi).1,((mem_cuts i).mp hi).2,h12'⟩)

end

#print axioms double_cut
#print axioms through

end H4.Stacks433.Two.Ground.AxisCut
end
