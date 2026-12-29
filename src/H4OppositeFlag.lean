import H4SchubertTest
import H4SplitDiagonal

/-! A concrete orthogonal flag opposite to the plane used in the test.
Its first six vectors are e₀,f₁,…,f₅ and the seventh is (1,u,0)
in the residual three-space. The upper steps are orthogonal complements. -/
noncomputable section
open Module QuadraticMap
namespace H4.Orthogonal.BigCell.Schubert
set_option maxHeartbeats 760000
variable {k : Type} [Field k] {q : Form k 15} (e : Frame q 5) (u : k)

private def initial : (Fin 7 → k) →ₗ[k] Ambient 5 k where
  toFun x := (Pi.single 0 (x 0),Fin.cons 0 (fun i : Fin 5 => x i.succ.castSucc),
    ![x 6,u * x 6,0])
  map_add' x y := by
    ext i
    · simp [Pi.single_apply]; split <;> simp
    · cases i using Fin.cases <;> simp
    · fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    · simp [Pi.single_apply]
    · cases i using Fin.cases <;> simp
    · fin_cases i <;> simp; ring

private theorem initial_injective : Function.Injective (initial u) := by
  intro x y h
  funext i
  have h0 := congrArg (fun v : Ambient 5 k => v.1 0) h
  have h6 := congrArg (fun v : Ambient 5 k => v.2.2 0) h
  have hi (j : Fin 5) : x j.succ.castSucc = y j.succ.castSucc := by
    simpa [initial] using congrArg (fun v : Ambient 5 k => v.2.1 j.succ) h
  fin_cases i
  · simpa [initial] using h0
  · exact hi 0
  · exact hi 1
  · exact hi 2
  · exact hi 3
  · exact hi 4
  · exact h6

private def vec (j : Fin 7) := e.e (initial u (Pi.single j 1))

private def low (d : ℕ) : Submodule k (Vec k 15) :=
  Submodule.span k (Set.range (fun j : Fin (min d 7) =>
    vec e u (j.castLE (min_le_right _ _))))

private theorem low_mono : Monotone (low e u) := by
  intro a b h
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨j.castLE (min_le_min_right _ h),rfl⟩

private theorem low_dim (d : ℕ) : finrank k (low e u d) = min d 7 := by
  have li : LinearIndependent k (vec e u) :=
    (Pi.linearIndependent_single_one (Fin 7) k).map'
      (e.e.toLinearMap.comp (initial u))
      (LinearMap.ker_eq_bot.mpr (e.e.injective.comp (initial_injective u)))
  exact (finrank_span_eq_card (li.comp (Fin.castLE (min_le_right d 7))
    (Fin.castLE_injective _))).trans (Fintype.card_fin _)

private theorem low_first : low e u 1 = e.line.val.submodule := by
  have h : vec e u 0 = direction e := by
    unfold vec direction
    congr 1
    ext i
    · simp [initial]
    · cases i using Fin.cases <;> simp [initial]
    · fin_cases i <;> simp [initial]
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : i.castLE (min_le_right 1 7) = (0 : Fin 7) := Fin.ext (by change i.val = 0; omega)
    change vec e u (i.castLE (min_le_right _ _)) ∈ _
    rw [hi,h]
    exact (line_iff e _).mp le_rfl
  rw [low_dim,Projectivization.finrank_submodule]
  decide

variable (hu : u ^ 2 = -1)
include hu in
private theorem low_iso (d : ℕ) (x) (h : x ∈ low e u d) : q x = 0 := by
  have sub : low e u d ≤ LinearMap.range (e.e.toLinearMap.comp (initial u)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Pi.single (j.castLE (min_le_right _ _)) 1,rfl⟩
  obtain ⟨t,rfl⟩ := sub h
  change q (e.e (initial u t)) = 0
  rw [e.split]
  simp [initial,form,dot,Pi.single_apply,ite_mul,Fin.sum_univ_succ]
  linear_combination (t 6)^2 * hu

private theorem pairing (x : Fin 7 → k) (b : k × (Fin 5 → k)) :
    q.polarBilin (e.e (initial u x)) (e.e (Frame.includeB b)) =
      x 0 * b.1 + ∑ j : Fin 5, b.2 j * x j.succ.castSucc := by
  rw [polarBilin_apply_apply,polar,← map_add,e.split,e.split,e.split]
  simp [form,dot,initial,Frame.includeB,Fin.sum_univ_succ,Pi.single_apply]

private theorem disjoint_nine :
    Disjoint (LinearMap.BilinForm.orthogonal q.polarBilin (low e u 6)) e.base.U := by
  apply Submodule.disjoint_def.mpr
  rintro _ h ⟨b,rfl⟩
  have hb (i : Fin 6) : (Pi.single i.castSucc (1 : k) : Fin 7 → k) 0 * b.1 +
      ∑ j : Fin 5, b.2 j * (Pi.single i.castSucc (1 : k) : Fin 7 → k) j.succ.castSucc = 0 := by
    rw [← pairing e u]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp h _
      (Submodule.subset_span ⟨i,rfl⟩)
  have h0 : b.1 = 0 := by simpa [Pi.single_apply,Fin.sum_univ_succ] using hb 0
  have ht : b.2 = 0 := by
    funext i
    simpa [Pi.single_apply,mul_ite,h0] using hb i.succ
  rw [show b = 0 from Prod.ext h0 ht,map_zero]

def flag (hu : u ^ 2 = -1) : Levels e where
  step d := if d ≤ 7 then low e u d else LinearMap.BilinForm.orthogonal q.polarBilin (low e u (15-d))
  first := by
    simp only [if_pos (show 1 ≤ 7 by decide)]
    exact low_first e u
  opposite := by
    simp only [if_neg (show ¬ 9 ≤ 7 by decide),show 15-9 = (6 : ℕ) by decide]
    exact disjoint_nine e u
  mono := by
    intro a b h
    by_cases ha : a ≤ 7 <;> by_cases hb : b ≤ 7 <;> simp only [ha,hb,if_pos]
    · exact low_mono e u h
    · intro y hy
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro x hx
      have h₇ := low_iso e u hu 7
      have hx' := low_mono e u (show 15-b ≤ 7 by omega) hx
      have hy' := low_mono e u (show a ≤ 7 by omega) hy
      rw [polarBilin_apply_apply,polar,h₇ _ ((low e u 7).add_mem hx' hy'),h₇ x hx',h₇ y hy']
      simp
    · omega
    · exact LinearMap.BilinForm.orthogonal_le (low_mono e u (show 15-b ≤ 15-a by omega))

theorem flag_rank (hu : u ^ 2 = -1) (hq : q.polarBilin.Nondegenerate) (d : ℕ) (hd : d ≤ 15) :
    finrank k ((flag e u hu).step d) = d := by
  by_cases small : d ≤ 7
  · have he : (flag e u hu).step d = low e u d := if_pos small
    rw [he,low_dim]; omega
  · have he : (flag e u hu).step d =
        LinearMap.BilinForm.orthogonal q.polarBilin (low e u (15-d)) := if_neg small
    rw [he,LinearMap.BilinForm.finrank_orthogonal hq,low_dim]
    simp only [Vec,finrank_pi,Fintype.card_fin]
    omega

theorem meet_opposite_iff (L : Levels e) (p : Shape) (U : OGr q 6) :
    (Meets L p U ∧ 5 ≤ finrank k (U.U ⊓ e.base.U : Submodule k _)) ↔
      p = row ∧ U = e.plane 0 0 := by
  by_cases hp : p = row
  · rw [single_iff L _ ((single_iff_row _).mpr hp),e.unique_point,and_iff_right hp]
  exact iff_of_false (fun h => excludes L p (mt (single_iff_row _).mp hp) U h.1 h.2)
    (fun h => hp h.1)

#print axioms flag_rank
#print axioms meet_opposite_iff
end H4.Orthogonal.BigCell.Schubert
end
