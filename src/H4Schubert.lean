import H4BigCell

/-! グラフ座標と既存の OGr の対応。 -/
noncomputable section
namespace H4.Orthogonal.BigCell
open Module Finset
set_option maxHeartbeats 1000000
variable {m n : ℕ} {k : Type} [Field k] {q : Form k n}
abbrev Ambient (m : ℕ) (R : Type) := (Row m → R) × (Row m → R) × (Fin 3 → R)

def form {R : Type} [CommRing R] (v : Ambient m R) :=
  (∑ i, v.1 i * v.2.1 i) + dot v.2.2 v.2.2

/-- 分裂基底。 -/
structure Frame (q : Form k n) (m : ℕ) where
  e : Ambient m k ≃ₗ[k] Vec k n
  split : ∀ v, q (e v) = form v

section Graph
variable {R : Type} [CommRing R] (D : Row m → Row m → R) (W : Row m → Fin 3 → R)

/-- [1 | D | W] の行の一次結合。 -/
def graph : (Row m → R) →ₗ[R] Ambient m R where
  toFun x := (x, fun j => ∑ i, x i * D i j, fun l => ∑ i, x i * W i l)
  map_add' x y := by
    ext <;> simp [add_mul, sum_add_distrib]
  map_smul' c x := by
    ext <;> simp [mul_assoc,mul_sum]

theorem graph_inj : Function.Injective (graph D W) :=
  fun _ _ he => congrArg Prod.fst he

theorem graph_row (i : Row m) :
    graph D W (Pi.single i 1) = (Pi.single i 1,D i,W i) := by
  ext <;> simp [graph,Pi.single_apply,ite_mul]

private theorem skew_sum {ι : Type} (f : ι → ι → R)
    (diag : ∀ i, f i i = 0) (anti : ∀ i j, f i j + f j i = 0) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [sum_insert hi, sum_add_distrib, diag, ih, zero_add, add_zero]
    rw [← sum_add_distrib]
    exact sum_eq_zero fun j _ => anti i j

theorem graph_iso (h : Isotropic D W) (x : Row m → R) :
    form (graph D W x) = 0 := by
  let f := fun i j => x i * x j * (D i j + dot (W i) (W j))
  have zero (i) : f i i = 0 := by simp [f,h.1 i]
  have anti (i j) (hij : i < j) : f i j + f j i = 0 := by
    have e : dot (W j) (W i) = dot (W i) (W j) := by unfold dot; simp only [mul_comm]
    unfold f
    rw [e]
    linear_combination x i * x j * h.2 i j hij
  have ha (i j) : f i j + f j i = 0 := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact anti _ _ lt
    · rw [eq,zero,add_zero]
    · exact (add_comm _ _).trans (anti _ _ gt)
  rw [← skew_sum f zero ha univ]
  simp only [form,graph,LinearMap.coe_mk,AddHom.coe_mk,f,dot,mul_add,sum_add_distrib]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem graph_iso_iff : (∀ x, form (graph D W x) = 0) ↔ Isotropic D W := by
  refine ⟨fun h => ?_,fun h => graph_iso D W h⟩
  have diag (i) : D i i + dot (W i) (W i) = 0 := by
    have e := h (Pi.single i 1)
    rw [graph_row] at e
    simpa [form,Pi.single_apply,ite_mul] using e
  refine ⟨diag,fun i j _ => ?_⟩
  have he := h (Pi.single i 1 + Pi.single j 1)
  rw [map_add,graph_row,graph_row] at he
  have hd : dot (W i + W j) (W i + W j) =
      dot (W i) (W i) + dot (W j) (W j) + 2 * dot (W i) (W j) := by
    simp only [dot, Pi.add_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [form, Prod.fst_add, Prod.snd_add,Pi.add_apply,add_mul,Pi.single_apply,
    ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true,hd] at he
  linear_combination he - diag i - diag j

end Graph

namespace Frame
variable (F : Frame q m) (a : Normal m → k) (b : Along m → k)

def embed := F.e.toLinearMap.comp (graph (dual a b) (w a b))

theorem injective : Function.Injective (F.embed a b) := F.e.injective.comp (graph_inj _ _)

def plane : OGr q (m+1) where
  U := LinearMap.range (F.embed a b)
  dim := by rw [LinearMap.finrank_range_of_inj (F.injective a b)]; simp [Row]
  iso := by
    rintro _ ⟨x,rfl⟩
    exact (F.split _).trans (graph_iso _ _ (isotropic a b) x)

def line : QuadricPoints q := by
  let p : Ambient m k := (Pi.single 0 1,0,0)
  have hn : F.e p ≠ 0 := by
    rw [map_ne_zero_iff _ F.e.injective]
    intro h
    have h' := congrArg (fun v : Ambient m k => v.1 0) h
    simp [p] at h'
  refine ⟨Projectivization.mk k (F.e p) hn,?_⟩
  rw [Projectivization.submodule_mk]
  intro y hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [QuadraticMap.map_smul, F.split,form,p,dot]

theorem contains : F.line.val.submodule ≤ (F.plane a b).U ↔ a = 0 := by
  rw [← contains_iff a b]
  unfold line
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  change (∃ x, F.e (graph (dual a b) (w a b) x) = F.e _) ↔ _
  simp only [EmbeddingLike.apply_eq_iff_eq,graph,LinearMap.coe_mk,AddHom.coe_mk,
    Prod.mk.injEq,Contains,funext_iff,Pi.zero_apply]


/-- B = ⟨f₀,e₁,…,eₘ⟩。 -/
def includeB : (k × (Fin m → k)) →ₗ[k] Ambient m k where
  toFun x := (Fin.cons 0 x.2,Pi.single 0 x.1,0)
  map_add' x y := by
    ext i <;> cases i using Fin.cases <;> simp
  map_smul' c x := by
    ext i <;> cases i using Fin.cases <;> simp

theorem includeB_inj : Function.Injective (includeB (k := k) (m := m)) := by
  intro x y h
  refine Prod.ext ?_ (funext fun i => ?_)
  · simpa [includeB] using congrArg (fun v : Ambient m k => v.2.1 0) h
  · simpa [includeB] using congrArg (fun v : Ambient m k => v.1 i.succ) h

def base : OGr q (m+1) where
  U := LinearMap.range (F.e.toLinearMap.comp includeB)
  dim := by
    rw [LinearMap.finrank_range_of_inj (f := F.e.toLinearMap.comp (includeB (m := m))) (F.e.injective.comp includeB_inj)]
    simp [finrank_prod,add_comm]
  iso := by
    rintro _ ⟨x,rfl⟩
    change q (F.e (includeB x)) = 0
    rw [F.split]
    simp [form,includeB,Pi.single_apply,mul_ite,dot]

theorem mem_base (v : Ambient m k) :
    F.e v ∈ F.base.U ↔ v.1 0 = 0 ∧ (∀ i : Fin m, v.2.1 i.succ = 0) ∧ v.2.2 = 0 := by
  change (∃ x, F.e (includeB x) = F.e v) ↔ _
  simp only [EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨x,rfl⟩
    simp [includeB]
  · rintro ⟨hx,hy,hz⟩
    refine ⟨(v.2.1 0,fun i => v.1 i.succ),Prod.ext ?_ (Prod.ext ?_ hz.symm)⟩
    · funext i; cases i using Fin.cases <;> simp [includeB,hx]
    · funext i; cases i using Fin.cases <;> simp [includeB,hy]

theorem nonorthogonal :
    ¬ F.base.U ≤ LinearMap.ker (q.polarBilin F.line.val.rep) := by
  intro h
  let p : Ambient m k := (Pi.single 0 1,0,0)
  let t : Ambient m k := (0,Pi.single 0 1,0)
  have ht : F.e t ∈ F.base.U := (F.mem_base _).mpr (by simp [t])
  have hp : F.e p ∈ F.line.val.submodule := by
    unfold line; rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _
  have z : q.polarBilin (F.e p) (F.e t) = 0 := by
    rw [Projectivization.submodule_eq] at hp
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hp
    rw [← hc,map_smul,LinearMap.smul_apply, show q.polarBilin F.line.val.rep (F.e t) = 0 from
      h ht,smul_zero]
  change q (F.e p + F.e t) - q (F.e p) - q (F.e t) = 0 at z
  rw [← map_add,F.split,F.split,F.split] at z
  simp [form,p,t,dot,Pi.single_apply] at z

theorem rank_condition :
    m ≤ finrank k ((F.plane a b).U ⊓ F.base.U : Submodule k _) ↔ b = 0 := by
  let g := F.embed a b
  let T := F.base.U.comap g
  let H := LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Row m => k) 0)
  have hT : T ≤ H := by
    intro x hx
    exact ((F.mem_base _).mp hx).1
  have eq : finrank k T = finrank k ((F.plane a b).U ⊓ F.base.U : Submodule k _) := by
    have hi : Function.Injective (g.domRestrict T) := (F.injective a b).comp T.subtype_injective
    rw [← LinearMap.finrank_range_of_inj hi,LinearMap.range_domRestrict]
    unfold T
    rw [Submodule.map_comap_eq]
    rfl
  have dH : finrank k H = m := by
    let f : (Row m → k) →ₗ[k] k := LinearMap.proj 0
    have surj : Function.Surjective f := fun t => ⟨fun _ => t,rfl⟩
    have e := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self] at e
    change 1 + finrank k H = finrank k (Fin (m+1) → k) at e
    rw [show finrank k (Fin (m+1) → k) = m+1 by simp] at e
    omega
  rw [← eq, ← opposite_iff a b]
  constructor
  · intro hd
    have ht := Submodule.eq_of_le_of_finrank_le hT (dH.le.trans hd)
    have h (i : Fin m) := (F.mem_base (graph (dual a b) (w a b) (Pi.single i.succ 1))).mp
      (show Pi.single i.succ (1 : k) ∈ T by
        rw [ht]; change (Pi.single i.succ 1 : Row m → k) 0 = 0; simp)
    simp only [graph_row] at h
    exact ⟨fun i => (h i).2.1,fun i l => congrFun (h i).2.2 l⟩
  · rintro ⟨hd,hw⟩
    have le : H ≤ T := by
      intro x hx
      change x 0 = 0 at hx
      apply (F.mem_base (graph (dual a b) (w a b) x)).mpr
      refine ⟨hx, fun j => ?_,funext fun l => ?_⟩
      · change ∑ i, x i * dual a b i j.succ = 0
        exact sum_eq_zero fun i _ => by cases i using Fin.cases <;> simp [hx,hd]
      · change ∑ i, x i * w a b i l = 0
        exact sum_eq_zero fun i _ => by cases i using Fin.cases <;> simp [hx,hw]
    exact dH.ge.trans (Submodule.finrank_mono le)

/-- 全体での一意性。交点はこのグラフ開集合の原点にある。 -/
theorem unique_point (U : OGr q (m+1)) :
    (F.line.val.submodule ≤ U.U ∧ m ≤ finrank k (U.U ⊓ F.base.U : Submodule k _)) ↔
      U = F.plane 0 0 := by
  have h : F.line.val.submodule ≤ (F.plane 0 0).U ∧
      m ≤ finrank k ((F.plane 0 0).U ⊓ F.base.U : Submodule k _) :=
    ⟨(F.contains _ _).mpr rfl,(F.rank_condition _ _).mpr rfl⟩
  exact ⟨fun hu => (Incidence.opposite F.line F.base F.nonorthogonal).unique hu h,
    fun e => e.symm ▸ h⟩

end Frame
end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.graph_iso_iff
#print axioms H4.Orthogonal.BigCell.Frame.contains
#print axioms H4.Orthogonal.BigCell.Frame.rank_condition
#print axioms H4.Orthogonal.BigCell.Frame.unique_point
end
