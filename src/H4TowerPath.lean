import H4TowerCoefficient
import H4FlagIndices

/-! # 旗上で起きる最初の降下の失敗
どの体、どの二次形式、どの余次元 2 の素点に問題が残るかを
もとの ChartPath の分解を保って取り出す。旗を取り替えない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.IncidenceChart
open H4.LM H4.LM.BaseChange H4Coordinates H4Coordinates.Cuts QuadricCycle.Chart
open H4.Work.T10 H4.Work.T10.Family
namespace H4.Tower
local infixr:80 " ≫ₚ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
attribute [local instance] noethStage H4.Work.T09.Direct.integral_model

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (g : F →+* E)


theorem onto_id (m : ℤ) : Onto f (RingHom.id F) m := by
  let g := RingHom.id F
  have e : modelMap f g (k:=f) rfl = 𝟙 (model f) := by
    apply pullback.hom_ext
    · change _ ≫ₚ proj f = _ ≫ₚ proj f
      rw [map_proj,Category.id_comp]
      change proj f ≫ₚ Spec.map (𝟙 (CommRingCat.of F)) = proj f
      rw [Spec.map_id,Category.comp_id]
    · change _ ≫ₚ forget f = _ ≫ₚ forget f
      rw [map_forget,Category.id_comp]
  intro y
  refine ⟨y,?_⟩
  obtain ⟨z,hz⟩ := cl_surj m y.val
  rw [←hz]
  change cl m (pullCycle (modelMap f g (k:=f) rfl) z) = cl m z
  rw [e]
  exact congrArg (cl m) (Finsupp.ext fun t => pull_pre (𝟙 _) z t)

variable {f g}
theorem Onto.trans {L : Type} [Field L] {h : E →+* L} {m : ℤ}
    (u : Onto f g m) (v : Onto (g.comp f) h m) : Onto f (h.comp g) m := by
  intro y
  obtain ⟨b,hb⟩ := v y
  obtain ⟨a,ha⟩ := u b
  exact ⟨a,by rw [← baseRes_comp,ha]; exact hb⟩

/-- The class can be taken to be a single prime of the affine chart. -/
theorem one_bad {n : ℕ} (a : Fin (n+8) → F) (ha : ∀ i, a i ≠ 0)
    [Fact (∀ t : ChartFrac F (n+5), t^2 ≠ radicand (m:=n+5) a + 0*t)]
    (m : ℤ) (bad : ¬ Onto f (algebraMap F (Chart (m:=n+5) a)) m) :
    Aniso (extForm a (parameter f)) ∧
      ∃ t : testScheme f a, Order.coheight t = 2 ∧ prime 2 t ≠ 0 ∧
        prime 0 t ≠ 0 ∧ (2 : ℤ) • prime 0 t = 0 := by
  have := charZero_stage f
  have := (projective_integral_open (m:=n+5) a ha).1
  have h2 : ¬ Onto f (algebraMap F (Chart (m:=n+5) a)) 2 :=
    fun yes => bad (onto_mod f _ ((onto_iff_two f a ha).mpr yes) m)
  unfold Onto at h2
  rw [not_forall] at h2
  obtain ⟨y,hy⟩ := h2
  obtain ⟨hi,z,hz,_⟩ := failure f a ha 2 y hy
  refine ⟨hi,?_⟩
  have hn : ¬ AffineTwoZeroAt 2 (testScheme f a) := by
    intro hh
    apply hz
    obtain ⟨w,hw,he⟩ := z.property
    rw [←he]
    change cl 2 w ∈ (⊥ : AddSubgroup (CH (testScheme f a) 2))
    exact Low.of_primes _ w (fun t ht => hh t (hw t ht))
  unfold AffineTwoZeroAt at hn
  push Not at hn
  obtain ⟨t,ht,hp⟩ := hn
  refine ⟨t,ht,hp,?_,twice_test f a ha 0 ⟨prime 0 t,_,Low.single_hom (k:=2) (by simpa using ht),rfl⟩⟩
  intro e
  apply hp
  change reduce 2 (prime 0 t) = 0
  rw [e,map_zero]

/-- Retain the prefix, the actual chart, and the suffix of the path. -/
def BadChart (f : K₀ →+* F) (g : F →+* E) (ds : List ℕ) (m : ℤ) : Prop :=
  ∃ (K : Type) (_ : Field K) (u : F →+* K) (pre post : List ℕ)
    (n : ℕ) (a : Fin (n+8) → K) (_ha : ∀ i, a i ≠ 0)
    (_ : Fact (∀ t : ChartFrac K (n+5), t^2 ≠ radicand (m:=n+5) a + 0*t))
    (v : Chart (m:=n+5) a →+* E),
    ds = pre ++ (n+8)::post ∧ ChartPath F K u pre ∧
    ChartPath (Chart (m:=n+5) a) E v post ∧
    g = (v.comp (algebraMap K (Chart (m:=n+5) a))).comp u ∧
    ¬ Onto (u.comp f) (algebraMap K (Chart (m:=n+5) a)) m ∧
    Aniso (extForm a (parameter (u.comp f))) ∧
    ∃ t : testScheme (u.comp f) a, Order.coheight t = 2 ∧ prime 2 t ≠ 0 ∧
      prime 0 t ≠ 0 ∧ (2 : ℤ) • prime 0 t = 0

theorem bad_chart {ds : List ℕ} (p : ChartPath F E g ds)
    (bound : ∀ d ∈ ds, 8 ≤ d) {m : ℤ} (bad : ¬ Onto f g m) :
    BadChart f g ds m := by
  induction p with
  | nil => exact (bad (onto_id f m)).elim
  | @cons K L _ _ k a ha hn v ds rest ih =>
    have base : 5 ≤ k := by have := bound (k+3) (by simp); omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' base
    let u := algebraMap K (Chart (m:=n+5) a)
    by_cases here : Onto f u m
    · have later : ¬ Onto (u.comp f) v m := fun h => bad (here.trans h)
      obtain ⟨M,i,w,pre,post,b,c,hc,hnc,t,es,hpre,hpost,eq,fail,pr⟩ :=
        ih (fun i hi => bound i (List.mem_cons_of_mem _ hi)) later
      refine ⟨M,i,w.comp u,(n+8)::pre,post,b,c,hc,hnc,t,?_,.cons a ha hpre,hpost,?_,fail,pr⟩
      · rw [es]; rfl
      · rw [eq]; rfl
    · exact ⟨K,inferInstance,RingHom.id K,[],ds,n,a,ha,hn,v,rfl,.nil _,rest,rfl,
        here,one_bad a ha m here⟩

#print axioms onto_id
#print axioms one_bad
#print axioms bad_chart
end H4.Tower
end
