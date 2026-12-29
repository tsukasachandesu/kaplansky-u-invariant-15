import SeqInduction

/-! Generic injectivity in high degrees, by Noetherian induction. -/
noncomputable section
namespace Kap15.Hilbert
open Filter Submodule
open scoped Pointwise

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]
variable {V : Submodule F L} {X Y Z : ℕ → Submodule F M}

def shifted (Y : ℕ → Submodule F M) (f : M →ₗ[L] M) (d n : ℕ) : Submodule F M :=
  if d ≤ n then (Y (n-d)).map (f.restrictScalars F) else ⊥

theorem shifted_apply (Y : ℕ → Submodule F M) (f : M →ₗ[L] M) (d n : ℕ) :
    shifted Y f d (n+d) = (Y n).map (f.restrictScalars F) := by
  simp [shifted]

theorem Coherent.sup (hy : Coherent V Y) (hz : Coherent V Z) : Coherent V (Y ⊔ Z) := by
  intro i
  simp only [Pi.sup_apply,Submodule.smul_sup]
  exact sup_le_sup (hy i) (hz i)

theorem Coherent.shifted (hy : Coherent V Y) (f : M →ₗ[L] M) (d : ℕ) :
    Coherent V (Hilbert.shifted Y f d) := by
  intro n
  by_cases h : d ≤ n
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [shifted_apply,show n+d+1=n+1+d by omega,shifted_apply]
    refine Submodule.smul_le.mpr ?_
    rintro x hx _ ⟨y,hy',rfl⟩
    exact ⟨x • y,hy _ (Submodule.smul_mem_smul hx hy'),map_smul f x y⟩
  · rw [Hilbert.shifted,if_neg h,Submodule.smul_bot]
    exact bot_le

theorem shifted_le_iff (f : M →ₗ[L] M) (d : ℕ) :
    shifted X f d ≤ Y ↔ ∀ n z, z ∈ X n → f z ∈ Y (n+d) := by
  constructor
  · intro h n z hz
    have he := h (n+d)
    rw [shifted_apply] at he
    exact he ⟨z,hz,rfl⟩
  · intro h n
    unfold shifted
    split
    · rintro _ ⟨z,hz,rfl⟩
      change f z ∈ Y n
      simpa only [Nat.sub_add_cancel (by assumption : d ≤ n)] using h _ _ hz
    · exact bot_le

def EventuallyRegular (X Y : ℕ → Submodule F M) (a : L) : Prop :=
  ∀ᶠ n in atTop, ∀ z ∈ X n, a • z ∈ Y (n+2) → z ∈ Y n

theorem Coherent.scalar {a : L} (hy : Coherent V Y) {d : ℕ} (ha : a ∈ V^d) :
    Hilbert.shifted Y (LinearMap.lsmul L M a) d ≤ Y :=
  (shifted_le_iff _ _).mpr fun n z hz => hy.pow n d (Submodule.smul_mem_smul ha hz)

def back (X Y : ℕ → Submodule F M) (a : L) (n : ℕ) : Submodule F M :=
  X n ⊓ (Y (n+2)).comap ((LinearMap.lsmul L M a).restrictScalars F)

theorem coherent_back (hx : Coherent V X) (hy : Coherent V Y) (a : L) :
    Coherent V (back X Y a) := by
  intro n
  refine Submodule.smul_le.mpr ?_
  intro x hx' z hz
  refine ⟨hx n (Submodule.smul_mem_smul hx' hz.1),?_⟩
  change a • (x • z) ∈ Y (n+1+2)
  rw [smul_comm,show n+1+2=n+2+1 by omega]
  exact hy _ (Submodule.smul_mem_smul hx' hz.2)

theorem regular_split {a t : L} (hx : Coherent V X) (hy : Coherent V Y) (ht : t ∈ V^2)
    (h1 : EventuallyRegular X (back X Y a) t)
    (h2 : EventuallyRegular X (Y ⊔ shifted X (LinearMap.lsmul L M a) 2) t) :
    EventuallyRegular X Y t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h1
  obtain ⟨P,hP⟩ := eventually_atTop.mp h2
  refine eventually_atTop.mpr ⟨max (N+2) P,?_⟩
  intro n hn z hz he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hs := hP (i+2) (by omega) z hz (show t • z ∈ _ from
    (le_sup_left : Y (i+2+2) ≤ Y (i+2+2) ⊔ shifted X (LinearMap.lsmul L M a) 2 (i+2+2)) he)
  rw [Pi.sup_apply, shifted_apply] at hs
  obtain ⟨u,hu,v,⟨w,hw,rfl⟩,rfl⟩ := mem_sup.mp hs
  change t • (u + a • w) ∈ Y _ at he
  rw [smul_add,smul_comm t a] at he
  have hu' : t • u ∈ Y (i+2+2) := by
    exact hy.pow _ 2 (Submodule.smul_mem_smul ht hu)
  have hw' := hN i (by omega) w hw ⟨hx.pow _ 2 (Submodule.smul_mem_smul ht hw),
    show a • (t • w) ∈ Y (i+2+2) from by simpa only [add_sub_cancel_left] using (Y _).sub_mem he hu'⟩
  exact add_mem hu hw'.2


theorem generic_regular {I : Type} (l : Filter I) (p : I → L)
    (hv : V.FG) {U : Submodule F M} (hu : U.FG) (hp : ∀ i, p i ∈ V^2)
    (hy : Coherent V Y) (hb : ∀ n, Y n ≤ V^n • U)
    (detect : ∀ Z : ℕ → Submodule F M, Coherent V Z →
      ¬(∀ᶠ n in atTop, V^n • U ≤ Z n) →
      ∀ᶠ i in l, ∃ n, ∃ z ∈ V^n • U, p i • z ∉ Z (n+2)) :
    ∀ᶠ i in l, EventuallyRegular (fun n => V^n • U) Y (p i) := by
  let X := fun n : ℕ => V^n • U
  have hx : Coherent V X := coherent_powers _ _
  apply seq_induction hv hu (fun T => ∀ᶠ i in l, EventuallyRegular X T (p i)) _ hy hb
  intro Z hz hZ ih
  by_cases h : ∀ᶠ n in atTop, X n ≤ Z n
  · exact Eventually.of_forall fun i => h.mono fun _ hn _ hu' _ => hn hu'
  by_cases e : ∃ i, ¬ EventuallyRegular X Z (p i) ∧
      ∃ n, ∃ z ∈ X n, p i • z ∉ Z (n+2)
  · obtain ⟨i,hi,n,z,hz',hne⟩ := e
    have h1 : Z < back X Z (p i) := by
      refine ⟨fun j v h => ⟨hZ _ h,hz.pow _ 2 (Submodule.smul_mem_smul (hp i) h)⟩,?_⟩
      intro le
      exact hi (Eventually.of_forall fun j v hv' he => le j ⟨hv',he⟩)
    have h2 : Z < Z ⊔ shifted X (LinearMap.lsmul L M (p i)) 2 := by
      refine ⟨le_sup_left,fun le => hne ?_⟩
      exact (shifted_le_iff _ _).mp (sup_le_iff.mp le).2 n z hz'
    have hp' := ih _ (coherent_back hx hz (p i)) (fun _ => inf_le_left) h1
    have hq' := ih _ (hz.sup (hx.shifted _ _)) (show Z ⊔ shifted X (LinearMap.lsmul L M (p i)) 2 ≤ X from sup_le hZ (hx.scalar (hp i))) h2
    exact (hp'.and hq').mono fun j hj => regular_split hx hz (hp j) hj.1 hj.2
  · exact (detect Z hz h).mono fun i hi => Classical.byContradiction fun hreg => e ⟨i,hreg,hi⟩

end Kap15.Hilbert
end
