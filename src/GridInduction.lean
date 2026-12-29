import RegularSeq
import LineOpen

/-! Induction for two filtrations, and elementary operations on their subquotients. -/
noncomputable section
namespace Kap15.Hilbert.Grid
open Submodule Kap15.Hilbert.Graded Filter
open scoped Pointwise
variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]

variable {s t : Set L} {X Y Z : ℕ → ℕ → Submodule F M}
theorem induction_grid {U : Submodule F M} (hs : s.Finite) (ht : t.Finite) (hu : U.FG)
    (P : (ℕ → ℕ → Submodule F M) → Prop)
    (step : ∀ Y, Stable s t Y → Y ≤ Graded.layer (span F s) (span F t) U →
      (∀ Z, Stable s t Z → Z ≤ Graded.layer (span F s) (span F t) U → Y < Z → P Z) → P Y)
    (hy : Stable s t Y) (hb : Y ≤ Graded.layer (span F s) (span F t) U) : P Y := by
  let X := Graded.layer (span F s) (span F t) U
  let R := ↥(Rees F s t)
  let pkg := fun (Z : ℕ → ℕ → Submodule F M) => pack s t Z
  have mono (Z T : ℕ → ℕ → Submodule F M) (hle : Z ≤ T) : pkg Z ≤ pkg T := by
    apply span_mono
    rintro _ ⟨i,j,u,hu',rfl⟩
    exact ⟨i,j,u,hle i j hu',rfl⟩
  have fg : (pkg X).FG := pack_fg hs ht hu (fun _ _ => le_rfl)
  haveI : IsNoetherianRing R := noeth F hs ht
  let N := pkg X
  haveI : Module.Finite R N := Module.Finite.iff_fg.mpr fg
  haveI : IsNoetherian R N := isNoetherian_of_isNoetherianRing_of_finite R N
  let J := fun Z => (pkg Z).comap N.subtype
  have all (I : Submodule R N) :
      ∀ Z, Stable s t Z → Z ≤ X → J Z = I → P Z := by
    induction I using IsNoetherian.induction with
    | _ I ih =>
      intro Z hz hZ e
      subst I
      apply step Z hz hZ
      intro T ht hT hlt
      refine ih (J T) ?_ T ht hT rfl
      refine ⟨comap_mono (mono _ _ hlt.le),?_⟩
      intro he
      apply hlt.not_ge
      intro i j x hx
      have hm : tag F L i j x ∈ pkg T := tag_mem hx
      have hn : tag F L i j x ∈ N := mono _ _ hT hm
      have hm' : tag F L i j x ∈ pkg Z := he (show (⟨_,hn⟩ : N) ∈ J T from hm)
      exact hz.reflect hm'
  exact all (J Y) Y hy hb rfl


def pre (X Z : ℕ → ℕ → Submodule F M) (a : L) (i j : ℕ) : Submodule F M :=
  X i j ⊓ (Z (i+1) j).comap ((LinearMap.lsmul L M a).restrictScalars F)

def post (X : ℕ → ℕ → Submodule F M) (a : L) (i j : ℕ) : Submodule F M :=
  shifted (fun k => X k j) (LinearMap.lsmul L M a) 1 i

theorem post_apply (X : ℕ → ℕ → Submodule F M) (a : L) (i j : ℕ) :
    post X a (i+1) j = (X i j).map ((LinearMap.lsmul L M a).restrictScalars F) :=
  shifted_apply _ _ 1 _

theorem stable_pre (hx : Stable s t X) (hz : Stable s t Z) (a : L) :
    Stable s t (pre X Z a) where
  left i j := by
    refine Submodule.smul_le.mpr ?_
    intro x hx' z h
    refine ⟨hx.left _ _ (Submodule.smul_mem_smul hx' h.1),?_⟩
    change a • (x • z) ∈ Z (i+1+1) j
    rw [smul_comm]
    exact hz.left _ _ (Submodule.smul_mem_smul hx' h.2)
  right i j := by
    refine Submodule.smul_le.mpr ?_
    intro x hx' z h
    refine ⟨hx.right _ _ (Submodule.smul_mem_smul hx' h.1),?_⟩
    change a • (x • z) ∈ Z (i+1) (j+1)
    rw [smul_comm]
    exact hz.right _ _ (Submodule.smul_mem_smul hx' h.2)

theorem stable_post (hx : Stable s t X) (a : L) :
    Stable s t (post X a) where
  left i j := by
    exact Coherent.shifted (V := span F s) (Y := fun n => X n j) (fun n => hx.left n j)
      (LinearMap.lsmul L M a) 1 i
  right i j := by
    cases i with
    | zero => simp [post,shifted,Submodule.smul_bot]
    | succ i =>
      rw [post_apply,post_apply]
      refine Submodule.smul_le.mpr ?_
      rintro x hx' _ ⟨y,hy',rfl⟩
      exact ⟨x • y,hx.right _ _ (Submodule.smul_mem_smul hx' hy'),smul_comm a x y⟩

theorem stable_sup (hy : Stable s t Y) (hz : Stable s t Z) :
    Stable s t (Y ⊔ Z) where
  left i j := by
    simp only [Pi.sup_apply,Submodule.smul_sup]
    exact sup_le_sup (hy.left _ _) (hz.left _ _)
  right i j := by
    simp only [Pi.sup_apply,Submodule.smul_sup]
    exact sup_le_sup (hy.right _ _) (hz.right _ _)

theorem post_le {a : L} (hx : Stable s t X) (ha : a ∈ span F s) : post X a ≤ X := by
  intro i j
  exact (shifted_le_iff (X := fun n => X n j) (Y := fun n => X n j)
    (LinearMap.lsmul L M a) 1).mpr (fun _ _ h =>
      hx.left _ _ (Submodule.smul_mem_smul ha h)) i

end Kap15.Hilbert.Grid
end
