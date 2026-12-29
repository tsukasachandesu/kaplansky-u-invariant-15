import H4A4Piece
import H4Segre

/-! # 延長した座標が射を分離することを普遍性から示す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

namespace Clearing
variable {π : Y ⟶ P} {i : P ⟶ X} {L : Line Y} {b : Direction p (π ≫ₘ i) L}
    {α β : T ⟶ Y} {ι : Type} {V : ι → P.Opens} {F : ι → Frame p n}

theorem equal_on_chart (rep : Work.T06.represents p i π L b)
    (w : α ≫ₘ π = β ≫ₘ π) (G : Frame p n) (h : ∀ z : T, i (π (α z)) ∈ G.V)
    (s : Same (Homogeneous.read α (G.entries b)) (Homogeneous.read β (G.entries b))) :
    α = β := by
  have e : α ≫ₘ π ≫ₘ i = (α ≫ₘ π) ≫ₘ i := (Category.assoc ..).symm
  obtain ⟨d,hd⟩ := G.pull_direction b α e h
  apply (rep T (α ≫ₘ π) _ d).unique
  · exact ⟨rfl,hd⟩
  · exact ⟨w.symm,G.fits d b β (by rw [← Category.assoc,← w]) h ((hd.rows e G).trans s)⟩

variable {N : ℕ} {u : Family Y N} {t : ι → Family Y n}

theorem restrict_rows (a : ι)
    (scale : ∀ z : Y, π z ∈ V a → ∃ c : (LocalRing z)ˣ, ∀ j, t a j z = c.val * (F a).entries b j z)
    (α : T ⟶ Y) (h : ∀ z : T, π (α z) ∈ V a) :
    Same (Homogeneous.read α (t a)) (Homogeneous.read α ((F a).entries b)) := by
  intro z
  obtain ⟨c,hc⟩ := scale _ (h z)
  refine ⟨Units.map (α.stalkMap z).hom c,fun j => ?_⟩
  rw [Homogeneous.read,hc,map_mul]
  rfl

theorem separate (rep : Work.T06.represents p i π L b)
    (sub : ∀ a, V a ≤ i ⁻¹ᵁ (F a).V) (cov : ∀ y : P, ∃ a, y ∈ V a)
    (scale : ∀ a (z : Y), π z ∈ V a → ∃ c : (LocalRing z)ˣ, ∀ j, t a j z = c.val * (F a).entries b j z)
    (e : ι × Fin (n+1) → Fin (N+1)) (ue : ∀ a j, u (e (a,j)) = t a j)
    (f : Y ⟶ projectiveSpace k N) (hs : Same u (std f))
    (w : α ≫ₘ π = β ≫ₘ π) (v : α ≫ₘ f = β ≫ₘ f) : α = β := by
  have local_eq {Z : Scheme.{0}} (a : ι) (r s : Z ⟶ Y) (eq : r ≫ₘ π = s ≫ₘ π)
      (ef : r ≫ₘ f = s ≫ₘ f) (h : ∀ z : Z, π (r z) ∈ V a) : r = s := by
    apply equal_on_chart rep eq (F a) (fun z => sub a (h z))
    have h' : ∀ z : Z, π (s z) ∈ V a := by
      intro z
      change (s ≫ₘ π) z ∈ V a
      rw [← eq]
      exact h z
    refine (restrict_rows a (scale a) r h).symm.trans (Same.trans ?_ (restrict_rows a (scale a) s h'))
    have hr := hs.base r
    have ht := hs.base s
    rw [std_read,ef] at hr
    rw [std_read] at ht
    intro z
    obtain ⟨c,hc⟩ := (hr.trans ht.symm) z
    refine ⟨c,fun j => ?_⟩
    have hj := hc (e (a,j))
    unfold Homogeneous.read at hj
    rw [ue] at hj
    exact hj
  let O (a : ι) := (α ≫ₘ π) ⁻¹ᵁ V a
  let 𝒰 := T.openCoverOfIsOpenCover O (by
    apply top_unique
    exact fun z _ => TopologicalSpace.Opens.mem_iSup.mpr (cov (π (α z))))
  apply 𝒰.hom_ext
  intro a
  exact local_eq a _ _ (by rw [Category.assoc,Category.assoc,w])
    (by rw [Category.assoc,Category.assoc,v]) (fun z => z.property)

end Clearing
#print axioms Clearing.separate

end H4.Stacks433.Cotangent
end
