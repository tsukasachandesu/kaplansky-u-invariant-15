import H4Eq10Frame
import H4Eq10Rule
import H4Eq10Local

/-! # 斉次切断に対する局所微分の判定 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing H4.LM H4.LM.Bertini
open H4.Generic.Cycles H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.LocalCut
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000
variable {μ σ ι k : Type} [Field k] {X : Scheme.{0}} {L : Line X} {s : μ → Values X}
open MvPolynomial
namespace LinearRows
variable (D : LinearRows k μ σ ι) (p : X ⟶ Spec (.of k))

def sections (s : μ → Values X) (b : σ → k) (l : ι) : Values X :=
  fun z => D.run (κ p z) (fun i => s i z) (κ p z ∘ b) l

theorem germ (U : X.Opens) (f : μ → Γ(X,U)) (b : σ → k) (z : X) (hz : z ∈ U)
    (u : (LocalRing z)ˣ) (e : ∀ i, X.presheaf.germ U z hz (f i) = s i z * u.val) (l : ι) :
    (X.presheaf.germ U z hz).hom (D.run (scalars p U) f (scalars p U ∘ b) l) =
      D.sections p s b l z * u.val := by
  rw [D.map,germ_scalars]
  have eq : (X.presheaf.germ U z hz).hom ∘ (scalars p U ∘ b) = κ p z ∘ b := by
    funext i
    exact DFunLike.congr_fun (germ_scalars p U z hz) (b i)
  rw [eq,show (X.presheaf.germ U z hz).hom ∘ f = fun i => s i z * u.val from funext e,
    D.scale]
  rfl

theorem regular [Fintype μ] (hs : ∀ i, L.IsSection (s i)) (b : σ → k) (l : ι) :
    L.IsSection (D.sections p s b l) := by
  intro x
  obtain ⟨U,hx,_,f,hf⟩ := frame hs x ⊤ trivial
  exact ⟨U.1,hx,D.run (scalars p U.1) f (scalars p U.1 ∘ b) l,
    fun z hz => D.germ p _ _ _ z hz _ (hf z hz) l⟩

theorem at_chart [Fintype ι] [Smooth p] [CharZero k] {j : μ} (h : D.full j)
    (U : X.affineOpens) (f : μ → Γ(X,U.1)) (hf : f j = 1)
    (e : ∀ (z : X) (hz : z ∈ U.1), ∃ u : (LocalRing z)ˣ, ∀ i,
      X.presheaf.germ U.1 z hz (f i) = s i z * u.val) :
    ∃ P : PA σ k, P ≠ 0 ∧ ∀ b : σ → k, eval b P ≠ 0 →
      ∀ z ∈ U.1, (∀ l, ¬ IsUnit (D.sections p s b l z)) →
        Free (fun l => D.sections p s b l z) := by
  let := (scalars p U.1).toAlgebra
  have : Algebra.Smooth k Γ(X,U.1) := smooth_scalars p U
  obtain ⟨P,hP,hg⟩ := affine (k:=k) (D.polynomials f) (D.moving h f hf)
  refine ⟨P,hP,fun b hb z hz hn => ?_⟩
  let := (X.presheaf.germ U.1 z hz).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨z,hz⟩
  let M := (U.2.primeIdealOf ⟨z,hz⟩).asIdeal.primeCompl
  obtain ⟨u,hu⟩ := e z hz
  let t := fun l => eval (algebraMap k Γ(X,U.1) ∘ b) (D.polynomials f l)
  have he (l : ι) : algebraMap Γ(X,U.1) (LocalRing z) (t l) = D.sections p s b l z * u.val := by
    unfold t
    rw [eval_ground]
    exact D.germ p _ _ _ z hz u hu l
  apply Free.scale u _ he
  apply Independent.localize M (hg b hb)
  intro l
  change IsLocalRing.residue _ (algebraMap Γ(X,U.1) (LocalRing z) (t l)) = 0
  rw [he,map_mul,(residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr (hn l)),zero_mul]

#print axioms at_chart
end LinearRows
end H4.Stacks433.Eq10.Transverse
end
