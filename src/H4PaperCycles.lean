import H4CorrectedTower
import PaperH4
import ThreeVerified

/-!
# 補正 Chow 群のデータを既存の ModEight.CycleData に渡す

係数は既存の ℤ/8 × ℤ/4 × ℤ/2 へ送る。image は全ての係数の張る加法部分群。
旗では式 (8) によって基礎体の項を除いた vγ の係数だけを使う。
-/
noncomputable section
namespace Kap15.CorrectedChow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM QuadricCycle.Chart
open _root_.Kaplansky

def triple (x : Coeff) : ModEight.Triple := (x.a, x.b, x.c)

theorem triple_eq {x y : Coeff} (h : same x y) : triple x = triple y := by
  simp only [triple, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff']
  exact h

theorem triple_add (x y : Coeff) : triple (plus x y) = triple x + triple y := by
  simp [triple,plus]

theorem triple_generated (r t : ℤ) :
    triple (generated r t) = r • ModEight.c2 + t • ModEight.vc5 := by
  ext <;> simp [triple,generated,ModEight.c2,ModEight.vc5,zsmul_eq_mul] <;> ring

variable {E L : Type*}
def spanCoords (base : E → Coeff) : AddSubgroup ModEight.Triple :=
  AddSubgroup.closure (Set.range (fun x => triple (base x)))

theorem mem_spanCoords (base : E → Coeff) (x : E) : triple (base x) ∈ spanCoords base :=
  AddSubgroup.subset_closure ⟨x,rfl⟩

theorem generic_of_seed (base : E → Coeff)
    (hs : ∀ x, ∃ r t, same (base x) (generated r t))
    (w : ModEight.Triple) (hw : w ∈ spanCoords base) : ModEight.Generic w := by
  unfold spanCoords at hw
  induction hw using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x,rfl⟩ := hw
    obtain ⟨r,t,he⟩ := hs x
    exact ⟨r,t,(triple_eq he).trans (triple_generated r t)⟩
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by rw [add_smul,add_smul]; abel⟩
  | neg x _ hx =>
    obtain ⟨a,b,rfl⟩ := hx
    exact ⟨-a,-b,by rw [neg_smul,neg_smul]; abel⟩

private theorem project_span (next : L → Coeff) (B T : AddSubgroup ModEight.Triple)
    (h : ∀ y, ∃ t ∈ T, triple (next y) + (t+t) ∈ B)
    (w) (hw : w ∈ spanCoords next) : ∃ t ∈ T, w + (t+t) ∈ B := by
  unfold spanCoords at hw
  induction hw using AddSubgroup.closure_induction with
  | mem w hw => obtain ⟨y,rfl⟩ := hw; exact h y
  | zero => exact ⟨0,T.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hy⟩ := hy
    refine ⟨a+b,T.add_mem ha hb,?_⟩
    rw [show x + y + (a + b + (a + b)) = x + (a+a) + (y + (b+b)) by abel]
    exact B.add_mem hx hy
  | neg x _ hx =>
    obtain ⟨a,ha,hx⟩ := hx
    refine ⟨-a,T.neg_mem ha,?_⟩
    rw [show -x + (-a + -a) = -(x+(a+a)) by abel]
    exact B.neg_mem hx

universe u
variable {X : Scheme.{0}} [IsIntegral X] {F : Type} [Field F]
    {s : X ⟶ Spec (.of F)} {B N : Type u} {base : B → Coeff} {next : N → Coeff}

theorem Step.project [CharZero F] [LocallyOfFiniteType s] [QuasiCompact s]
    (d : Step s base next)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (hs : QuasiProjective s) (y : N) :
    ∃ z : d.G, let t := triple (shift (d.flag.tail z))
      triple (next y) + (t+t) ∈ spanCoords base := by
  obtain ⟨x,γ,hw⟩ := decompose d.generic y
  have ambient := projectiveAmbient_of_qp _ (quasiProjective_product s d.v hs d.qp)
  obtain ⟨a,b,hz⟩ := Corrected.eq10 res (blowupPreservesQP F) s d.v ambient
    d.C d.D d.ρ d.compat d.projection γ
  obtain ⟨c,z,hu⟩ := decompose d.flag b
  refine ⟨z,?_⟩
  dsimp only
  rw [d.target] at hw
  rw [triple_eq hw, triple_add]
  have e := triple_eq hz
  rw [twice,triple_add,triple_add,triple_eq hu,triple_add] at e
  have m := (spanCoords base).sub_mem
    ((spanCoords base).add_mem (mem_spanCoords base x) (mem_spanCoords base a))
    ((spanCoords base).add_mem (mem_spanCoords base c) (mem_spanCoords base c))
  rw [e] at m
  convert m using 1
  abel

variable (d : Inputs.{u})

/-- 実際の旗に現れる v 倍の係数が張る部分群。 -/
def Inputs.errors (f : K₀ →+* F) (b : Fin 16 → F) : AddSubgroup ModEight.Triple :=
  AddSubgroup.closure {t |
    ∃ _hn : Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r),
    ∃ _hi : IsIntegral (projective b),
    ∃ a : Step (projectBase b) (d.coord f) (d.coord ((algebraMap F (Quad b)).comp f)),
    ∃ z : a.G, t = triple (shift (a.flag.tail z))}

theorem Inputs.shape (f : K₀ →+* F) (b : Fin 16 → F)
    (t : ModEight.Triple) (ht : t ∈ d.errors f b) : ModEight.FlagShape t := by
  suffices ∃ (a : ZMod 4) (c : ZMod 2), t = (0,a+a,c) by
    obtain ⟨a,c,e⟩ := this
    exact ⟨0,a,c,by simpa using e⟩
  unfold errors at ht
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨hn,hi,a,z,rfl⟩ := ht
    have h := flag_even a.parity z
    let n := (a.flag.tail z).b
    have he : n = n/2 + n/2 := by unfold n; omega
    refine ⟨((n/2 : ℤ) : ZMod 4), (a.flag.tail z).c,?_⟩
    exact Prod.ext rfl (Prod.ext ((congrArg (fun i : ℤ => (i : ZMod 4)) he).trans
      (Int.cast_add ..)) rfl)
  | zero => exact ⟨0,0,by simp; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,c,rfl⟩ := hx
    obtain ⟨b,e,rfl⟩ := hy
    exact ⟨a+b,c+e,by ext <;> simp; abel⟩
  | neg x _ hx =>
    obtain ⟨a,c,rfl⟩ := hx
    exact ⟨-a,-c,by ext <;> simp⟩

def Inputs.cycleData (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) :
    ModEight.CycleData where
  image f := spanCoords (d.coord f)
  flag f b := d.errors f b
  seed := generic_of_seed _ d.seed
  isotropic f prior hyp := by
    rcases index_tower prior with h | h
    · exact (hyp (aniso_at_division f h)).elim
    obtain ⟨x,hx⟩ := d.point f prior h hyp
    exact AddSubgroup.subset_closure ⟨x,triple_eq hx⟩
  flag_shape f _ _ b _ := d.shape f b
  project {F} _ f prior idx b hb hn w hw := by
    have := charZero_stage f
    have := properQuadric b
    have := chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
    have hi := (H4Coordinates.projective_integral_open (m := 13) b
      (anisotropic_coeff_ne_zero b hb)).1
    obtain ⟨p,⟨l⟩⟩ := H4Index.indicesWithLast prior hb
    obtain ⟨data⟩ := d.extend f prior idx b hb p l (p.brauerFlags prior)
    have h (y : d.M₂ ((algebraMap F (Quad b)).comp f)) :
        ∃ t ∈ d.errors f b, triple (d.coord _ y) + (t+t) ∈ spanCoords (d.coord f) := by
      obtain ⟨z,hz⟩ := data.project res (qp_quadric b) y
      exact ⟨_, AddSubgroup.subset_closure ⟨hn,hi,data,z,rfl⟩, hz⟩
    obtain ⟨t,ht,he⟩ := project_span _ _ _ h w hw
    exact ⟨0,t,ht,by simpa using he⟩

#print axioms Step.project
#print axioms Inputs.cycleData
end Kap15.CorrectedChow

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2

theorem h4_of_corrected_cycles (d : Kap15.CorrectedChow.Inputs)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) : H4 :=
  h4_of_cycle_data (d.cycleData res)

theorem fifteen_of_corrected_cycles (d : Kap15.CorrectedChow.Inputs)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0}) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  of_last (h4_of_corrected_cycles d res)

#print axioms h4_of_corrected_cycles
#print axioms fifteen_of_corrected_cycles
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
end
