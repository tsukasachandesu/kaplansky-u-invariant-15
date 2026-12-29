import H4Height
import H4BrauerFlags
import WeakTowers

/-! Both orders of the flags with exact division heights. We start with the
specified extension F → Quad b, and base change the first path along the
three steps of the 15-form to obtain the second path. -/
noncomputable section
namespace Kap15.H4Index
open H4.IndexReduction PfTenKNEvenCliffordBaseChange

variable {F L E T : Type} [Field F] [Field L] [Field E] [Field T]

/-- At reachable fields the two possible heights are 7 and 6. -/
def height (f : K₀ →+* F) : ℕ := by
  classical
  exact if NoZeroDivisors (EvenAlg (coeff f)) then 7 else 6

theorem initial (f : K₀ →+* F) : 6 ≤ height f := by
  unfold height
  split <;> decide

theorem exactHeight {f : K₀ →+* F} (hist : Reached F f) :
    Exact F (height f) (EvenAlg (coeff f)) := by
  have := charZero_stage f
  unfold height
  split
  · obtain ⟨hf,hd,_⟩ := Index.cliffordEven_finrank_and_center (n := 7) _ (coeff_ne f)
    have : Nontrivial (EvenAlg (coeff f)) :=
      Module.nontrivial_of_finrank_pos (R := F) (by rw [hd]; decide)
    exact .division hd
  · rename_i hn
    obtain ⟨D,_,_,_,_,_,hd,⟨e⟩⟩ := (index_tower hist).resolve_left hn
    exact .equiv e (.matrix (.division hd))

theorem height_three [NeZero (2 : E)] {a : Fin 15 → E} {c : Fin 9 → E}
    {i : ℕ} (h : Exact E i (EvenAlg a)) (hc : ∀ k, c k ≠ 0)
    (s : SplitsThree (m := 8) a c) (hd : NoZeroDivisors (OddEven (n := 4) c)) :
    i = 4 := by
  let : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨hf,hr,_⟩ := Index.cliffordEven_finrank_and_center (n := 4) c hc
  have : Nontrivial (OddEven (n := 4) c) :=
    Module.nontrivial_of_finrank_pos (R := E) (by rw [hr]; decide)
  obtain ⟨e⟩ := s
  apply h.unique
  exact .equiv ((evenEquivOfIsometry e).trans (diagonalThreePlanes (m := 8) c (hc 0)))
    (.matrix (.matrix (.matrix (.division hr))))

variable {f : K₀ →+* F} {b : Fin 16 → F} [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)]

/-- These are data on actual paths, including the map between the two end
fields. No numerical reduction conditions are fields of this structure. -/
structure Indices (f : K₀ →+* F) (b : Fin 16 → F)
    [Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)] where
  L : Type
  [fieldL : Field L]
  E : Type
  [fieldE : Field E]
  T : Type
  [fieldT : Field T]
  g : Quad b →+* L
  u : F →+* E
  v : E →+* T
  j : L →+* T
  square : ∀ x, j (g (algebraMap F (Quad b) x)) = v (u x)
  K : ℕ → ℕ
  q : ℕ → ℕ
  s : ℕ → ℕ
  kRun : Run (g.comp (algebraMap F (Quad b))) [16,14,12,10] (coeff f) K
  tail : Run g [14,12,10] (coeff ((algebraMap F (Quad b)).comp f)) (fun r => K (r+1))
  qRun : Run u [15,13,11] (coeff f) q
  sRun : Run v [16,14,12,10] (fun k => u (coeff f k)) s
  c : Fin 9 → E
  cnz : ∀ k, c k ≠ 0
  split : SplitsThree (m := 8) (fun k => u (coeff f k)) c
  div : NoZeroDivisors (OddEven (n := 4) c)

attribute [instance] Indices.fieldL Indices.fieldE Indices.fieldT

/-- A factorization of the specified map d.v, ending in the specified field d.T. -/
structure Indices.LastChart (d : Indices f b) where
  M : Type
  [fieldM : Field M]
  r : d.E →+* M
  t : M →+* d.T
  first : ChartPath d.E M r [16,14,12]
  eq : d.v = t.comp r
  ten : Fin 10 → M
  nz : ∀ i, ten i ≠ 0
  iso : Chart (m := 7) ten ≃+* d.T
  onBase : ∀ x, iso (algebraMap M (Chart (m := 7) ten) x) = t x
  lastPath : ChartPath M d.T t [10]
  split16 : SplitsThree (m := 9) (fun k => r (d.u (b k))) ten

attribute [instance] Indices.LastChart.fieldM

/-- Keep the residual ten-form of b when constructing the first flag. -/
private theorem firstThree [NeZero (2 : F)] (nz : ∀ k, b k ≠ 0) :
    ∃ (N : Type) (_ : Field N) (p : Quad b →+* N) (z : Fin 10 → N),
      ChartPath (Quad b) N p [14,12] ∧ (∀ k, z k ≠ 0) ∧
      SplitsThree (m := 9) (fun k => p (algebraMap F (Quad b) (b k))) z := by
  have fact : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) := hn
  have : NeZero (2 : Chart (m := 13) b) :=
    NeZero.nat_of_injective (n := 2) (algebraMap F (Chart (m := 13) b)).injective
  obtain ⟨c,hc,e⟩ := chart_residual (m := 13) b nz
  obtain ⟨N,_,p,z,hp,hz,⟨u⟩⟩ := Nine.two_steps (m := 9) c hc
  obtain ⟨v⟩ := e.map p
  exact ⟨N,inferInstance,p,z,hp,hz,⟨v.trans (u.prod (QuadraticMap.IsometryEquiv.refl _))⟩⟩

set_option maxHeartbeats 1900000 in
/-- Keep the four hyperbolic planes over the very same field that carries
the first run. The last chart of the other run is retained as well. -/
theorem indicesWithFour (hist : Reached F f) (hb : Aniso b) :
    ∃ d : Indices f b, Nonempty d.LastChart ∧
      ∃ z : Fin 8 → d.L, (∀ k, z k ≠ 0) ∧
        Nonempty ((Diag (fun i => d.g (algebraMap F (Quad b) (b i)))).IsometryEquiv
          (addPlane (addPlane (addPlane (addPlane (Diag z)))))) := by
  have := charZero_stage f
  let a := coeff f
  let w := algebraMap F (Quad b)
  have : CharZero (Quad b) := (RingHom.charZero_iff w.injective).mp inferInstance
  have nz := anisotropic_coeff_ne_zero b hb
  obtain ⟨N,_,p,z,hp,hz,hzsplit⟩ := firstThree (b := b) nz
  obtain ⟨E,_,u,c,hq,hc,split,hd⟩ := q_flag (coeff_ne f) (index_tower hist)
  have : CharZero E := (RingHom.charZero_iff u.injective).mp inferInstance
  have fact : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) := hn
  have pre : ChartPath F N (p.comp w) [16,14,12] := .cons (m := 13) b nz hp
  have := pre.neTwo
  obtain ⟨M,_,i,r,hr,sq⟩ := pre.base_change u
  have := hr.neTwo
  let y := fun k => i (z k)
  have hy : ∀ k, y k ≠ 0 := fun k => (map_ne_zero i).mpr (hz k)
  have := chart_field (m := 7) z hz
  have := chart_field (m := 7) y hy
  let L := Chart (m := 7) z
  let T := Chart (m := 7) y
  let t := algebraMap M T
  let g := (algebraMap N L).comp p
  let v := t.comp r
  have endL : ChartPath N L (algebraMap N L) [10] := .cons (m := 7) z hz (.nil _)
  have endT : ChartPath M T t [10] := .cons (m := 7) y hy (.nil _)
  have tail : ChartPath (Quad b) L g [14,12,10] := hp.trans endL
  have hs : ChartPath E T v [16,14,12,10] := hr.trans endT
  obtain ⟨j,_,hj⟩ := chart_embedding (m := 7) i z
  have square (x : F) : j (g (w x)) = v (u x) :=
    (hj (p (w x))).trans (congrArg t (sq x))
  have split16 : SplitsThree (m := 9) (fun k => r (u (b k))) y := by
    have eq : (fun k => r (u (b k))) = (fun k => i (p (w (b k)))) :=
      funext fun k => (sq _).symm
    rw [eq]
    exact hzsplit.map i
  have start := exactHeight hist
  obtain ⟨i,hi,step⟩ := oddStep (n := 7) (m := 13) a (coeff_ne f) start b nz
  obtain ⟨kt,hkt,tk⟩ := run tail (coeff_ne (w.comp f)) hi
  let K (r : ℕ) : ℕ := Nat.casesOn r (height f) kt
  have head : Run (g.comp w) [16,14,12,10] a K := by
    refine .cons (m := 13) b nz start ?_ tk
    change Change 16 (height f) (kt 0)
    rw [hkt]
    exact step
  obtain ⟨q,_,tq⟩ := run hq (coeff_ne f) start
  obtain ⟨s,_,ts⟩ := run hs (a := fun k => u (a k)) (fun k => (map_ne_zero u).mpr (coeff_ne f k))
    tq.finish
  let d : Indices f b := ⟨L,E,T,g,u,v,j,square,K,q,s,head,tk,tq,ts,c,hc,split,hd⟩
  obtain ⟨z₈,h₈,⟨last⟩⟩ := chart_residual (m := 7) z hz
  obtain ⟨three⟩ := hzsplit.map (algebraMap N L)
  let idH := QuadraticMap.IsometryEquiv.refl (PfTenKNWittSplitting.hyperbolicPlane L)
  refine ⟨d,⟨⟨M,r,t,hr,rfl,y,hy,RingEquiv.refl _,fun _ => rfl,endT,split16⟩⟩,z₈,h₈,?_⟩
  exact ⟨three.trans (((last.prod idH).prod idH).prod idH)⟩

/-- Construct the two runs together, retaining the same last quadric in both orders. -/
theorem indicesWithLast (hist : Reached F f) (hb : Aniso b) :
    ∃ d : Indices f b, Nonempty d.LastChart := by
  obtain ⟨d,hl,_⟩ := indicesWithFour hist hb
  exact ⟨d,hl⟩

theorem indices (hist : Reached F f) (hb : Aniso b) : Nonempty (Indices f b) := by
  obtain ⟨d,_⟩ := indicesWithLast hist hb
  exact ⟨d⟩

namespace Indices
variable (d : Indices f b)

theorem Kstart : d.K 0 = d.q 0 := d.kRun.start.unique d.qRun.start

theorem start (hist : Reached F f) : d.K 0 = height f :=
  d.kRun.start.unique (exactHeight hist)

theorem first (hist : Reached F f) (hb : Aniso b) :
    d.K 1 = height ((algebraMap F (Quad b)).comp f) :=
  d.tail.start.unique (exactHeight (.extend hist b hb))

theorem fourth : Exact d.L (d.K 4) (EvenAlg (fun k => d.g (algebraMap F (Quad b) (coeff f k)))) :=
  d.kRun.finish

theorem sStart : d.s 0 = d.q 3 := d.sRun.start.unique d.qRun.finish

theorem qEnd : d.q 3 = 4 := by
  have := charZero_stage f
  have := d.qRun.path.neTwo
  exact height_three d.qRun.finish d.cnz d.split d.div

theorem Kstep (r : ℕ) (hr : r < 4) : Reduction (16-2*r) (d.K r) (d.K (r+1)) := by
  have h := (d.kRun.change r hr).reduction
  have eq : [16,14,12,10][r]'hr = 16 - 2*r := by interval_cases r <;> rfl
  rwa [eq] at h

theorem qStep (r : ℕ) (hr : r < 3) : Reduction (15-2*r) (d.q r) (d.q (r+1)) := by
  have h := (d.qRun.change r hr).reduction
  have eq : [15,13,11][r]'hr = 15 - 2*r := by interval_cases r <;> rfl
  rwa [eq] at h

/-- Includes the last 10-variable extension. The Flags field uses r < 3. -/
theorem sStep (r : ℕ) (hr : r < 4) : Reduction (16-2*r) (d.s r) (d.s (r+1)) := by
  have h := (d.sRun.change r hr).reduction
  have eq : [16,14,12,10][r]'hr = 16 - 2*r := by interval_cases r <;> rfl
  rwa [eq] at h

theorem sThird : d.s 3 = 4 := by
  have h0 := d.sStart.trans d.qEnd
  have h1 : d.s 1 = 4 := ((d.sStep 0 (by decide)).keep (by rw [h0]; decide)).trans h0
  have h2 : d.s 2 = 4 := ((d.sStep 1 (by decide)).keep (by rw [h1]; decide)).trans h1
  exact ((d.sStep 2 (by decide)).keep (by rw [h2]; decide)).trans h2

theorem sLast : d.s 4 = 4 ∨ (d.s 4 = 3 ∧ Nonempty (Drop 10 4 3)) := by
  have t : Change 10 (d.s 3) (d.s 4) := d.sRun.change 3 (by decide)
  rw [d.sThird] at t
  rcases t with h | ⟨h,w⟩
  · exact .inl h
  · have he : d.s 4 = 3 := by omega
    rw [he] at w
    exact .inr ⟨he,w⟩

/-- Recover the existing Brauer comparisons using the very paths of the runs. -/
theorem brauerFlags (hist : Reached F f) (d : Indices f b) : H4Brauer.Flags f b := by
  have := charZero_stage f
  let p := d.g.comp (algebraMap F (Quad b))
  have hp := d.kRun.path
  have := d.qRun.path.neTwo
  obtain ⟨M,_,r,t,hr,ht,eq⟩ := ChartPath.split (ds := [16,14,12]) (es := [10]) d.sRun.path
  have := hr.neTwo
  have s := d.split.map r
  have sq (x : F) : d.j (p x) = t (r (d.u x)) := (d.square x).trans (DFunLike.congr_fun eq _)
  refine ⟨d.L,inferInstance,d.g,d.tail.path,hp,flag_bound_of_reached hist hp,?_⟩
  apply (H4Brauer.restriction_iff _ _).mpr
  refine ⟨M,d.T,inferInstance,inferInstance,r.comp d.u,t,d.j,(fun k => r (d.c k)),
    d.qRun.path.trans hr,ht,sq,(fun k => (map_ne_zero r).mpr (d.cnz k)),
    residual_nine d.c d.cnz d.div hr,s,?_⟩
  have he : (fun k => d.j (p (coeff f k))) = (fun k => t (r (d.u (coeff f k)))) :=
    funext fun k => sq _
  rw [he]
  exact s.map t

#print axioms Kstep
#print axioms qStep
#print axioms sStep
#check indicesWithFour
#print axioms indicesWithFour
#print axioms indicesWithLast
#print axioms indices
end Indices
end Kap15.H4Index
end
