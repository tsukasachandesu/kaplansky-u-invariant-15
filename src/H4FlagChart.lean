import H4ChartCycle

/-! e₀ を含む部分空間に沿う開集合上の入射射影と交点公式。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Product.Moving
open H4.LM.BaseChange MvPolynomial
namespace H4.Orthogonal.BigCell
namespace FlagChart
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable (m : ℕ) (k : Type) [Field k]

/-- x₀=1 の直線。残りの x、z、残りの y を座標とし、y₀ は二次式で決まる。 -/
abbrev QRing := MvPolynomial (Fin m ⊕ Normal m) k
abbrev FRing := MvPolynomial (Fin m) (Ring m k)
abbrev Q : Scheme.{0} := Spec (CommRingCat.of (QRing m k))
abbrev Fl : Scheme.{0} := Spec (CommRingCat.of (FRing m k))

def point : Q m k :=
  (⟨idealOfVars _ _,prime_variables _ _⟩ : PrimeSpectrum (QRing m k))

/-- 各行の z と y₁,…,yₘ。 -/
def tail (i : Row m) : Normal m → Ring m k :=
  let a : Normal m → Ring m k := fun l => C (X l)
  let b : Along m → Ring m k := X
  Sum.elim (w a b i) (fun j => dual a b i j.succ)

theorem tail_zero (j : Normal m) : tail m k 0 j = C (X j) := by
  cases j <;> simp [tail,w]

/-- [1,u₁,…,uₘ] で行を合成し、直線を読む。 -/
def coords : (Fin m ⊕ Normal m) → FRing m k :=
  Sum.elim X (fun j => C (tail m k 0 j) + ∑ i : Fin m, X i * C (tail m k i.succ j))

def proj : QRing m k →+* FRing m k :=
  eval₂Hom (C.comp (C.comp C)) (coords m k)

def p : Fl m k ⟶ Q m k := Spec.map (CommRingCat.ofHom (proj m k))
def r : Fl m k ⟶ affine m k := Spec.map (CommRingCat.ofHom C)
def s : affine m k ⟶ Fl m k := Spec.map (CommRingCat.ofHom constantCoeff)

theorem section_r : s m k ≫ r m k = 𝟙 _ := by
  unfold s r
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : (constantCoeff : FRing m k →+* Ring m k).comp C = RingHom.id _ := by
    apply RingHom.ext; intro z; simp
  rw [e]
  exact Spec.map_id _

private theorem dropTerm {S : Type} [CommRing S] (I : Ideal S) (x y : S)
    (h : x + y ∈ I) (hy : y ∈ I) : x ∈ I := (I.add_mem_iff_left hy).mp h

theorem equations (P : Ideal (FRing m k)) :
    idealOfVars _ _ ≤ P.comap (proj m k) ↔
      (pointIdeal m k).comap constantCoeff ≤ P := by
  rw [idealOfVars, Ideal.span_le,Set.range_subset_iff]
  change (∀ i, (proj m k) (X i) ∈ P) ↔ _
  simp only [proj,coe_eval₂Hom,eval₂_X]
  constructor
  · intro h
    have hu (i : Fin m) : X i ∈ P := h (.inl i)
    have ha : pointIdeal m k ≤ P.comap C := by
      rw [pointIdeal,Transverse.first,Ideal.map_le_iff_le_comap,idealOfVars,Ideal.span_le,
        Set.range_subset_iff]
      intro j
      have e := h (.inr j)
      change C (tail m k 0 j) + ∑ i : Fin m, X i * C (tail m k i.succ j) ∈ P at e
      rw [tail_zero] at e
      have hm : (∑ i : Fin m, X i * C (tail m k i.succ j)) ∈ P :=
        P.sum_mem fun i _ => P.mul_mem_right _ (hu i)
      change C (C (X j)) ∈ P
      exact dropTerm (S := FRing m k) P (C (C (X j)))
        (∑ i : Fin m, X i * C (tail m k i.succ j)) e hm
    have hv : idealOfVars (Fin m) (Ring m k) ≤ P :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr hu)
    rw [Transverse.vars_ker] at hv
    intro z hz
    have hd : z - C (constantCoeff z) ∈ P := hv (by
      rw [RingHom.mem_ker,map_sub,constantCoeff_C,sub_self])
    exact (sub_add_cancel z (C (constantCoeff z))) ▸ P.add_mem hd (ha hz)
  · intro h i
    apply h
    rw [Ideal.mem_comap]
    rcases i with i|j
    · simp [coords]
    · simp [coords,tail_zero]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j))

theorem fiber :
    p m k ⁻¹' closure ({point m k} : Set (Q m k)) =
      closure {s m k (incidencePt m k)} := by
  ext z
  change PrimeSpectrum.comap (proj m k) z ∈
      closure ({⟨idealOfVars _ _,_⟩} : Set (PrimeSpectrum (QRing m k))) ↔
    z ∈ closure ({PrimeSpectrum.comap (constantCoeff : FRing m k →+* Ring m k)
      ⟨pointIdeal m k,_⟩} : Set (PrimeSpectrum (FRing m k)))
  rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.closure_singleton]
  exact equations m k (PrimeSpectrum.asIdeal z)

/-- 射影 p の座標がグラフの張る直線から出ること。 -/
theorem read_line {S : Type} [CommRing S] (f : FRing m k →+* S) :
    let x : Row m → S := Fin.cons 1 (fun i => f (X i))
    let D := fun i j => f (C (dual (fun l : Normal m => (C (X l) : Ring m k))
      (fun l : Along m => X l) i j))
    let W := fun i l => f (C (w (fun l : Normal m => (C (X l) : Ring m k))
      (fun l : Along m => X l) i l))
    let v := graph D W x
    (∀ i : Fin m, v.1 i.succ = f (proj m k (X (.inl i)))) ∧
    (∀ l, v.2.2 l = f (proj m k (X (.inr (.inl l))))) ∧
    (∀ j : Fin m, v.2.1 j.succ = f (proj m k (X (.inr (.inr j))))) := by
  dsimp only
  refine ⟨fun i => ?_,fun l => ?_,fun j => ?_⟩ <;>
    simp [graph,Fin.sum_univ_succ,proj,coords,tail,map_sum]

/-- 標準開集合の点に関して、実際の二つのスキーム射の合成を計算する。 -/
theorem point_image :
    Flag.corr (p m k) (r m k) (Finsupp.single (point m k) 1) =
      Finsupp.single (incidencePt m k) 1 := by
  have hs : IsClosedImmersion (s m k) := by
    apply IsClosedImmersion.spec_of_surjective
    exact fun a => ⟨C a,constantCoeff_C _ _⟩
  rw [Flag.corr,AddMonoidHom.comp_apply,pull_single,one_smul,fiber,
    Flag.components_of_generic isGenericPoint_closure]
  have he := pushCycle_section (r m k) (s m k) (section_r m k) (Finsupp.single (incidencePt m k) 1)
  rw [pushCycle_closed (s m k),Finsupp.mapDomain_single] at he
  exact he

/-- 入射で得たサイクルと補完 Schubert サイクルの交点。 -/
theorem incidence_intersection (N : ℕ) :
    euler (pointIdeal m k) (oppositeIdeal m k) N •
      productCycle (𝟙 (affine m k)) (𝟙 (affine m k))
        (Flag.corr (p m k) (r m k) (Finsupp.single (point m k) 1))
        (Finsupp.single (schubertPt m k) 1) = Finsupp.single (originPt m k) 1 := by
  rw [point_image,cycle_intersection]

end FlagChart
end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.FlagChart.read_line
#print axioms H4.Orthogonal.BigCell.FlagChart.incidence_intersection
end
