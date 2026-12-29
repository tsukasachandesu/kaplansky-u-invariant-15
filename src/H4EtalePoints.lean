import H4LowCover
import H4SurfaceBranches
import H4SplitPoint

/-! # 平坦な基底変換の成分と、特殊化先の茎の極小素イデアル
ファイバー内で異なる点が特殊化しないことだけを使う。無限代数拡大も含む。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04.Surface
namespace H4.Etale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
variable {X W : Scheme.{0}} {u v t : W} {x : X}

theorem van_le (a : u ⤳ t) (b : v ⤳ t) :
    vanishing a ≤ vanishing b ↔ u ⤳ v := by
  let A : PrimeSpectrum (LocalRing t) := ⟨vanishing a,inferInstance⟩
  let B : PrimeSpectrum (LocalRing t) := ⟨vanishing b,inferInstance⟩
  refine (PrimeSpectrum.le_iff_specializes A B).trans ?_
  rw [← (W.fromSpecStalk t).isEmbedding.toIsInducing.specializes_iff]
  exact iff_of_eq (congrArg₂ (fun i j : W => i ⤳ j) (at_point a) (at_point b))

variable (p : W ⟶ X) [Flat p] [∀ x, T1Space (p.fiber x)]

omit [Flat p] in
theorem single_specialization (a : u ⤳ t) (e : p u = p t) : u = t := by
  obtain ⟨i,rfl⟩ := (p.range_fiberι (p t)).ge (show u ∈ p ⁻¹' {p t} from e)
  obtain ⟨j,hj⟩ := (p.range_fiberι (p t)).ge (show t ∈ p ⁻¹' {p t} from rfl)
  have b : i ⤳ j := (p.fiberι (p t)).isEmbedding.toIsInducing.specializes_iff.mp (hj.symm ▸ a)
  exact (congrArg (p.fiberι (p t)) b.eq).trans hj

def extended (h : x ⤳ p t) := (vanishing h).map (closedStalk p t)

omit [Flat p] [∀ x, T1Space (p.fiber x)] in
theorem over_le (h : x ⤳ p t) (b : v ⤳ t) :
    extended p h ≤ vanishing b ↔ x ⤳ p v := by
  rw [extended,Ideal.map_le_iff_le_comap,closed_vanishing,van_le]

theorem component_iff (h : x ⤳ p t) (b : v ⤳ t) :
    vanishing b ∈ (extended p h).minimalPrimes ↔ p v = x := by
  constructor
  · intro hm
    obtain ⟨u,a,e⟩ := Flat.generalizingMap p ((over_le p h b).mp hm.le)
    have sub := hm.2 (show (vanishing (a.trans b)).IsPrime ∧ extended p h ≤ vanishing (a.trans b) from
      ⟨inferInstance,(over_le p h _).mpr (specializes_of_eq e.symm)⟩)
      ((van_le _ _).mpr a)
    exact (congrArg p (unique_point b (a.trans b) (le_antisymm sub ((van_le _ _).mpr a)))).trans e
  · intro he
    refine ⟨⟨inferInstance,(over_le p h _).mpr (specializes_of_eq he.symm)⟩,?_⟩
    rintro J ⟨hj,hle⟩ le
    obtain ⟨u,a,rfl⟩ := of_prime J
    have uv := (van_le a b).mp le
    have eq : p u = p v := (Specializes.antisymm (uv.map p.continuous)
      (he.symm ▸ (over_le p h _).mp hle)).eq
    exact (van_le b a).mpr (specializes_of_eq (single_specialization p uv eq).symm)

omit [Flat p] in
theorem above_cover (h : p t ⋖ x) (b : v ⤳ t) (e : p v = x) : t ⋖ v := by
  have strict {i j : W} (ij : i < j) : p i < p j :=
    ⟨Specializes.map ij.le p.continuous,fun hi =>
      ij.ne (single_specialization p ij.le (Specializes.antisymm
        (Specializes.map ij.le p.continuous) hi).eq).symm⟩
  have ht : p t ⋖ p v := e.symm ▸ h
  exact ⟨⟨b,fun k => ht.1.not_ge (k.map p.continuous)⟩, fun _ a c => ht.2 (strict a) (strict c)⟩

theorem alternatives (h : p t ⋖ x) (J : Ideal (LocalRing t)) [J.IsPrime]
    (le : extended p h.1.le ≤ J) :
    J ∈ (extended p h.1.le).minimalPrimes ∨ J = maximalIdeal _ := by
  obtain ⟨v,a,rfl⟩ := of_prime J
  have b : p v ≤ x := (over_le p h.1.le a).mp le
  by_cases e : x ≤ p v
  · exact Or.inl ((component_iff p _ _).mpr (Specializes.antisymm e b).eq)
  · have c : p t ≤ p v := a.map p.continuous
    have d : p v ≤ p t := by
      by_contra ne
      exact h.2 ⟨c,ne⟩ ⟨b,e⟩
    exact Or.inr ((point_max a).mpr (single_specialization p a (Specializes.antisymm c d).eq))

#print axioms component_iff
#print axioms alternatives
end H4.Etale
end
