import H4Realization

/-! 直交グラスマン多様体上のピボットの可逆性とグラフ座標。 -/
noncomputable section
open Module AlgebraicGeometry CategoryTheory Topology
namespace H4.Orthogonal.BigCell
set_option maxHeartbeats 850000

namespace Frame
variable {m n : ℕ} {K : Type} [Field K] {q : Form K n}
variable (F : Frame q m)

def pivot (P : OGr q (m+1)) : P.U →ₗ[K] (Row m → K) :=
  (LinearMap.fst K _ _).comp (F.e.symm.toLinearMap.comp P.U.subtype)

theorem pivot_embed (a : Normal m → K) (b : Along m → K) (x : Row m → K) :
    F.pivot (F.plane a b) ⟨F.embed a b x, x, rfl⟩ = x := by
  change (F.e.symm (F.e _)).1 = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem pivot_iff (P : OGr q (m+1)) :
    Function.Bijective (F.pivot P) ↔ ∃ a b, P = F.plane a b := by
  constructor
  · intro h
    let e := LinearEquiv.ofBijective (F.pivot P) h
    let g := F.e.symm.toLinearMap.comp (P.U.subtype.comp e.symm.toLinearMap)
    have hg (x) : (g x).1 = x := e.apply_symm_apply x
    let D := fun i => (g (Pi.single i 1)).2.1
    let W := fun i => (g (Pi.single i 1)).2.2
    have eq : graph D W = g := by
      apply (Pi.basisFun K (Row m)).ext
      intro i
      rw [Pi.basisFun_apply, graph_row]
      exact Prod.ext (hg _).symm rfl
    have sub (x) : F.e (graph D W x) = (e.symm x).val := by
      rw [eq]
      exact F.e.apply_symm_apply _
    have his : Isotropic D W := (graph_iso_iff _ _).mp fun x => by
      rw [← F.split,sub]
      exact P.iso _ (e.symm x).property
    refine ⟨readA D W,readB D W,?_⟩
    have heq : P.U = (F.plane (readA D W) (readB D W)).U := by
      change P.U = LinearMap.range (F.e.toLinearMap.comp (graph _ _))
      rw [(recover D W his).1,(recover D W his).2]
      ext v
      constructor
      · intro hv
        refine ⟨e ⟨v,hv⟩,?_⟩
        exact (sub _).trans (congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩))
      · rintro ⟨x,rfl⟩
        change F.e (graph D W x) ∈ P.U
        rw [sub]
        exact (e.symm x).property
    exact (show ∀ A B : OGr q (m+1), A.U = B.U → A = B from
      by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl) _ _ heq
  · rintro ⟨a,b,rfl⟩
    constructor
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
      rw [F.pivot_embed,F.pivot_embed] at h
      subst y
      rfl
    · exact fun x => ⟨_,F.pivot_embed a b x⟩

theorem plane_inj (x y : (Normal m → K) × (Along m → K))
    (h : F.plane x.1 x.2 = F.plane y.1 y.2) : x = y := by
  apply (chart m K).injective
  apply Subtype.ext
  have hr := congrArg OGr.U h
  have rows (i : Row m) :
      ((Pi.single i 1 : Row m → K), dual x.1 x.2 i, w x.1 x.2 i) =
        ((Pi.single i 1 : Row m → K), dual y.1 y.2 i, w y.1 y.2 i) := by
    have hm : F.embed x.1 x.2 (Pi.single i 1) ∈ (F.plane y.1 y.2).U :=
      hr ▸ (show F.embed x.1 x.2 (Pi.single i 1) ∈ (F.plane x.1 x.2).U from ⟨_,rfl⟩)
    obtain ⟨z,hz⟩ := hm
    have hh := F.e.injective hz
    have hz' : z = Pi.single i 1 := congrArg Prod.fst hh
    subst z
    rw [← graph_row,← graph_row]
    exact hh.symm
  exact Prod.ext (funext fun i => congrArg (fun v => v.2.1) (rows i))
    (funext fun i => congrArg (fun v => v.2.2) (rows i))

def graphEquiv : ((Normal m → K) × (Along m → K)) ≃
    {P : OGr q (m+1) // Function.Bijective (F.pivot P)} :=
  Equiv.ofBijective (fun z => ⟨F.plane z.1 z.2,(F.pivot_iff _).mpr ⟨_,_,rfl⟩⟩)
    ⟨fun x y h => F.plane_inj x y (congrArg Subtype.val h), by
      rintro ⟨P,h⟩
      obtain ⟨a,b,rfl⟩ := (F.pivot_iff P).mp h
      exact ⟨(a,b),rfl⟩⟩
end Frame
end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.Frame.graphEquiv
end
