import LastFiltration
import HyperbolicParity

/-! One tangent cut reduces parity of the leading coefficient to
the residual quadric. -/
namespace Kap15.Hilbert.Cone
open Module Submodule TensorProduct QuadraticMap Filter Kap15.Hilbert.Graded
open PfTenKNWittSplitting PfTenKNWittBaseChange
open scoped TensorProduct Pointwise
variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V U : Submodule F T} {k m N : ℕ} {c : Fin m → F} {u v : T}

theorem last_of_slice (hG : TopParity k c) (hv : V.FG) (hu : U.FG)
    {z : Fin m → T} {x y : T} (hx0 : x ≠ 0) (hx : x ∈ V) (hy : y ∈ V)
    (hz : space F z ≤ V) (hq : (∑ i, algebraMap F T (c i) * z i ^ 2) = x*y)
    (h : V^(N+1) = (space F z ⊔ F ∙ x)*V^N)
    (hd : TailDeg (k+1+1) (sectionDim V U)) : EvenLast (k+1) (sectionDim V U) := by
  obtain ⟨B,Z,hb,hZ,hle,hq',he⟩ := slice_data hv (space_fg z) hu hz hx hx0 hy h
  have hxy : x*y ∈ space F z ^ 2 := by
    rw [←hq]
    apply sum_mem
    intro i _
    rw [←Algebra.smul_def]
    exact smul_mem _ _ (pow_mem_pow _ (space_mem F z i) 2)
  have hmul (n) (u) (hmem : u ∈ space F z ^ n * B) :
      (∑ i, algebraMap F T (c i) * z i ^ 2) * u ∈ Z (n+2) := by
    rw [hq]
    apply hq' n u hmem
    rw [Nat.add_comm,pow_add,mul_assoc]
    exact mul_mem_mul hxy hmem
  have hr : TailDeg (k+1) (fun n => dim (space F z ^ n * B) - dim (Z n)) := by
    rw [funext he]
    exact tail_iff.mpr ((tail_iff.mp (show TailDeg (k+1) (diff (sectionDim V U)) from hd)).shift N)
  have hh := last_quotient hG hb hZ hle hmul hr
  rw [funext he] at hh
  obtain ⟨r,hr,he'⟩ := hh
  exact ⟨r,Lead.of_shift N (f:=diff (sectionDim V U)) hr,he'⟩

set_option maxHeartbeats 700000 in
theorem vertex_any {d : ℕ} [Infinite F] (c : Fin (d+1) → F) {w : Fin (d+1) → T}
    (hv : V.FG) (hne : V ≠ ⊥) (hg : TailDeg d (growth V))
    (hq : (∑ i, algebraMap F T (c i) * w i ^ 2) + u*v = 0)
    (hs : V = (space F w ⊔ F ∙ u) ⊔ F ∙ v) :
    ∃ (z : Fin (d+1) → T) (x y : T) (N : ℕ), x ≠ 0 ∧ x ∈ V ∧ y ∈ V ∧ space F z ≤ V ∧
    (∑ i, algebraMap F T (c i) * z i ^ 2) = x*y ∧ V^(N+1) = (space F z ⊔ F ∙ x)*V^N := by
  have hw : space F w ≤ V := by rw [hs];exact le_sup_left.trans le_sup_left
  have hv' : v ∈ V := span_le_iff.mp (by rw [hs];exact le_sup_right)
  obtain ⟨k,p,he,hp⟩ := CutN.relation (u := w) hv hg (space_le.mp hw)
  obtain ⟨t,ht⟩ := CutN.nonzero hp
  let z := fun i => w i - algebraMap F T (t i)*v
  obtain ⟨x,hq',hs'⟩ := shifted c t w u v hq hs
  have hz : space F z ≤ V := by rw [hs']; exact le_sup_left.trans le_sup_left
  have hx : x ∈ V := span_le_iff.mp (by rw [hs'];exact le_sup_right.trans le_sup_left)
  let J := space F z ⊔ F ∙ x
  have hred : ∃ N : ℕ, V^(N+1) = J*V^N := by
    apply red_pow (r := (d+1)*k) hs'
    apply CutN.power_mem (b := 1) _ hv' he ht
    intro i
    refine ⟨by rw [pow_one];exact space_le.mp hw i,?_⟩
    simp only [pow_one,map_one,one_mul]
    exact mul_mem_mul hv' (show z i ∈ J from (show space F z ≤ J from le_sup_left) (space_mem F z i))
  obtain ⟨N,hN⟩ := hred
  by_cases hx0 : x = 0
  · obtain ⟨r,hr,hr0⟩ := exists_mem_ne_zero_of_ne_bot hne
    refine ⟨z,r,0,N,hr0,hr,V.zero_mem,hz,by simpa [hx0] using hq',?_⟩
    apply le_antisymm
    · rw [hN]
      have hj : J ≤ space F z ⊔ F ∙ r := sup_le le_sup_left
        (span_le_iff.mpr (by rw [hx0];exact zero_mem _))
      exact mul_le_mul' hj le_rfl
    · rw [pow_succ']
      exact mul_le_mul' (sup_le hz (span_le_iff.mpr hr)) le_rfl
  · exact ⟨z,x,-v,N,hx0,hx,V.neg_mem hv',hz,hq',hN⟩

set_option maxHeartbeats 450000 in
theorem split_coords_any [Invertible (2:F)] {d : ℕ} {a : Fin (d+3) → F} {c : Fin (d+1) → F}
    (h : SplitsOne (n := d) a c) (z : Fin (d+3) → T)
    (hz : (∑ i, algebraMap F T (a i) * z i ^ 2) = 0) :
    ∃ (w : Fin (d+1) → T) (u v : T), (∑ i, algebraMap F T (c i) * w i ^ 2) + u*v = 0 ∧
      space F z = (space F w ⊔ F ∙ u) ⊔ F ∙ v := by
  obtain ⟨e⟩ := h
  let g := baseChangeDiagonal (E := T) a
  let v := g.symm z
  let t := baseChangeIsometry (E := T) e
  let w := t v
  obtain ⟨p,hp⟩ : ∃ p : (Fin (d+1) → T) × T × T, (eplane (T := T) c) w = p := ⟨_,rfl⟩
  refine ⟨p.1,p.2.1,p.2.2,?_,?_⟩
  · have hz' : Diag (fun i => algebraMap F T (a i)) z = 0 := by
      simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,pow_two] using hz
    apply plane_value (fun i => algebraMap F T (c i)) p
    have hh := (eplane (T := T) c).map_app w
    rw [hp] at hh
    exact hh.trans ((t.map_app v).trans ((g.symm.map_app z).trans hz'))
  · have he : piScalarRight F T T (Fin (d+3)) v = z := g.apply_symm_apply z
    have iffU (U : Submodule F T) :
        ((space F p.1 ⊔ F ∙ p.2.1) ⊔ F ∙ p.2.2 ≤ U) ↔ space F z ≤ U := by
      have d := (diag_iff (U := U) v)
      rw [he] at d
      have hh := plane_iff (U := U) c w
      rw [hp] at hh
      exact (hh.symm.trans (layer_change_iff e v)).trans d
    exact le_antisymm ((iffU _).mp le_rfl) ((iffU _).mpr le_rfl)

theorem split_surface [CharZero F] {d : ℕ} {a : Fin (d+3) → F}
    {b : Fin (d+1) → F} (hs : SplitsOne (n:=d) a b)
    (hdim : 4 ≤ d) (hb : ∀ i, b i ≠ 0)
    (hp : Curve.General.PlaneParity b)
    {z : Fin (d+3) → T} (hz : z ≠ 0)
    (hq : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hu : U.FG) (h : TailDeg 3 (sectionDim (space F z) U)) :
    EvenLast 2 (sectionDim (space F z) U) := by
  by_cases h0 : U = ⊥
  · subst U
    have he : sectionDim (space F z) (⊥ : Submodule F T) = 0 := by
      funext i
      unfold sectionDim dim
      rw [Submodule.mul_bot, finrank_bot]
      rfl
    rw [he]
    exact ⟨0,Eventually.of_forall (by simp),dvd_zero _⟩
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  have hv : space F z ≠ ⊥ := by
    intro he
    apply hz
    funext i
    have hx := space_mem (F := F) z i
    rw [he] at hx
    exact hx
  obtain ⟨w,u,v,he,hl⟩ := split_coords_any hs z hq
  have hg := growth_of_section (space_fg z) hu h0 h
  obtain ⟨r,x,y,N,hx0,hx,hy,hr,he,hrd⟩ :=
    vertex_any b (space_fg z) hv (hg.mono (by omega)) he hl
  exact last_of_slice (TopParity.curves (by omega) hb hp) (space_fg z) hu
    hx0 hx hy hr he hrd h

end Kap15.Hilbert.Cone
#print axioms Kap15.Hilbert.Cone.split_surface
