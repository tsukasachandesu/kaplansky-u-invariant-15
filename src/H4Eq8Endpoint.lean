import H4Eq8Insert

/-! # The two coordinate sections of the swept bundle

Glue by checking the prescribed field row on every intersection, using
separatedness over the base rather than properness over the ground field.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open Homogeneous

theorem sections_glue [IsIntegral Y] {a : Y ⟶ Spec (.of k)}
    (π : X ⟶ Y) [IsSeparated π] (b : X ⟶ projectiveSpace k n) (e : π ≫ₘ a = b ≫ₘ projectiveMap k n)
    (closed : IsClosedImmersion (pullback.lift π b e))
    (z : Spec (.of L) ⟶ Y) (hz : ∀ t, z t = genericPoint Y) (w : Fin (n+1) → L)
    (cover : ∀ y : Y, ∃ (W : Y.Opens) (u : Spec (.of L) ⟶ W.toScheme) (r : W.toScheme ⟶ X),
      y ∈ W ∧ u ≫ₘ W.ι = z ∧ r ≫ₘ π = W.ι ∧ Reads w (u ≫ₘ r ≫ₘ b)) :
    ∃ σ : Y ⟶ X, σ ≫ₘ π = 𝟙 Y ∧ Reads w (z ≫ₘ σ ≫ₘ b) := by
  choose W u r hw hu hr he using cover
  let 𝒰 := Y.openCoverOfIsOpenCover W (by
    apply top_unique
    exact fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y,hw y⟩)
  have ew (y : Y) : u y ≫ₘ r y ≫ₘ b ≫ₘ projectiveMap k n = z ≫ₘ a := by
    rw [← e,← Category.assoc (r y),hr,← Category.assoc,hu]
  have h (y v : Y) : u y ≫ₘ r y = u v ≫ₘ r v := by
    have eb : u y ≫ₘ r y ≫ₘ b = u v ≫ₘ r v ≫ₘ b := Homogeneous.hom_ext
      (by simp only [Category.assoc,ew]) ((he y).same.symm.trans (he v).same)
    rw [← cancel_mono (pullback.lift π b e)]
    apply pullback.hom_ext
    · simp only [Category.assoc,pullback.lift_fst,hr,hu]
    · simp only [Category.assoc,pullback.lift_snd,eb]
  have agree (y v : Y) : pullback.fst (W y).ι (W v).ι ≫ₘ r y =
      pullback.snd (W y).ι (W v).ι ≫ₘ r v := by
    let l := pullback.fst (W y).ι (W v).ι
    let m := pullback.snd (W y).ι (W v).ι
    let t := pullback.lift (u y) (u v) ((hu y).trans (hu v).symm)
    have el : t ≫ₘ l = u y := pullback.lift_fst ..
    have em : t ≫ₘ m = u v := pullback.lift_snd ..
    have : Nonempty ↥(pullback (W y).ι (W v).ι) := ⟨t (IsLocalRing.closedPoint L)⟩
    have := isIntegral_of_isOpenImmersion (l ≫ₘ (W y).ι)
    have : IsDominant t := ((tfae_isDominant_of_isIntegral t).out 1 0).mp
      (open_generic (l ≫ₘ (W y).ι) _ (by
        rw [← Scheme.Hom.comp_apply,← Category.assoc,el,hu,hz]))
    apply ext_of_isDominant_of_isSeparated π _ t
    · change t ≫ₘ l ≫ₘ r y = t ≫ₘ m ≫ₘ r v
      rw [← Category.assoc,el,← Category.assoc t m,em,h]
    · rw [Category.assoc,hr,Category.assoc,hr,pullback.condition]
  let σ := 𝒰.glueMorphisms r agree
  have es (y : Y) : (W y).ι ≫ₘ σ = r y := 𝒰.ι_glueMorphisms _ _ y
  refine ⟨σ,?_,?_⟩
  · apply 𝒰.hom_ext
    intro y
    change (W y).ι ≫ₘ σ ≫ₘ π = (W y).ι ≫ₘ 𝟙 _
    rw [← Category.assoc,es,hr,Category.comp_id]
  · rw [← hu (genericPoint Y),Category.assoc,← Category.assoc (W _).ι,es]
    exact he _

def basisRow (R : Type) [Zero R] [One R] (i : Fin 2) : Fin 2 → R :=
  fun l => if l = i then 1 else 0

theorem endpoint (a : S ⟶ Spec (.of k)) (u : Spec (.of L) ⟶ S) (i : Fin 2) :
    ∃ g : S ⟶ projectiveSpace k 1, g ≫ₘ projectiveMap k 1 = a ∧ Reads (basisRow L i) (u ≫ₘ g) := by
  obtain ⟨g,eg,hg⟩ := realize_row a (basisRow Γ(S,⊤) i) (j := i) (by simp [basisRow])
  refine ⟨g,eg,reads_from_same i (by simp [basisRow]) ?_⟩
  have h := hg.base u
  rw [std_read] at h
  have eq : Homogeneous.read u (Homogeneous.row (basisRow Γ(S,⊤) i)) = scalarRow (basisRow L i) := by
    funext l t
    by_cases hl : l = i <;> simp [Homogeneous.read,Homogeneous.row,scalarRow,basisRow,hl]
  rw [eq] at h
  exact h

variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ} {Q : Square s d}

def endRow (s : Stage V D ρ x) (i : Fin 2) (l : Fin (s.n+1)) : L :=
  if sideOf s.w l = i then s.v l else 0

theorem Sector.at_end (C : Sector Q) (i : Fin 2) {g : Spec (.of L) ⟶ projectiveSpace k s.n}
    (h : Homogeneous.Same (scalarRow (fun l => atPoint C.u ⊤ le_top (C.dir.c l) *
      basisRow L i (C.dir.side l))) (std g)) : Reads (endRow s i) g := by
  let a := C.dir.pick i
  have ne : s.v a ≠ 0 := by
    unfold a
    rw [C.dir.chosen]
    fin_cases i; exact C.ni; exact C.nj
  have ha : sideOf s.w a = i := by rw [← C.dir.parity]; exact C.dir.retract _
  have he (l) : atPoint C.u ⊤ le_top (C.dir.c l) * basisRow L i (C.dir.side l) =
      endRow s i l / s.v a := by
    rw [C.dir.value,C.dir.parity]
    by_cases e : sideOf s.w l = i <;> simp [endRow,basisRow,e,a]
  simp only [he] at h
  have hn : endRow s i a ≠ 0 := by simpa only [endRow,ha,if_true] using ne
  have hr := reads_from_same a (div_ne_zero hn ne) h
  intro j hj
  obtain ⟨nj,eq⟩ := hr j hj
  refine ⟨left_ne_zero_of_mul (by rw [← div_eq_mul_inv]; exact nj),fun l => ?_⟩
  exact (eq l).trans (div_div_div_cancel_right₀ ne _ _)

theorem Swept.endpoint (M : Swept Q) (i : Fin 2) :
    ∃ σ : Q.B.Y ⟶ M.T, σ ≫ₘ M.π = 𝟙 Q.B.Y ∧ Reads (endRow s i) (Q.z ≫ₘ σ ≫ₘ M.b) := by
  have := M.proper
  refine sections_glue M.π M.b M.eq M.closed Q.z Q.generic _ ?_
  intro y
  obtain ⟨C,hy⟩ := Q.sector y
  obtain ⟨j,hj,he⟩ := M.expand_chart C
  obtain ⟨g,eg,hg⟩ := Diagonal.endpoint C.base C.u i
  let a := pullback.lift g (𝟙 C.W.toScheme) (by rw [eg,Category.id_comp] :
    g ≫ₘ projectiveMap k 1 = 𝟙 C.W.toScheme ≫ₘ C.base)
  have ea : a ≫ₘ C.down = 𝟙 _ := pullback.lift_snd ..
  have eb : a ≫ₘ C.param = g := pullback.lift_fst ..
  refine ⟨C.W,C.u,a ≫ₘ j,hy,C.point,by rw [Category.assoc,hj.w,← Category.assoc,ea,Category.id_comp],?_⟩
  have h := C.dir.toSplitRow.specialize he (C.u ≫ₘ a) (u := basisRow L i)
    (by rw [Category.assoc,eb]; exact hg)
  rw [Category.assoc C.u a C.down,ea,Category.comp_id,Category.assoc C.u a] at h
  rw [Category.assoc a]
  exact C.at_end i h

#print axioms sections_glue
#print axioms endpoint
#print axioms Sector.at_end
#print axioms Swept.endpoint
end H4.LM.Corrected.Pencil.Diagonal
end
