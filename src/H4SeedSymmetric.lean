import H4SeedBasis
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# 一般対称行列の関数体と Kap15 の初期体

K₀ 上で 105 個の変数を加え、対角が 1 の上三角行列 T を作る。
Tᵀ diag(d) T の上三角成分が全体を体として生成することを行ごとに示す。
120 個で超越次数 120 なので、これらは一般対称行列の座標そのものである。
-/
noncomputable section
open Matrix MvPolynomial Kap15 Cardinal
namespace H4.Generic.Cycles.Diagonal.Symmetric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 3000

abbrev Off := {p : I × I // p.1 < p.2}
abbrev Entries := {p : I × I // p.1 ≤ p.2}
abbrev Poly := MvPolynomial Off K₀
abbrev F := FractionRing Poly
abbrev Base := MvPolynomial Entries ℚ
abbrev K := FractionRing Base

theorem off_card : Fintype.card Off = 105 := by decide
theorem entries_card : Fintype.card Entries = 120 := by decide

abbrev embed : K₀ →+* F := algebraMap K₀ F
def d : I → F := embed ∘ coeff₀
def T : Mat F := Matrix.of fun i j =>
  if h : i < j then algebraMap Poly F (X ⟨(i,j),h⟩) else if i = j then 1 else 0

theorem upper : Upper T := by
  constructor
  · intro i j h; simp [T,h.not_gt,h.ne']
  · intro i; simp [T]

def entry (a : Entries) : F := gram d T a.val.1 a.val.2

private theorem recover_rows {A : Type} [Field A] [Algebra ℚ A]
    (d : I → A) (T : Mat A) (upper : Upper T) (hn : ∀ i, d i ≠ 0)
    (L : IntermediateField ℚ A) (h : ∀ i j, i ≤ j → gram d T i j ∈ L)
    (i : I) : d i ∈ L ∧ ∀ j, T i j ∈ L := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have row (j : I) (hij : i ≤ j) : d i * T i j ∈ L := by
      have a : gram d T i j ∈ L := h i j hij
      rw [gram_entry d upper] at a
      have b : (∑ k ∈ Finset.Iio i, d k * T k i * T k j) ∈ L := by
        apply L.sum_mem
        intro k hk
        obtain ⟨u,v⟩ := ih k (Finset.mem_Iio.mp hk)
        exact L.mul_mem (L.mul_mem u (v i)) (v j)
      simpa only [add_sub_cancel_left] using L.sub_mem a b
    have hd : d i ∈ L := by simpa only [upper.diag,mul_one] using row i le_rfl
    refine ⟨hd,fun j => ?_⟩
    rcases le_or_gt i j with e | e
    · have ne := hn i
      simpa only [mul_div_cancel_left₀ _ ne] using L.div_mem (row j e) hd
    · rw [upper.below _ _ e]; exact L.zero_mem

private theorem rat_mem {ι k A : Type} [Field k] [Field A] [Algebra ℚ A]
    (L : IntermediateField ℚ A) (f : FractionRing (MvPolynomial ι k) →+* A)
    (hc : ∀ x : k, f (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (C x)) ∈ L)
    (hx : ∀ i : ι, f (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (X i)) ∈ L)
    (z : FractionRing (MvPolynomial ι k)) : f z ∈ L := by
  have mem (p : MvPolynomial ι k) : f (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) p) ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C a => exact hc a
    | add a b ha hb => rw [map_add,map_add]; exact L.add_mem ha hb
    | mul_X a i ha => rw [map_mul,map_mul]; exact L.mul_mem ha (hx i)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
  rw [map_div₀]
  exact L.div_mem (mem a) (mem b)

theorem generates (L : IntermediateField ℚ F) (h : ∀ a, entry a ∈ L) : L = ⊤ := by
  have rows := recover_rows d T upper
    (fun i => (map_ne_zero_iff embed embed.injective).mpr (coeff₀_ne i))
    L (fun i j hij => h ⟨(i,j),hij⟩)
  have base : ∀ c : K₀, embed c ∈ L := by
    refine rat_mem (ι:=I) (k:=ℚ) L embed ?_ (fun i => (rows i).1)
    intro c
    have he : embed.comp ((algebraMap R₀ K₀).comp C) = algebraMap ℚ F :=
      Subsingleton.elim _ _
    exact (congrArg (fun f : ℚ →+* F => f c) he).symm ▸ L.algebraMap_mem c
  refine top_unique (fun z _ => rat_mem (ι:=Off) (k:=K₀) L (RingHom.id F) ?_ ?_ z)
  · exact base
  · rintro ⟨⟨i,j⟩,hij⟩
    have lt : i < j := hij
    simpa only [T,Matrix.of_apply,dif_pos lt,RingHom.id_apply] using (rows i).2 j

private theorem lower (k ι : Type) [Field k] :
    #ι ≤ Algebra.trdeg k (FractionRing (MvPolynomial ι k)) :=
  ((algebraicIndependent_X ι k).map'
    (f:=IsScalarTower.toAlgHom k (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)))
    (IsFractionRing.injective _ _)).cardinalMk_le_trdeg

theorem independent : AlgebraicIndependent ℚ entry := by
  have gen : IntermediateField.adjoin ℚ (Set.range entry) = ⊤ :=
    generates _ fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range entry)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, gen]
    have := Algebra.isIntegral_of_surjective (R := (⊤ : IntermediateField ℚ F)) (B := F)
      (fun x => ⟨⟨x,IntermediateField.mem_top⟩,rfl⟩)
    infer_instance
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ entry ?_).1
  have h₀ : #I ≤ Algebra.trdeg ℚ K₀ := by
    let v : R₀ →ₐ[ℚ] K₀ := {
      toRingHom := algebraMap R₀ K₀
      commutes' := fun x => DFunLike.congr_fun
        (Subsingleton.elim ((algebraMap R₀ K₀).comp (algebraMap ℚ R₀)) (algebraMap ℚ K₀)) x }
    exact ((algebraicIndependent_X I ℚ).map' (f:=v)
      (IsFractionRing.injective _ _)).cardinalMk_le_trdeg
  refine le_trans ?_ ((add_le_add h₀ (lower K₀ Off)).trans (trdeg_add_le (R:=ℚ) (S:=K₀) (A:=F)))
  rw [mk_fintype,mk_fintype,mk_fintype,off_card,entries_card,Fintype.card_fin]
  norm_num

def eval : Base →+* F := (aeval entry).toRingHom
theorem injective : Function.Injective eval := algebraicIndependent_iff_injective_aeval.mp independent

def changeField : K →+* F := IsFractionRing.lift injective

theorem changeField_X (a : Entries) :
    changeField (algebraMap Base K (X a)) = entry a := by
  rw [changeField,IsFractionRing.lift_algebraMap]
  exact aeval_X _ _

theorem onto : Function.Surjective changeField := by
  let L := changeField.fieldRange.toIntermediateField (K:=ℚ) (by
    intro a
    have e : changeField.comp (algebraMap ℚ K) = algebraMap ℚ F := Subsingleton.elim _ _
    exact ⟨algebraMap ℚ K a,DFunLike.congr_fun e a⟩)
  have he : L = ⊤ := generates L fun a => ⟨_,changeField_X a⟩
  intro z
  change z ∈ L
  rw [he]; exact IntermediateField.mem_top

theorem bijective : Function.Bijective changeField := ⟨changeField.injective,onto⟩

def generic : Mat K := Matrix.of fun i j =>
  algebraMap Base K (X ⟨(min i j,max i j),(min_le_left _ _).trans (le_max_left _ _)⟩)

theorem gram_generic : generic.map changeField = gram d T := by
  ext i j
  rw [Matrix.map_apply,generic,Matrix.of_apply]
  rw [changeField_X,entry]
  rcases le_total i j with h|h
  · simp only [min_eq_left h,max_eq_right h]
  · simp only [min_eq_right h,max_eq_left h]
    exact congrArg (fun a : Mat F => a i j) (gram_symm d T)

#print axioms bijective
#print axioms gram_generic
end H4.Generic.Cycles.Diagonal.Symmetric
end
