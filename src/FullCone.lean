import ConeBasis
import TurnInverse
import RowAction

/-! The whole orthogonally shifted cone presents the original quadric. -/
noncomputable section
namespace Kap15.Moving.Cone
open QuadraticMap MvPolynomial Submodule
open scoped TensorProduct Pointwise
variable {F E A B σ τ ι κ : Type} [Field F] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    [Fintype σ] [DecidableEq σ] {a : σ → F}

structure Universal (a : σ → F) (x : σ → A) : Prop where
  null : diagonal a A x = 0
  represent : ∀ {T : Type} [CommRing T] [Algebra F T] (y : σ → T), diagonal a T y = 0 →
    ∃ f : A →ₐ[F] T, f ∘ x = y

theorem universal_full {n : ℕ} {W : Fin n → σ → F} (hW : LinearIndependent F W)
    (hc : Fintype.card σ = n) : Universal a (point W a) := by
  refine ⟨point_null _ _,?_⟩
  intro T _ _ y hy
  let v : σ → σ → F := fun i => Pi.single i 1
  have hsp : span F (Set.range v) ≤ span F (Set.range W) := by rw [full_span hW hc]; exact le_top
  obtain ⟨z,hz⟩ := express hsp y
  have he : vec v y = y := by ext i; simp [vec,v,Pi.single_apply,ite_smul]
  rw [he] at hz
  rw [← hz] at hy ⊢
  exact realize z hy

theorem Universal.base (E : Type) [Field E] [Algebra F E] {x : σ → A} (h : Universal a x) :
    Universal (algebraMap F E ∘ a) (liftCoords F E x) := by
  constructor
  · rw [tower_diag a E,liftCoords,← diagonal_map,h.null,map_zero]
  · intro T _ _ y hy
    letI : Algebra F T := Algebra.compHom T (algebraMap F E)
    have : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [tower_diag a E] at hy
    obtain ⟨f,hf⟩ := h.represent y hy
    refine ⟨AlgHom.liftEquiv F E A T f,?_⟩
    funext i
    change AlgHom.liftEquiv F E A T f ((1:E) ⊗ₜ[F] x i) = y i
    rw [AlgHom.liftEquiv_tmul,one_smul]
    exact congrFun hf i

theorem Universal.turning [Field E] [Algebra F E] [Algebra E A] [IsScalarTower F E A]
    {x : σ → A} (hx : Universal (algebraMap F E ∘ a) x)
    {u e : τ → σ → F} (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1)
    (t : τ → σ → E) (l : List τ) :
    Universal (algebraMap F E ∘ a) (turn a u e (fun k => algebraMap E A ∘ t k) l x) := by
  constructor
  · rw [tower_diag a E,turn_null _ _ _ _ _ _ hu he,← tower_diag a E,hx.null]
  · intro T _ _ y hy
    letI : Algebra F T := Algebra.compHom T (algebraMap F E)
    have : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let v := fun k => algebraMap E T ∘ t k
    let z := turn a u e (-v) l.reverse y
    have hz : diagonal (algebraMap F E ∘ a) T z = 0 := by
      rw [tower_diag a E,show z = _ from rfl,turn_null _ _ _ _ _ _ hu he,← tower_diag a E,hy]
    obtain ⟨f,hf⟩ := hx.represent z hz
    refine ⟨f,?_⟩
    have ht (k) : f.restrictScalars F ∘ (algebraMap E A ∘ t k) = v k :=
      funext fun i => f.commutes _
    have hfx : f.restrictScalars F ∘ x = z := hf
    have h' := turn_map a u e (f.restrictScalars F) (fun k => algebraMap E A ∘ t k) l x
    simp only [ht,hfx] at h'
    refine h'.trans ?_
    simpa only [neg_neg,List.reverse_reverse,z] using turn_neg hu he (-v) l.reverse y

theorem Universal.dim_le {x : σ → A} {y : σ → B} (hx : Universal a x)
    (hy : Universal a y) (D : Dilation F x) (D' : Dilation F y)
    [Fintype ι] [Fintype κ] {g : κ → ι → MvPolynomial σ F} {d : ℕ}
    (hg : ∀ j i, (g j i).IsHomogeneous d) (n : ℕ) :
    Hilbert.Graded.dim (acted F y (evalRows y g) n) ≤
      Hilbert.Graded.dim (acted F x (evalRows x g) n) := by
  obtain ⟨f,hf⟩ := hx.represent y hy.null
  have hsp := coord_mem x f
  rw [hf] at hsp
  have he (j i) : evalRows x g j i ∈ Dilation.layer F x d := entry_layer x (hg j i)
  have he' (j i) : evalRows y g j i ∈ Dilation.layer F y d := entry_layer y (hg j i)
  have hm := map_rows D D' f (realizes_surj f hf D') hsp (d := fun _ => d) he (n+d)
  rw [evalRows_map,hf] at hm
  rw [← D.rows_acted he,← D'.rows_acted he',← hm]
  exact Int.ofNat_le.mpr (Submodule.finrank_map_le _ _)

#print axioms Universal.turning
#print axioms Universal.dim_le
end Kap15.Moving.Cone
end

