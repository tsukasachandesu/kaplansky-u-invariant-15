import H4Work10CoordinatesAlong
import H4Work10CoordinatesIntegral
import H4Work17Endpoint
import H4GrGeometricallyIntegral
import H4Work10CoordinatesRoots

/-! # 16 個の平方根が生成する有限分裂体と実際の制限写像 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Truncated
open H4.Orthogonal H4.Orthogonal.BigCell
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F)

abbrev forget : model f ⟶ Gr.ground := pullback.snd (toBase f) Gr.groundMap

variable {k : K₀ →+* E} (σ : F →+* E)

def modelMap (hk : σ.comp f = k) : model k ⟶ model f :=
  pullback.lift (proj k ≫ₛ Spec.map (CommRingCat.ofHom σ)) (forget k) (by
    rw [Category.assoc,show Spec.map (CommRingCat.ofHom σ) ≫ₛ toBase f = toBase k by
      rw [← hk]; unfold toBase; rw [← Spec.map_comp]; rfl]
    exact pullback.condition)

theorem map_proj (hk : σ.comp f = k) :
    modelMap f σ hk ≫ₛ proj f = proj k ≫ₛ Spec.map (CommRingCat.ofHom σ) :=
  pullback.lift_fst _ _ _

theorem map_forget (hk : σ.comp f = k) : modelMap f σ hk ≫ₛ forget f = forget k :=
  pullback.lift_snd _ _ _

theorem model_square (hk : σ.comp f = k) :
    IsPullback (modelMap f σ hk) (proj k) (proj f) (Spec.map (CommRingCat.ofHom σ)) := by
  refine IsPullback.of_right ?_ (map_proj f σ hk)
    (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip
  rw [show modelMap f σ hk ≫ₛ pullback.snd (toBase f) Gr.groundMap = forget k from
    map_forget f σ hk,show Spec.map (CommRingCat.ofHom σ) ≫ₛ toBase f = toBase k by
      rw [← hk]; unfold toBase; rw [← Spec.map_comp]; rfl]
  exact (IsPullback.of_hasPullback (toBase k) Gr.groundMap).flip

abbrev splitModel := model ((inclusion f).comp f)
abbrev splitMap : splitModel f ⟶ model f := modelMap f (inclusion f) rfl

theorem split_square :
    IsPullback (splitMap f) (proj ((inclusion f).comp f)) (proj f)
      (Spec.map (CommRingCat.ofHom (inclusion f))) := model_square _ _ rfl

/-- 二つの選んだ有限分裂体の間で、対角模型の射の正方形が可換になる。 -/
theorem lift_square :
    ∃ (τ : fieldOfRoots f →+* fieldOfRoots (σ.comp f))
        (j : splitModel (σ.comp f) ⟶ splitModel f),
      τ.comp (inclusion f) = (inclusion (σ.comp f)).comp σ ∧
      IsPullback j (proj ((inclusion (σ.comp f)).comp (σ.comp f)))
        (proj ((inclusion f).comp f)) (Spec.map (CommRingCat.ofHom τ)) ∧
      j ≫ₛ splitMap f = splitMap (σ.comp f) ≫ₛ modelMap f σ rfl := by
  obtain ⟨τ,hτ⟩ := lift_field f σ
  have hk : τ.comp ((inclusion f).comp f) = (inclusion (σ.comp f)).comp (σ.comp f) :=
    congrArg (fun a => RingHom.comp a f) hτ
  refine ⟨τ,modelMap _ τ hk,hτ,model_square _ _ hk,?_⟩
  apply pullback.hom_ext
  · change _ ≫ₛ proj f = _ ≫ₛ proj f
    unfold splitMap
    rw [Category.assoc,Category.assoc,map_proj,map_proj,← Category.assoc,← Category.assoc,
      map_proj,map_proj,Category.assoc,Category.assoc,← Spec.map_comp,← Spec.map_comp]
    exact congrArg (fun a => proj ((inclusion (σ.comp f)).comp (σ.comp f)) ≫ₛ
      Spec.map (CommRingCat.ofHom a)) hτ
  · change _ ≫ₛ forget f = _ ≫ₛ forget f
    unfold splitMap
    rw [Category.assoc,Category.assoc,map_forget,map_forget,map_forget,map_forget]

def restriction (m : ℤ) : CH (model f) m →+ CH (splitModel f) m := by
  have := charZero_stage f
  have : GeometricallyIntegral (proj f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip Gr.geometric_ground
  exact T17.extend (split_square f) m

/-- サイクルの制限を法 8 に落としても同じ写像になる。 -/
theorem restriction8 :
    restriction f 8 = mod8 (restriction f 0) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  rw [mod8_reduce]
  obtain ⟨w,rfl⟩ := cl_surj 0 z
  rfl

variable (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (B : ∀ {L : Type} [Field L] (g : K₀ →+* L), IntegralBasis (splitModel g))

/-- 補正項と通常の整数基底を与えると分裂体と制限写像も決まる。 -/
def coordinates (x : M₂ @terms f) : Kaplansky.Coeff :=
  coord @terms (fun {_} [_] k => splitModel k)
    (fun {_} [_] k => ordinary (B k)) (fun {_} [_] k => restriction k 8) f x

open H4.Generic.Cycles.Frame in
theorem coordinates_map (σ : F →+* E)
    {Q : Op (splitModel f)} {U : Op (splitModel (σ.comp f))}
    {a : CH (splitModel f) 0} {c : CH (splitModel (σ.comp f)) 0}
    (hb : normalized (B f) Q a) (hd : normalized (B (σ.comp f)) U c)
    (g : CH (model f) 0 →+ CH (model (σ.comp f)) 0)
    (r : CH (splitModel f) 0 →+ CH (splitModel (σ.comp f)) 0)
    (unit : r a = c) (comm : ∀ i z, r (Q i z) = U i (r z))
    (sq : ∀ z, restriction (σ.comp f) 0 (g z) = r (restriction f 0 z))
    (x : M₂ @terms f) (y : M₂ @terms (σ.comp f))
    (hy : y.val = restrictAll (mod8 g) x.val) :
    coordinates (σ.comp f) @terms @B y = coordinates f @terms @B x := by
  change decode (T09.after (ordinary (B (σ.comp f))) (restriction (σ.comp f) 8) y.val) =
    decode (T09.after (ordinary (B f)) (restriction f 8) x.val)
  rw [hy,restriction8,restriction8,T09.compare _ _ _ _ (mod8 g) (mod8 r)
    (basis_map _ _ hb hd r unit comm) (mod8_square _ _ _ _ sq)]

#check @coordinates_map
#print axioms coordinates_map
#print axioms lift_square
#print axioms split_square
#print axioms restriction
end H4.Work.T10.Family
end
