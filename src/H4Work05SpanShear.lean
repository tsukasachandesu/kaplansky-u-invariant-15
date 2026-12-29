import H4Work05SpanChart

/-! # 無限遠の点を有限のベクトル座標に移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification.Chart
open H4.LM H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
attribute [local instance] MvPolynomial.gradedAlgebra
variable {i : I} {a : Level i.val} (z : StageOver a) {T S : Scheme.{0}} {l : Idx}

theorem basic_unit (r : Γ(T, ⊤)) : IsUnit ((T.basicOpen r).ι.appTop r) := by
  have h := (T.toRingedSpace.isUnit_res_basicOpen r).map (T.basicOpen r).topIso.inv.hom
  rw [Scheme.Opens.ι_appTop]
  convert! h using 1
  change _ = (T.presheaf.map (homOfLE (T.basicOpen_le r)).op ≫ (T.basicOpen r).topIso.inv).hom r
  rw [Scheme.Opens.topIso, Functor.mapIso_inv, ← Functor.map_comp]
  rfl

theorem in_basic (f : S ⟶ T) {r : Γ(T, ⊤)} (h : IsUnit (f.appTop r)) (x : S) :
    f x ∈ T.basicOpen r := by
  change x ∈ f ⁻¹ᵁ T.basicOpen r
  rw [Scheme.preimage_basicOpen_top,Scheme.basicOpen_of_isUnit _ h]
  trivial

def value (k : V) := Taut.read (vector z) k
def den (k : V) := 1 - value z k

theorem valmap (k : V) (v : T ⟶ totalSpace i z) :
    v.appTop (value z k) = Taut.read (v ≫ vector z) k := by rw [Taut.read_comp]; rfl

theorem den_dense (hi : i.val < 6) (k : V) :
    IsSchemeTheoreticallyDominant ((totalSpace i z).basicOpen (den z k)).ι := by
  have := (rankTotal z hi).integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  obtain ⟨o,_,ho⟩ := vec_lift z (𝟙 _) 0 ((sections _).zero_mem)
  have he : o.appTop (den z k) = 1 := by rw [den,map_sub,map_one,valmap,ho]; simp
  let U := (totalSpace i z).basicOpen (den z k)
  have : Nonempty U.toScheme := ⟨⟨_,in_basic o (r:=den z k) (by rw [he]; exact isUnit_one) (genericPoint _)⟩⟩
  have : IsDominant U.ι := ⟨U.ι.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant _

theorem scale (v : T ⟶ totalSpace i z) (c : Γ(T, ⊤)) :
    ∃ u : T ⟶ totalSpace i z, u ≫ₘ q i z = v ≫ₘ q i z ∧
      Taut.read (u ≫ vector z) = c • Taut.read (v ≫ vector z) := by
  apply vec_lift
  rw [Category.assoc,show q i z ≫ₘ ground z = vector z ≫ₘ Taut.bundle from (squares z).w,
    ← Category.assoc]
  change _ ∈ sections ((v ≫ vector z) ≫ Taut.bundle)
  exact (sections _).smul_mem _ (Taut.mem _)

theorem into_image (hi : i.val < 6) (k : V) (w : T ⟶ totalSpace i z) [IsOpenImmersion w]
    (u : T ⟶ SpecAt k.succ) (b : u ≫ₘ incl k.succ ≫ₘ projectiveMap F 15 =
      (w ≫ q i z) ≫ₘ field i z)
    (h : ∀ m : V, here u m.succ = (here u 0 + 1) * w.appTop (value z m))
    (hh : here u 0 = (here u 0 + 1) * w.appTop (den z k)) :
    ∃ g : T ⟶ closure z, g ≫ₘ projective z = w ≫ₘ q i z ∧
      g ≫ₘ homogeneous z = u ≫ₘ incl k.succ := by
  let D := (totalSpace i z).basicOpen (den z k)
  have : IsSchemeTheoreticallyDominant D.ι := den_dense z hi k
  let j := pullback.fst w D.ι
  let l := pullback.snd w D.ι
  have hj : j ≫ₘ w = l ≫ₘ D.ι := pullback.condition
  have hu : IsUnit ((j ≫ w).appTop (den z k)) := by
    rw [hj,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
    exact (basic_unit _).map l.appTop.hom
  let c := (hu.unit⁻¹).val
  have hc : (j ≫ w).appTop (den z k) * c = 1 := hu.unit.val_inv
  obtain ⟨v,hv,ev⟩ := scale z (j ≫ w) c
  have e : (j ≫ u) ≫ₘ incl k.succ = (v ≫ pointAt z) ≫ₘ incl 0 := by
    apply Segre.chart_eq (k:=F) (m:=15) (i:=k.succ) (j:=0)
    · rw [Category.assoc j,Category.assoc v (pointAt z),b,point_base,← Category.assoc v,hv]
      simp only [Category.assoc]
    · intro t
      cases t using Fin.cases with
      | zero => rw [Segre.coord_self (v ≫ pointAt z),mul_one]
      | succ m =>
        change here (l:=k.succ) (j ≫ u) m.succ =
          here (l:=k.succ) (j ≫ u) 0 * here (l:=0) (v ≫ pointAt z) m.succ
        rw [point_read,ev,Pi.smul_apply,smul_eq_mul,← valmap,here,
          Segre.coord_comp,Segre.coord_comp]
        change j.appTop (here u m.succ) = j.appTop (here u 0) * (c * (j ≫ w).appTop (value z m))
        rw [h]
        rw [show j.appTop (here u 0) = j.appTop (here u 0 + 1) * (j ≫ w).appTop (den z k) from
          (congrArg (fun x => j.appTop x) hh).trans (map_mul _ _ _)]
        rw [map_mul, mul_assoc,← mul_assoc ((j ≫ w).appTop (den z k)),hc,one_mul]
        rfl
  let f := pullback.lift (w ≫ q i z) (u ≫ incl k.succ) (by rw [Category.assoc u]; exact b.symm)
  have ff : f ≫ₘ Box.base (field i z) = w ≫ₘ q i z := pullback.lift_fst ..
  have fs : f ≫ₘ second z = u ≫ₘ incl k.succ := pullback.lift_snd ..
  have ef : j ≫ₘ f = v ≫ₘ embed z := by
    apply pullback.hom_ext
    · change (j ≫ f) ≫ₘ Box.base _ = (v ≫ embed z) ≫ₘ Box.base _
      rw [Category.assoc,Category.assoc v (embed z),embed_fst,hv,ff,Category.assoc j w]
    · change (j ≫ f) ≫ₘ second z = (v ≫ embed z) ≫ₘ second z
      rw [Category.assoc,Category.assoc v (embed z),embed_snd,← Category.assoc v (pointAt z),← e,
        fs,Category.assoc j u]
  have hd : IsSchemeTheoreticallyDominant j := by unfold j; infer_instance
  have le : (embed z).imageι.ker ≤ f.ker := by
    have eq : (j ≫ f).ker = f.ker := by
      rw [Scheme.Hom.ker_comp,j.ker_eq_bot,Scheme.IdealSheafData.map_bot]
    rw [← eq,ef,show (embed z).imageι.ker = (embed z).ker from Scheme.IdealSheafData.ker_subschemeι _]
    exact Scheme.Hom.le_ker_comp _ _
  let g := IsClosedImmersion.lift (embed z).imageι f le
  have eg : g ≫ₘ (embed z).imageι = f := IsClosedImmersion.lift_fac ..
  exact ⟨g,by rw [projective,← Category.assoc,eg]; exact pullback.lift_fst ..,
    by rw [homogeneous,← Category.assoc,eg]; exact pullback.lift_snd ..⟩


variable (k : V)
abbrev patchW := (totalSpace i z).basicOpen (value z k)
abbrev w := (patchW z k).ι
abbrev a0 := ((basic_unit (value z k)).unit⁻¹).val

theorem a0_mul : a0 z k * (w z k).appTop (value z k) = 1 :=
  (basic_unit (value z k)).unit.inv_val

def scaled : Idx → Γ((patchW z k).toScheme,⊤) :=
  Fin.cons (a0 z k - 1) (fun m => a0 z k * (w z k).appTop (value z m))
theorem scaled_self : scaled z k k.succ = 1 := by
  rw [scaled,Fin.cons_succ,a0_mul]

def toChart : (patchW z k).toScheme ⟶ SpecAt k.succ :=
  Segre.make (m:=15) (i:=k.succ) ((w z k ≫ q i z) ≫ field i z)
    (scaled z k) (scaled_self z k)

theorem at_head : here (toChart z k) 0 = a0 z k - 1 := by
  rw [here,toChart,Segre.coord_make,scaled,Fin.cons_zero]

theorem at_tail (m : V) :
    here (toChart z k) m.succ = a0 z k * (w z k).appTop (value z m) := by
  rw [here,toChart,Segre.coord_make,scaled,Fin.cons_succ]

theorem shear (hi : i.val < 6) :
    ∃ g : (patchW z k).toScheme ⟶ closure z, g ≫ₘ projective z = w z k ≫ₘ q i z ∧
      g ≫ₘ homogeneous z = toChart z k ≫ₘ incl k.succ := by
  apply into_image z hi k (w z k) (toChart z k)
  · exact Segre.make_base (m:=15) (i:=k.succ) _ (scaled z k) (scaled_self z k)
  · intro m
    rw [at_head,sub_add_cancel,at_tail]
  · rw [at_head,sub_add_cancel,den,map_sub,map_one,mul_sub,mul_one,a0_mul]

theorem pull_head (v : T ⟶ (patchW z k).toScheme) :
    here (l:=k.succ) (v ≫ toChart z k) 0 = v.appTop (a0 z k) - 1 := by
  rw [here,Segre.coord_comp,show Segre.coord (m:=15) (k:=F) (i:=k.succ) (toChart z k) 0 = _ from at_head z k,map_sub,map_one]

theorem pull_tail (v : T ⟶ (patchW z k).toScheme) (m : V) :
    here (l:=k.succ) (v ≫ toChart z k) m.succ =
      v.appTop (a0 z k) * (v ≫ w z k).appTop (value z m) := by
  rw [here,Segre.coord_comp,show Segre.coord (m:=15) (k:=F) (i:=k.succ) (toChart z k) m.succ = _ from at_tail z k m,map_mul,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]

theorem shear_mono (g : (patchW z k).toScheme ⟶ closure z)
    (b : g ≫ₘ projective z = w z k ≫ₘ q i z)
    (h : g ≫ₘ homogeneous z = toChart z k ≫ₘ incl k.succ) : Mono g := by
  constructor
  intro T f f' e
  have t : f ≫ₘ toChart z k = f' ≫ₘ toChart z k := by
    apply (cancel_mono (incl k.succ)).mp
    rw [Category.assoc,Category.assoc f',← h,← Category.assoc,e,Category.assoc]
  have eq := congrArg (fun v => here (l:=k.succ) v 0) t
  rw [pull_head,pull_head,sub_left_inj] at eq
  apply (cancel_mono (w z k)).mp
  apply vec_ext z
  · rw [Category.assoc,Category.assoc f',← b,← Category.assoc,e,Category.assoc]
  · funext m
    have et := congrArg (fun v => here (l:=k.succ) v m.succ) t
    rw [pull_tail,pull_tail,eq] at et
    have hu : IsUnit (f'.appTop (a0 z k)) := (Units.isUnit _).map f'.appTop.hom
    rw [← valmap,← valmap]
    exact hu.mul_right_inj.mp et

#print axioms into_image
#print axioms shear_mono
end H4.Work.T05.OnFiber.Compactification.Chart
end
