import H4SeedModule

/-!
# 通常の分裂 Chow 基底だけから部分加群の係数を構成

持ち上げの R 線形結合については、定数項が零なら各係数が v で割れる。
従って分裂後の補正群全体について還元公式を用意する必要はない。
-/
noncomputable section
open Module
namespace H4.Initial.Incidence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] ambientModule

structure AmbientBasis (u : Incidence) where
  C : Type
  [group : AddCommGroup C]
  [modC : Module Z8 C]
  red : u.A →+ C
  t : u.A →+ C
  tt : u.A →+ C
  v₀ : ∀ x, red (u.A.v * x) = 0
  v₁ : ∀ x, t (u.A.v * x) = (-2 : ℤ) • red x
  v₂ : ∀ x, tt (u.A.v * x) = (-2 : ℤ) • t x
  chow : Basis Label Z8 C
  e : Label → u.A
  prescribed : ∀ i : Label, i.val.2.card ≤ 1 → e i = u.named i
  lifts : ∀ i, red (e i) = chow i

attribute [instance] AmbientBasis.group AmbientBasis.modC
namespace AmbientBasis
variable {u : Incidence} (b : u.AmbientBasis)

abbrev span := LinearMap.range (Components.synth b.e)

theorem red_scalar (r : R) (x : u.A) : b.red (r • x) = R.aug r • b.red x := by
  have hv (z : u.A) : b.red (R.v • z) = 0 := b.v₀ z
  rw [R.expansion r]
  simp only [map_add,map_nsmul,map_one,map_mul,add_smul,one_smul,smul_assoc,
    sq,mul_smul,hv,show R.aug R.v = 0 from rfl,zero_mul,smul_zero,add_zero]

theorem constant (a : Label → R) :
    b.red (Components.synth b.e a) = b.chow.equivFun.symm (fun i => R.aug (a i)) := by
  change b.red (∑ i, a i • b.e i) = _
  simp only [map_sum,b.red_scalar,b.lifts,b.chow.equivFun_symm_apply]

theorem ker (x : b.span) (h : b.red x = 0) : ∃ y : b.span, x = R.v • y := by
  obtain ⟨a,ha⟩ := x.property
  rw [← ha,b.constant] at h
  have z := b.chow.equivFun.symm.injective (h.trans (map_zero _).symm)
  have div (i : Label) : R.v ∣ a i := (R.aug_exact _).mp (congrFun z i)
  choose c hc using div
  refine ⟨(Components.synth b.e).rangeRestrict c,Subtype.ext ?_⟩
  change x.val = R.v • Components.synth b.e c
  rw [← ha,← map_smul,show a = R.v • c from funext hc]

def parts : Components b.span b.C where
  red := b.red.comp b.span.subtype.toAddMonoidHom
  t := b.t.comp b.span.subtype.toAddMonoidHom
  tt := b.tt.comp b.span.subtype.toAddMonoidHom
  v₀ x := b.v₀ x
  v₁ x := b.v₁ x
  v₂ x := b.v₂ x
  ker := b.ker

def lift (i : Label) : b.span :=
  ⟨b.e i,Pi.single i 1,by
    change (∑ j, (Pi.single i (1 : R) : Label → R) j • b.e j) = _
    simp [Pi.single_apply]⟩

theorem synth_val (a : Label → R) :
    (Components.synth b.lift a).val = Components.synth b.e a := by
  change b.span.subtype (∑ i, a i • b.lift i) = ∑ i, a i • b.e i
  rw [map_sum]
  simp only [map_smul]; rfl

theorem independent : Function.Injective (Components.synth b.e) := by
  intro a c h
  exact b.parts.independent b.chow b.lift b.lifts
    (Subtype.ext (by rw [b.synth_val,b.synth_val,h]))

def frame : u.ModuleFrame where
  e := b.e
  prescribed := b.prescribed
  relations a h := by
    rw [b.independent (h.trans (map_zero _).symm),map_zero]

def lifted : LiftBasis Label b.span b.C := b.parts.liftBasis b.chow b.lift b.lifts

theorem coordinate (x : b.frame.M) :
    b.frame.single x = ∑ i ∈ factors, b.lifted.basis.equivFun x i := by
  let a := b.lifted.basis.equivFun x
  have h : b.frame.present a = x := by
    apply Subtype.ext
    change Components.synth b.e a = _
    rw [← b.synth_val]
    exact congrArg Subtype.val (b.lifted.synth_coords x)
  exact (congrArg b.frame.single h.symm).trans (b.frame.single_present a)

theorem read_five (π : b.C →ₗ[Z8] b.C)
    (graded : ∀ i, π (b.chow i) = if i.degree = 5 then b.chow i else 0)
    (x : b.frame.M) (hx : π (b.red x) = b.red x) :
    R.modTwo (b.frame.single x) =
      bit (down (b.chow.equivFun (b.red x) (factor 3))) := by
  rw [b.coordinate]
  exact b.lifted.e5 Label.degree π graded factors (factor 3) (by simp [factors,factor])
    (fun _ h e => factor_unique h e) x hx

#print axioms ker
#print axioms frame
#print axioms read_five
end AmbientBasis
end H4.Initial.Incidence
end
