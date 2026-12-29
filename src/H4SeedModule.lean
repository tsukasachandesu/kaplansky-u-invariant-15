import H4SeedPaper

/-!
# 分裂後の係数を選んだ持ち上げの張る部分加群だけで読む

全射を通る加法写像の降下には openai/math 2026-12-19
FunctionFieldBSD/LeadingCoefficient/Bases.lean の Index.lift_hom を移植。
周囲の環への係数射影の延長や、持ち上げが積で閉じることは使わない。
-/
noncomputable section
open Module
namespace H4.Initial.Incidence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
local instance ambientModule (A : Theory) : Module R A := A.coeff.toModule

private lemma lift_hom {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (hf : Function.Surjective f) (g : X →+ Z) (h : f.ker ≤ g.ker) :
    ∃ a : Y →+ Z, ∀ x, a (f x) = g x := by
  obtain ⟨a,e⟩ := (f.liftOfSurjective hf).symm.surjective ⟨g,h⟩
  exact ⟨a, DFunLike.congr_fun (congrArg Subtype.val e)⟩

def readSum : (Label → R) →ₗ[R] R where
  toFun a := ∑ i ∈ factors, a i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- A は周囲の環。複数の E の積に相当する基底元の持ち上げは任意。 -/
structure ModuleFrame (u : Incidence) where
  e : Label → u.A
  prescribed : ∀ i : Label, i.val.2.card ≤ 1 → e i = u.named i
  relations : ∀ a, Components.synth e a = 0 → readSum a = 0

namespace ModuleFrame
variable {u : Incidence} (d : u.ModuleFrame)

def M : Submodule R u.A := LinearMap.range (Components.synth d.e)

def present : (Label → R) →ₗ[R] d.M := (Components.synth d.e).rangeRestrict

theorem onto : Function.Surjective d.present := by
  intro x
  obtain ⟨a,ha⟩ := x.property
  exact ⟨a, Subtype.ext ha⟩

private theorem descend : ∃ a : d.M →+ R, ∀ x, a (d.present x) = readSum x := by
  apply lift_hom d.present.toAddMonoidHom d.onto readSum.toAddMonoidHom
  intro x hx
  exact d.relations x (congrArg Subtype.val (show d.present x = 0 from hx))

def single : d.M →ₗ[R] R where
  toFun := d.descend.choose
  map_add' := map_add d.descend.choose
  map_smul' r x := by
    obtain ⟨a,rfl⟩ := d.onto x
    change d.descend.choose (r • d.present a) = r • d.descend.choose (d.present a)
    rw [← map_smul,d.descend.choose_spec,d.descend.choose_spec,map_smul]

theorem single_present (a : Label → R) : d.single (d.present a) = readSum a :=
  d.descend.choose_spec a

theorem natural {u' : Incidence} (d' : u'.ModuleFrame) (f : u.A →ₗ[R] u'.A)
    (h : ∀ i, f (d.e i) = d'.e i) (x : d.M) (y : d'.M) (hy : f x = y) :
    d'.single y = d.single x := by
  obtain ⟨a,rfl⟩ := d.onto x
  have he : y = d'.present a := by
    apply Subtype.ext
    rw [← hy]
    change f (∑ i, a i • d.e i) = ∑ i, a i • d'.e i
    simp only [map_sum,map_smul,h]
  rw [he,single_present,single_present]

/-- λ が消える分裂類を周囲の加法群で扱う。 -/
def good : AddSubgroup u.A :=
  (R.detector.comp d.single.toAddMonoidHom).ker.map d.M.subtype.toAddMonoidHom

theorem good_iff (x : d.M) : x.val ∈ d.good ↔ R.detector (d.single x) = 0 := by
  constructor
  · rintro ⟨y,hy,e⟩
    have he : y = x := Subtype.ext e
    subst y
    exact hy
  · exact fun h => ⟨x,h,rfl⟩

theorem v_mem {x : u.A} (h : x ∈ d.good) : u.A.v * x ∈ d.good := by
  obtain ⟨z,hz,rfl⟩ := h
  apply (d.good_iff (R.v • z)).mpr
  rw [map_smul,smul_eq_mul,R.detector_v_mul,show R.detector (d.single z) = 0 from hz,mul_zero]

theorem cell (i : Label) (h : i.val.2.card ≤ 1) :
    ∃ x : d.M, x.val = u.named i ∧ d.single x = if i ∈ factors then 1 else 0 := by
  refine ⟨d.present (Pi.single i 1),?_,?_⟩
  · change (∑ j, (Pi.single i (1 : R) : Label → R) j • d.e j) = _
    simp [Pi.single_apply,d.prescribed i h]
  · rw [single_present]
    change (∑ j ∈ factors, (Pi.single i (1 : R) : Label → R) j) = _
    simp [Pi.single_apply]

theorem pure (k : ℕ) (hk : k ≤ 6) : u.first ^ k ∈ d.good := by
  let i : Label := ⟨(⟨k,by omega⟩,∅),by simpa using hk⟩
  obtain ⟨x,hx,hs⟩ := d.cell i (by simp [i])
  rw [← show x.val = u.first ^ k by simpa [named,i] using hx,d.good_iff,hs]
  simp [factors,i]

theorem mixed (k : ℕ) (hk : k ≤ 5) (l : Fin 7) :
    ∃ x : d.M, x.val = u.first ^ k * u.corr (u.Q.plane l.val) ∧
      d.single x = if k = 0 then 1 else 0 := by
  let i : Label := ⟨(⟨k,by omega⟩,{l}),by simp; omega⟩
  simpa [i,named,factors] using d.cell i (by simp [i])

#print axioms single
#print axioms natural
#print axioms mixed
end ModuleFrame
end H4.Initial.Incidence
end
