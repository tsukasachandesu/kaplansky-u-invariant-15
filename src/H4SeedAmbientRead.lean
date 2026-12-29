import H4SeedModuleBasis

/-!
# 共通の持ち上げで周囲の三成分を読む

単位下三角の基底変換を順に解く。周囲では t, t² の係数を法 8 で読み、
部分加群に戻ると v = -2t による三係数の符号化に一致する。
-/
noncomputable section
open Module Kaplansky
namespace H4.Initial.Incidence.AmbientBasis
open H4.LM.Corrected H4.LM.IAS
attribute [local instance] ambientModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def pack : R →+ Triple := AddMonoidHom.mk'
  (fun r => (r.a,(-2 : Z8) * r.b.val,(4 : Z8) * r.c.val)) (by
    intro r s
    have hb : ∀ x y : Z4, (-2 : Z8) * (x+y).val =
        (-2 : Z8) * x.val + (-2 : Z8) * y.val := by decide
    have hc : ∀ x y : Z2, (4 : Z8) * (x+y).val =
        (4 : Z8) * x.val + (4 : Z8) * y.val := by decide
    simp only [R.a_add,R.b_add,R.c_add,hb,hc,Prod.mk_add_mk])

theorem pack_encode (r : R) : pack r = encode (splitCoeff r) := by
  change (r.a,(-2 : Z8) * r.b.val,(4 : Z8) * r.c.val) = _
  simp [encode,splitCoeff]

def times (z : Triple) : Triple := (0,(-2 : Z8)*z.1,(-2 : Z8)*z.2.1)

theorem pack_times : ∀ r : R, pack (R.v * r) = times (pack r) := by decide

variable {u : H4.Initial.Incidence} (b : u.AmbientBasis)

def project : b.C →ₗ[Z8] Z8 :=
  b.chow.constr Z8 (fun i => if i ∈ factors then 1 else 0)

def firstChange : b.C →ₗ[Z8] b.C := b.chow.constr Z8 (fun i => b.t (b.e i))
def secondChange : b.C →ₗ[Z8] b.C := b.chow.constr Z8 (fun i => b.tt (b.e i))

def middle : u.A →+ b.C := b.t - b.firstChange.toAddMonoidHom.comp b.red
def last : u.A →+ b.C := b.tt - b.secondChange.toAddMonoidHom.comp b.red -
  b.firstChange.toAddMonoidHom.comp b.middle

def coords : u.A →+ Triple :=
  (b.project.toAddMonoidHom.comp b.red).prod
    ((b.project.toAddMonoidHom.comp b.middle).prod (b.project.toAddMonoidHom.comp b.last))

theorem coords_eq (x : u.A) : b.coords x =
    (b.project (b.red x),b.project (b.middle x),b.project (b.last x)) := rfl

theorem on_lift (i : Label) : b.coords (b.e i) = pack (if i ∈ factors then 1 else 0) := by
  rw [b.coords_eq]
  have h : b.middle (b.e i) = 0 := by
    simp [middle,b.lifts,firstChange]
  have g : b.last (b.e i) = 0 := by
    simp [last,b.lifts,h,secondChange]
  rw [h,g,b.lifts,map_zero,project,Basis.constr_basis]
  split <;> simp [pack]

theorem middle_v (x : u.A) : b.middle (u.A.v*x) = (-2 : ℤ) • b.red x := by
  simp [middle,b.v₀,b.v₁]

theorem last_v (x : u.A) : b.last (u.A.v*x) = (-2 : ℤ) • b.middle x := by
  simp only [last,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,b.v₂,b.v₀,b.middle_v,
    map_zero,sub_zero,map_zsmul]
  simp [middle,smul_sub]

theorem coords_v (x : u.A) : b.coords (u.A.v*x) = times (b.coords x) := by
  rw [b.coords_eq,b.coords_eq,b.v₀,b.middle_v,b.last_v]
  simp [times,zsmul_eq_mul]

theorem top (x : u.A) :
    b.coords (u.A.v * (u.A.v * x)) = (0,0,4 * b.project (b.red x)) := by
  rw [b.coords_v,b.coords_v,b.coords_eq]
  simp [times,← mul_assoc,show (2 : Z8) * 2 = 4 by decide]

theorem scaled (i : Label) (r : R) :
    b.coords (r • b.e i) = pack (r * (if i ∈ factors then 1 else 0)) := by
  have hv (x : u.A) : b.coords (R.v • x) = times (b.coords x) := b.coords_v x
  rw [R.expansion r]
  simp only [add_smul,smul_assoc,one_smul,map_add,map_nsmul,sq,mul_smul,hv,b.on_lift,
    add_mul,smul_mul_assoc,one_mul,mul_assoc,pack_times]

/-- 段の read および式 (10) の coords に使う加法写像。 -/
theorem on_module (x : b.frame.M) :
    b.coords x = encode (splitCoeff (b.frame.single x)) := by
  obtain ⟨a,rfl⟩ := b.frame.onto x
  rw [b.frame.single_present,← pack_encode]
  change b.coords (∑ i, a i • b.e i) = pack (∑ i ∈ factors, a i)
  simp only [map_sum,b.scaled,mul_ite,mul_one,mul_zero,apply_ite pack,map_zero]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

def tail (x : b.frame.M) := splitCoeff (R.v * b.frame.single x)

theorem vread (x : b.frame.M) :
    b.coords (u.A.v * x.val) = encode (shift (b.tail x)) := by
  rw [b.coords_v,b.on_module,← pack_encode,← pack_times,pack_encode]
  have h : ∀ r : R, shift (splitCoeff (R.v * r)) = splitCoeff (R.v * r) := by
    intro r
    rw [R.v_mul]
    rfl
  rw [tail,h]

theorem endpoint (x : u.A) (h : b.red x = b.chow (factor 0)) :
    b.coords (u.A.v * (u.A.v * x)) = encode ⟨0,0,1⟩ := by
  rw [b.top,h,project,Basis.constr_basis,if_pos (by simp [factors,factor]),mul_one]
  decide

/-- 分裂後の基底を移す三成分の写像では、周囲の任意の元の読み取りが一致する。 -/
theorem natural {u' : H4.Initial.Incidence} (c : u'.AmbientBasis)
    (f : u.A →+ u'.A) (g : b.C →ₗ[Z8] c.C)
    (h₀ : ∀ x, c.red (f x) = g (b.red x))
    (h₁ : ∀ x, c.t (f x) = g (b.t x))
    (h₂ : ∀ x, c.tt (f x) = g (b.tt x))
    (he : ∀ i, f (b.e i) = c.e i) (x : u.A) :
    c.coords (f x) = b.coords x := by
  have hc (i : Label) : g (b.chow i) = c.chow i := by
    rw [← b.lifts,← h₀,he,c.lifts]
  have pr : c.project.comp g = b.project := by
    apply b.chow.ext
    intro i
    simp [project,hc]
  have a : c.firstChange.comp g = g.comp b.firstChange := by
    apply b.chow.ext
    intro i
    simp [firstChange,hc,← h₁,he]
  have z : c.secondChange.comp g = g.comp b.secondChange := by
    apply b.chow.ext
    intro i
    simp [secondChange,hc,← h₂,he]
  have p (y : b.C) : c.project (g y) = b.project y := DFunLike.congr_fun pr y
  have m (y : b.C) : c.firstChange (g y) = g (b.firstChange y) := DFunLike.congr_fun a y
  have l (y : b.C) : c.secondChange (g y) = g (b.secondChange y) := DFunLike.congr_fun z y
  have hm : c.middle (f x) = g (b.middle x) := by simp [middle,h₁,h₀,m]
  have hl : c.last (f x) = g (b.last x) := by simp [last,h₂,h₀,l,hm,m]
  rw [coords_eq,coords_eq,h₀,hm,hl,p,p,p]

/-- 補助的な持ち上げは元の体から移す。指定する積は空集合と一元集合だけ。 -/
def transport {u' : H4.Initial.Incidence} (c : u'.AmbientBasis)
    (f : u.A →+ u'.A) (g : b.C →ₗ[Z8] c.C)
    (h₀ : ∀ x, c.red (f x) = g (b.red x))
    (hc : ∀ i, g (b.chow i) = c.chow i)
    (hn : ∀ i : Label, i.val.2.card ≤ 1 → f (u.named i) = u'.named i) :
    u'.AmbientBasis where
  C := c.C
  red := c.red
  t := c.t
  tt := c.tt
  v₀ := c.v₀
  v₁ := c.v₁
  v₂ := c.v₂
  chow := c.chow
  e i := f (b.e i)
  prescribed i h := by rw [b.prescribed i h,hn i h]
  lifts i := by rw [h₀,b.lifts,hc]

theorem transport_coords {u' : H4.Initial.Incidence} (c : u'.AmbientBasis)
    (f : u.A →+ u'.A) (g : b.C →ₗ[Z8] c.C)
    (h₀ : ∀ x, c.red (f x) = g (b.red x))
    (hc : ∀ i, g (b.chow i) = c.chow i)
    (hn : ∀ i : Label, i.val.2.card ≤ 1 → f (u.named i) = u'.named i)
    (h₁ : ∀ x, c.t (f x) = g (b.t x))
    (h₂ : ∀ x, c.tt (f x) = g (b.tt x)) (x : u.A) :
    (b.transport c f g h₀ hc hn).coords (f x) = b.coords x :=
  b.natural (b.transport c f g h₀ hc hn) f g h₀ h₁ h₂ (fun _ => rfl) x

/-- 初期体の比較を、周囲の群での基底変換の可換性から得る。 -/
theorem compare_of_map {u' : H4.Initial.Incidence} (c : u'.AmbientBasis)
    (f : u.A →+ u'.A) (nat : ∀ x, c.coords (f x) = b.coords x)
    {X : Type} (read : X → Coeff) (res : X → u.A) (res' : X → u'.A)
    (read_eq : ∀ x, b.coords (res x) = encode (read x))
    (comm : ∀ x, f (res x) = res' x) (x : X) (y : c.frame.M) (hy : y.val = res' x) :
    same (read x) (splitCoeff (c.frame.single y)) := by
  apply encode_eq.mp
  rw [← c.on_module,hy,← comm,nat,read_eq]

/-- 式 (9) で読む整数の偶奇と、通常の e₅ の係数の比較。 -/
theorem tail_parity (π : b.C →ₗ[Z8] b.C)
    (graded : ∀ i, π (b.chow i) = if i.degree = 5 then b.chow i else 0)
    (x : b.frame.M) (hx : π (b.red x) = b.red x) :
    bit (down (b.chow.equivFun (b.red x) (factor 3))) ≠ 0 ↔ (b.tail x).b % 2 ≠ 0 := by
  rw [← b.read_five π graded x hx,tail]
  exact (show ∀ z : R, R.modTwo z ≠ 0 ↔ (splitCoeff (R.v * z)).b % 2 ≠ 0 by decide) _

#print axioms transport_coords
#print axioms compare_of_map
#print axioms tail_parity
#print axioms natural
#print axioms on_module
#print axioms vread
#print axioms endpoint
end H4.Initial.Incidence.AmbientBasis
end
