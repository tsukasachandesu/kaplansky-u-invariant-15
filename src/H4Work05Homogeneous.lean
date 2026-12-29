import H4SeedGrassmann

/-!
# 作用素の指定次数成分

素サイクル上で出力の指定余次元成分を取り、主因子の全ての枝の余次元が
等しいことから Chow 群に降ろす。一般の作用の斉次性を仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.Work.T05.Weight
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Frame
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} (g : UniformCovers X)

def onPrime (v : CH X 0 →+ CH X 0) (i : ℕ) (x : X) :=
  projectCH g 0 ((Order.coheight x).toNat+i) (v (prime 0 x))

theorem linear_value (v : CH X 0 →+ CH X 0) (i n : ℕ) (z : H4.Generic.Cycles.Cycle X)
    (h : ∀ x, z x ≠ 0 → (Order.coheight x).toNat = n) :
    linear (onPrime g v i) z = projectCH g 0 (n+i) (v (cl 0 z)) := by
  have e : z = ∑ t ∈ z.support, Finsupp.single t (z t) := (Finsupp.sum_single z).symm
  rw [e,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [linear_single,cl_single,map_zsmul,map_zsmul,onPrime,h t (Finsupp.mem_support_iff.mp ht)]

theorem kills (v : CH X 0 →+ CH X 0) (i : ℕ) : Kills (onPrime g v i) := by
  intro z hz
  by_cases hn : ∃ y, z y ≠ 0
  · obtain ⟨y,hy⟩ := hn
    have all (x : X) (hx : z x ≠ 0) : (Order.coheight x).toNat = (Order.coheight y).toNat := by
      obtain ⟨p,_,_,hs,_⟩ := hz
      rw [g p x y (hs x hx) (hs y hy)]
    rw [linear_value _ _ _ _ _ all,cl_principal _ hz,map_zero,map_zero]
  · push Not at hn
    rw [show z = 0 from Finsupp.ext hn,map_zero]

def shift (u : Op X) : Op X := fun i =>
  descend (onPrime g (u i) i) (kills g _ _) (fun x => zero_zsmul x)

theorem shift_apply (u : Op X) (i : ℕ) {n : ℕ} {x : CH X 0} (hx : x ∈ degree X 0 n) :
    shift g u i x = projectCH g 0 (n+i) (u i x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact linear_value g (u i) i n z (fun t ht => by rw [hz t ht]; simp)

theorem shift_mem (u : Op X) (i n : ℕ) (x : CH X 0) (hx : x ∈ degree X 0 n) :
    shift g u i x ∈ degree X 0 (n+i) := by
  rw [shift_apply g u i hx]
  exact projectCH_mem _ _ _ _

theorem project_on_degree (n k : ℕ) {x : CH X 0} (hx : x ∈ degree X 0 n) :
    projectCH g 0 k x = if n = k then x else 0 := by
  by_cases he : n = k
  · subst k; rw [if_pos rfl,projectCH_fix g hx]
  rw [if_neg he]
  obtain ⟨z,hz,rfl⟩ := hx
  have zero : part k z = 0 := by
    ext t
    rw [part_apply,Finsupp.zero_apply]
    split
    · rename_i ht
      by_contra hn
      exact he (Nat.cast_injective (R:=ℕ∞) ((hz t hn).symm.trans ht))
    · rfl
  change cl 0 (part k z) = 0
  rw [zero,map_zero]

theorem project_map (h : UniformCovers Y) [AlgebraicGeometry.IsNoetherian X]
    (f : CH X 0 →+ CH Y 0)
    (hf : ∀ {n x}, x ∈ degree X 0 n → f x ∈ degree Y 0 n) (k : ℕ) (x : CH X 0) :
    f (projectCH g 0 k x) = projectCH h 0 k (f x) := by
  suffices e : f.comp (projectCH g 0 k) = (projectCH h 0 k).comp f from DFunLike.congr_fun e x
  apply ext_prime
  intro t
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height X t)
  have hv : prime 0 t ∈ degree X 0 d := ⟨_,single_hom hd.symm,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,project_on_degree _ _ _ hv,
    project_on_degree _ _ _ (hf hv)]
  split <;> simp

#print axioms shift_mem
#print axioms project_map
end H4.Work.T05.Weight
end
