import H4EulerDivision
import H4EulerComposition
import H4EulerLift

/-! # 切断と合成射が補正群の次数を保つこと

生成元で証明した性質を v 倍・加法によって拡張する。切断回数・入力の
次数に上限を置かず、中間の底から押す場合にも同じ議論を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
local infixr:80 " ≫ₘ " => CategoryStruct.comp


open Cotangent
variable {P : Scheme.{0}}

theorem timesT_v (z : Carrier P) : timesV P z = (-2 : ℤ) • timesT z := by
  change (0,(-2 : ℤ) • z.1,(-2 : ℤ) • z.2.1) =
    ((-2 : ℤ) • (0 : CH P 8),(-2 : ℤ) • z.1,(-2 : ℤ) • z.2.1)
  rw [smul_zero]

theorem commutes_v (f : AddMonoid.End (Carrier P)) (h : ∀ z, f (timesT z) = timesT (f z))
    (z : Carrier P) : f (timesV P z) = timesV P (f z) := by
  rw [timesT_v,map_zsmul,h,timesT_v]

variable {k : Type} [Field k] [IsIntegral P] {p : P ⟶ Spec (.of k)}

theorem on_corrected (u : Terms p) (f : AddMonoid.End (Carrier P))
    (N : ℤ → AddSubgroup (Carrier P))
    (hv : ∀ d z, z ∈ N (d+3) → timesV P z ∈ N d)
    (shift : ∀ z, f (timesT z) = timesT (f z))
    (gen : ∀ W : Source p, f ((corrected u).gen W) ∈ N (Corrected.codim W))
    {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected u).M d) : f z ∈ N d := by
  let C := corrected u
  have power (W : Source p) (j : ℕ) (e : Corrected.codim W = d + 3*j) :
      f ((C.v ^ j) (C.gen W)) ∈ N d := by
    clear hz
    induction j generalizing d with
    | zero =>
      rw [show d = Corrected.codim W by omega]
      exact gen W
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply]
      change f (timesV P _) ∈ _
      rw [commutes_v _ shift]
      exact hv _ _ (ih (d:=d+3) (by omega))
  unfold Corrected.M at hz
  induction hz using Submodule.span_induction with
  | mem x h =>
    obtain ⟨W,j,_,e,rfl⟩ := h
    exact power W j (by omega)
  | zero => rw [map_zero]; exact (N d).zero_mem
  | add x y _ _ h g => rw [map_add]; exact (N d).add_mem h g
  | smul r x _ h =>
    rw [← ZMod.natCast_zmod_val r,Nat.cast_smul_eq_nsmul,map_nsmul]
    exact (N d).nsmul_mem h _

variable [CharZero k] [Smooth p]

theorem tau_local (W : Source p) (M : Models p) (N : Models (W.f ≫ₘ p))
    {d : ℤ} {z : Carrier W.Y} (hz : z ∈ (corrected (chernData N).terms).M d) :
    tau (cap M projections W) z ∈ localM W d := by
  rw [model_cap M (models p)]
  refine on_corrected _ _ (localM W) (fun _ _ h => local_times W h) (tau_t _) ?_ hz
  intro V
  rw [composite_generator]
  simpa only [add_zero] using local_push W V (local_basic (composite W V))

/-- 正の次数の切断と v で閉じていれば、相対次元が余る切断の商も同じ群に入る。 -/
theorem divided_closed {X : Scheme.{0}} (s : ℕ → AddMonoid.End (Carrier X))
    (N : ℤ → AddSubgroup (Carrier X))
    (hv : ∀ d {z}, z ∈ N (d+3) → timesV X z ∈ N d)
    (hs : ∀ i : ℕ, 0 < i → ∀ {a z}, z ∈ N a → s i z ∈ N (a+i))
    (m : ℕ) {d : ℤ} {z : Carrier X} (hz : z ∈ N d) :
    divided m s z ∈ N (d-m+3) := by
  have two (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : s i (s j z) ∈ N (d+(j+i : ℕ)) := by
    rw [Nat.cast_add,← add_assoc]
    exact hs i hi (hs j hj hz)
  unfold divided
  split
  · rw [show d - (m : ℤ) + 3 = d + ↑(1+1 : ℕ) by omega]
    refine (N _).add_mem (two 1 1 (by decide) (by decide)) (hv _ ?_)
    rw [show d + (↑(1+1 : ℕ) : ℤ) + 3 = d + ↑(5 : ℕ) by omega]
    exact (N _).add_mem ((N _).add_mem (two 1 4 (by decide) (by decide))
      (two 2 3 (by decide) (by decide))) (hs 5 (by decide) hz)
  split
  · apply hv
    rw [show d - (m : ℤ) + 3 + 3 = d + ↑(2+2 : ℕ) by omega]
    exact two 2 2 (by decide) (by decide)
  split
  · rw [show d - (m : ℤ) + 3 = d by omega]
    exact (N d).zsmul_mem hz _
  exact (N _).zero_mem

section
variable [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r) (M : Models p)

omit [QuasiCompact p] in
theorem cut_unit (n : ℕ) : cuts B l (chernData M) n (constTerm P (prime 8 (genericPoint P))) =
    Work.T06.send (chernData M) B
      (Work.T06.act B (List.replicate n l) (fundamental (chernData M) B)) := by
  have := source_noetherian p B
  have top : Work.T06.lift (pullB B 8) (constTerm P (prime 8 (genericPoint P))) =
      constTerm B.Y (prime 8 (genericPoint B.Y)) := by
    change (pullB B 8 (prime 8 (genericPoint P)),pullB B 8 0,pullB B 8 0) = _
    rw [map_zero,show pullB B 8 (prime 8 (genericPoint P)) = _ from flatPull_top B.f 8]
    rfl
  rw [cuts,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,top,
    tau_one,Work.T06.act,List.map_replicate,List.prod_replicate]

omit [QuasiCompact p] in
theorem uncut_unit : cuts B l (chernData M) 0 (constTerm P (prime 8 (genericPoint P))) =
    (corrected (chernData M).terms).gen B := by
  rw [cut_unit]
  exact basic _ _

include c

theorem cuts_graded (n : ℕ) {d : ℤ} {z : Carrier P}
    (hz : z ∈ (corrected (chernData M).terms).M d) :
    cuts B l (chernData M) n z ∈ (corrected (chernData M).terms).M (d+n-r) := by
  rw [model_data M (models p)] at hz ⊢
  let C := corrected (chernData (models p)).terms
  refine on_corrected _ _ (fun i => (C.M (i+n-r)).toAddSubgroup) ?_
    (cuts_shift B l _ n) (fun W => cuts_closed B l c W n) hz
  intro i y h
  change y ∈ C.M (i + 3 + n - r) at h
  rw [show i+3+n-r = i+n-r+3 by omega] at h
  exact C.v_mem _ h

theorem cut_graded (i : ℕ) {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected (chernData M).terms).M d) :
    cuts B l (chernData M) (r+i) z ∈ (corrected (chernData M).terms).M (d+i) := by
  have e := cuts_graded B l c M (r+i) hz
  rwa [show d + ↑(r+i : ℕ) - r = d+i by omega] at e

#print axioms tau_local
#print axioms cut_unit
#print axioms uncut_unit
#print axioms cuts_graded

theorem divided_mem_at (m : ℕ) {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected (chernData M).terms).M d) :
    divided m (fun i => cuts B l (chernData M) (r+i)) z ∈
      (corrected (chernData M).terms).M (d-m+3) := by
  let C := corrected (chernData M).terms
  exact divided_closed (fun i => cuts B l (chernData M) (r+i))
    (fun i => (C.M i).toAddSubgroup)
    (fun i {_} h => C.v_mem i h) (fun i _ {_ _} h => cut_graded B l c M i h) m hz

theorem divided_mem {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected (chernData M).terms).M d) :
    divided r (fun i => cuts B l (chernData M) (r+i)) z ∈
      (corrected (chernData M).terms).M (d-r+3) :=
  divided_mem_at B l c M r hz

end

/-- 余った相対次元が正のとき、補正順像は対応する次数の v 倍になる。 -/
theorem below_multiple (B : Source p) (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r) (M : Models p) {j : ℕ} (hj : j < r)
    {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected (chernData M).terms).M d) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    cuts B l (chernData M) j z ∈ (corrected (chernData M).terms).multiples (d+j-r) := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  have h := divided_mem_at B l c M (r-j) hz
  rw [show d - ↑(r-j : ℕ) + 3 = d+j-r+3 by omega] at h
  exact ⟨_,h,(below_divided B l c M (show r = r-j+j by omega) (by omega) z).symm⟩

/-- 任意の補正類で使える、超平面を挿入しない順像の v 倍性。 -/
theorem uncut_multiple (B : Source p) (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r) (M : Models p) (hr : 0 < r)
    {d : ℤ} {z : Carrier P} (hz : z ∈ (corrected (chernData M).terms).M d) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    cuts B l (chernData M) 0 z ∈ (corrected (chernData M).terms).multiples (d-r) := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  exact ⟨_,divided_mem B l c M hz,(uncut_divided B l c M hr z).symm⟩

#print axioms divided_closed
#print axioms divided_mem_at
#check below_multiple
#print axioms below_multiple
#print axioms divided_mem
#check uncut_multiple
#print axioms uncut_multiple

end H4.Stacks433.EulerGeometry
end
