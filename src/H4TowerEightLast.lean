import H4TowerEightChart
import H4TowerEightComplete
import H4TowerEightCone
import PolyFront

/-! # 指数が下がる旗を八整除性の成り立つ共通体に移す
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Kap15 Kap15.Moving.Cone Kap15.H4Index Kap15.Nine
open H4.Work.T10.Family
variable {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : Indices f t} (l : d.LastChart)

/-- 等長写像で残余九変数をチャートの末尾に置く。底の体に関する
    可換性だけが必要であり、体の写像は旗から一方向で足りる。 -/
theorem common [CharZero E] (p : l.M →+* E) {w : Fin 10 → E}
    [Fact (∀ r : ChartFrac E 7, r ^ 2 ≠ radicand (m:=7) w + 0*r)]
    (hb : Aniso (Cayley.residual l p)) (hw : Aniso w)
    (e : (Diag w).IsometryEquiv (Diag (Cayley.residual l p))) :
    ∃ g : d.L →+* Chart (m:=7) w,
      ∀ x : F, g (d.g (algebraMap F (Quad t) x)) =
        algebraMap E (Chart (m:=7) w) (p (l.r (d.u x))) := by
  obtain ⟨z,hz,h⟩ := cone_change (m:=7) hw hb e
  obtain ⟨v,_,_,_⟩ := embed_standard (m:=7) hb hz h
  obtain ⟨u,_,hu⟩ := chart_embedding (m:=7) p l.ten
  refine ⟨v.toRingHom.comp (u.comp (l.iso.symm.toRingHom.comp d.j)),fun x => ?_⟩
  change v (u (l.iso.symm (d.j _))) = _
  rw [d.square,l.eq,RingHom.comp_apply,← l.onBase,RingEquiv.symm_apply_apply,hu]
  exact v.commutes _

include l in
/-- 最後に指数が下がっても、旗の共通拡大で全閉点の次数は八の倍数。 -/
theorem after_drop (drop : d.s 4 < 4) :
    ∃ (K : Type) (_ : Field K) (j : d.E →+* K) (g : d.L →+* K),
      (∀ x : F, g (d.g (algebraMap F (Quad t) x)) = j (d.u x)) ∧
        ∀ z : model (j.comp (d.u.comp f)), 8 ∣ residueDegree (proj (j.comp (d.u.comp f))) z := by
  obtain ⟨L,inst,p,path,div,hb,e,_⟩ := Compare.last_drop l drop
  have := charZero_stage f
  have := d.qRun.path.neTwo
  have cz : CharZero L := (RingHom.charZero_iff p.injective).mp inferInstance
  have hd : IsSquare (-(∏ i, p (l.ten i))) := by
    simpa only [map_neg,map_prod] using (l.tenData drop).2.1.map p
  obtain ⟨w,hw,eq,hdisc,⟨u⟩⟩ :=
    complete_one (n:=9) (fun i => (map_ne_zero _).mpr (l.nz9 i)) hb e hd
  have nz := anisotropic_coeff_ne_zero w hw
  have := chart_field (m:=7) w nz
  obtain ⟨g,hg⟩ := common l p hb hw u
  let k := (p.comp l.r).comp (d.u.comp f)
  have hs : SplitsThree (m:=8) (Kap15.coeff k) (Fin.tail w) := by
    rw [eq]
    exact d.split.map (p.comp l.r)
  have hv : NoZeroDivisors (NineAlg (Fin.tail w)) := by rw [eq]; exact div
  refine ⟨Chart (m:=7) w,inferInstance,(algebraMap L _).comp (p.comp l.r),g,hg,?_⟩
  exact chart_degree k nz hdisc hs hv

#print axioms common
#print axioms after_drop
end H4.Tower.Eight
end
