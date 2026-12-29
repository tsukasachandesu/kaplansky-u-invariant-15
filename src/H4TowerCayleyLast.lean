import H4TowerCayleyCut

/-! # 旗の二つの順序と最後の二次曲面の関数体

三次元の補空間を動かす体と、四段の旗から制限する体を一致させる。
最後の射影二次曲面の底射は projectiveBaseMap を使う。
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Kap15 Kap15.Nine H4.Generic.Cycles H4.Generic.Cycles.Product
open AlgebraicGeometry CategoryTheory H4.Work.T09.IndexDegree
open Kap15.H4Index Kap15.QuadricCycle.Chart Kap15.H4Coordinates
variable {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : Indices f t} (l : d.LastChart)

abbrev residual (p : l.M →+* E) : Fin 10 → E := fun i => p (l.ten i)

theorem residual_ne (p : l.M →+* E) (i) : residual l p i ≠ 0 :=
  (map_ne_zero p).mpr (l.nz i)

instance residualFact [NeZero (2:E)] (p : l.M →+* E) :
    Fact (∀ x : ChartFrac E 7, x^2 ≠ radicand (m := 7) (residual l p) + 0*x) :=
  chart_field _ (residual_ne l p)

instance residualIntegral [NeZero (2:E)] (p : l.M →+* E) :
    IsIntegral (projective (residual l p)) :=
  (projective_integral_open (m := 7) _ (residual_ne l p)).1

abbrev lastBase [NeZero (2:E)] (p : l.M →+* E) :=
  projectiveBaseMap (m := 7) (residual l p) (residual_ne l p)

theorem chart_map [NeZero (2:E)] (p : l.M →+* E) :
    ∃ g : d.T →+* (projective (residual l p)).functionField,
      ∀ x, g (l.t x) = lastBase l p (p x) := by
  obtain ⟨w,_,hw⟩ := chart_embedding (m := 7) p l.ten
  let e := projectiveField (m := 7) _ (residual_ne l p)
  refine ⟨e.toRingHom.comp (w.comp l.iso.symm.toRingHom), fun x => ?_⟩
  change e (w (l.iso.symm (l.t x))) = _
  rw [← l.onBase, RingEquiv.symm_apply_apply, hw]
  exact projectiveField_const _ (residual_ne l p) _

theorem flag_map [NeZero (2:E)] (p : l.M →+* E) :
    ∃ g : d.L →+* (projective (residual l p)).functionField,
      ∀ x : F, g (d.g (algebraMap F (Quad t) x)) = lastBase l p (p (l.r (d.u x))) := by
  obtain ⟨w,hw⟩ := chart_map l p
  refine ⟨w.comp d.j, fun x => ?_⟩
  rw [RingHom.comp_apply,d.square,l.eq]
  exact hw _

/-- 指数低下の場合に追加した体。六平面は十五変数から十六変数に移してから
    直交条件を課す。等長埋め込みはここで実際に構成する。 -/
theorem last_cut (ht : Aniso t) (drop : d.s 4 < 4) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : l.M →+* K),
      ChartPath l.M K p [19,17,15,13,11,9,7,5,3] ∧
      (∃ g : d.L →+* (projective (residual l p)).functionField,
        ∀ x : F, g (d.g (algebraMap F (Quad t) x)) = lastBase l p (p (l.r (d.u x)))) ∧
      Nonempty ((Diag (fun i => p (l.r (d.u (Kap15.coeff f i))))).Isometry
        (Diag (fun i => p (l.r (d.u (t i)))))) ∧
      ∀ (X U : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X]
        (q : X ⟶ Spec (.of (FieldOf K 16))) [IsProper q] (desc : DivisorCriterion q)
        (i : U ⟶ X) [IsOpenImmersion i],
        (∀ x : X, IsClosed ({x} : Set X) → x ∉ Set.range i →
          Meets 6 (fun k => p (l.r (d.u (t k)))) (atPoint q x)) →
        ∀ a : CH X 0, Low.openChow i 0 a = 0 → (16 : ℤ) ∣ cycleDegree q desc a := by
  obtain ⟨K,inst,p,path,div,_,e,_⟩ := Compare.last_drop l drop
  have cz : CharZero K := (RingHom.charZero_iff p.injective).mp inferInstance
  have := charZero_stage f
  have := d.qRun.path.neTwo
  have sq := d.split.map (p.comp l.r)
  have ss := l.split16.map p
  have hd : IsSquare (-(∏ i, p (l.ten i))) := by
    simpa only [map_neg,map_prod] using (l.tenData drop).2.1.map p
  refine ⟨K,inst,cz,p,path,flag_map l p,embed16 sq ss e,?_⟩
  intro X U hn q hq desc i hi h a ha
  refine degree_off q desc i _ (fun x hx hxi => ?_) a ha
  have dv := meets_degree (q := fun j => p (l.r (d.u (Kap15.coeff f j))))
    (fun j => (map_ne_zero _).mpr ((map_ne_zero _).mpr
      ((map_ne_zero _).mpr (Kap15.coeff_ne f j))))
    (fun j => (map_ne_zero _).mpr ((map_ne_zero _).mpr
      ((map_ne_zero _).mpr (anisotropic_coeff_ne_zero t ht j))))
    (fun j => (map_ne_zero p).mpr (l.nz9 j)) sq ss hd div e (h x hx hxi)
  exact_mod_cast dv

#print axioms chart_map
#print axioms flag_map
#print axioms last_cut
end H4.Tower.Cayley
end
