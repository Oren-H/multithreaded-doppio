import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Flush.FlushWF2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfterArena

open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)
open ConLecheX86.F2.Prove.Cap16.ZeroAfter (ZavArena)

private theorem getD_app {l₁ l₂ : List (BitVec 32)} {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

/-- **Piece (a1)**: the store after the zero step and the joined arena, its top and limit, and the access
facts. -/
theorem zavArena : ZavArena M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre
  have hRV := hpre.1
  have hWS := hpre.2.1
  have hp := hpre.2.2.1
  have hcap : w.s.core.store.cap = w.g.o.2.arenaEnd.toNat := hpre.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hwf2, htopZ, hZA, hA32, -⟩ :=
    ConLecheX86.F2.Prove.Cap16.PartZeroCM.stepOf M F11 Front Lw L W DF scan S B d s' g' w gw aw hp
  obtain ⟨-, hafter, hT, -, hM2, hPP, hVQ⟩ := hp
  have hT' : TiledW (capViewCM F11 Front M Lw) w.s w.g := hT
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hafter
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hafter
  subst hs
  subst hg
  have hw2 : w.st2.WF2 := hwf2
  obtain ⟨-, -, -, -, -, -, -, -, harena, -, -, -, hab, hlb, hpb, hal, hll, hpl, -, -, -, -, -, hcap2, -, -, -, -, -, hkp⟩ := hPP
  obtain ⟨hTC, -, harena', -, -, -⟩ := hM2
  have hl2 : w.img2.us.length = w.g.o.2.promoLimit.toNat := harena.len.trans hcap2
  have hl' : w.img'.us.length = w.g.o.2.arenaEnd.toNat := by
    rw [harena'.len]
    show (W.store w.s).cap = _
    rw [hWS w.s]
    exact hcap
  have hplsb : w.g.o.2.promoLimit.toNat = w.g.o.2.scrBase.toNat := hT'.pl_sb
  have hsbc : w.g.o.2.scrBase.toNat ≤ w.s.core.store.cap := hT'.sb_cap
  have hlen : (w.img2.us ++ w.img'.us.drop w.g.o.2.promoLimit.toNat).length = w.g.o.2.arenaEnd.toNat := by
    rw [List.length_append, List.length_drop, hl2, hl']
    omega
  have htop2 : w.st2.top ≤ w.img2.us.length := by rw [harena.len]; exact hw2.top_le
  have hag : ∀ j, j < w.st2.top →
      (w.img2.us ++ w.img'.us.drop w.g.o.2.promoLimit.toNat).getD j 0 = w.img2.us.getD j 0 :=
    fun j hj => getD_app (Nat.lt_of_lt_of_le hj htop2)
  have h2 := hw2.top_two
  refine ⟨ConLecheX86.Model.Store.retop_WF2 hwf2 htopZ hZA hA32, ⟨hlen, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  ·
    exact (hag 0 (by omega)).trans harena.unit0
  ·
    exact (hag 1 (by omega)).trans harena.unit1
  ·
    intro h ent hent
    change (w.st2.restrict (fun h => decide (h < w.st2.top)) w.g.o.2.scrBase.toNat
      w.g.o.2.arenaEnd.toNat).nodes[h]? = some ent at hent
    rw [ConLecheX86.Link.restrict_nodes] at hent
    split at hent
    · rename_i hK
      obtain ⟨hh, hf⟩ := harena.node h ent hent
      have hsp := (hw2.span h ent hent).2
      have hu := Node.units_pos ent.node
      refine ⟨?_, fieldsOK2_of_eq
        (fun m hm => hag m (by delta ConLecheX86.Model.Handle at *; omega)) hf⟩
      show HdrOK (hdrAt (w.img2.us ++ w.img'.us.drop w.g.o.2.promoLimit.toNat) h) ent.node ent.hdr
        ((w.st2.restrict (fun h => decide (h < w.st2.top)) w.g.o.2.scrBase.toNat
          w.g.o.2.arenaEnd.toNat).resBit h)
      rw [ConLecheX86.Link.restrict_resBit, hK, Bool.true_and]
      unfold hdrAt
      rw [hag h (by delta ConLecheX86.Model.Handle at *; omega)]
      exact hh
    · exact absurd hent (by simp)
  ·
    intro h ent hent
    change (w.st2.restrict (fun h => decide (h < w.st2.top)) w.g.o.2.scrBase.toNat
      w.g.o.2.arenaEnd.toNat).nodes[h]? = some ent at hent
    rw [ConLecheX86.Link.restrict_nodes] at hent
    split at hent
    · exact fvr_frame hw2.toWF (fun g eg hg => hag g (hw2.toWF.lt_top hg)) hent (harena.fvr h ent hent)
    · exact absurd hent (by simp)
  ·
    intro hA
    have hacc : StoreAcc2 B S w.g.w.img := (hVQ.1.2.1 hA).1
    have hent : w.g.w.img.us.length = w.g.o.2.arenaEnd.toNat :=
      hVQ.1.1.1.arena.len.trans hcap
    obtain ⟨hRa, hRl, hRp, hRf, hRo⟩ := hRV S B w.s w.g
    refine StoreAcc2.of_geom hacc (hlen.trans hent.symm) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨hkp.1.trans (hTC.keep.1.trans hRf), hkp.2.trans (hTC.keep.2.trans hRo)⟩
    · exact hab.trans (hTC.base_app.1.trans (congrArg HotImg.base hRa))
    · exact hal.trans (hTC.base_app.2.trans (congrArg HotImg.lg hRa))
    · exact hlb.trans (hTC.base_lam.1.trans (congrArg HotImg.base hRl))
    · exact hll.trans (hTC.base_lam.2.trans (congrArg HotImg.lg hRl))
    · exact hpb.trans (hTC.base_pi.1.trans (congrArg HotImg.base hRp))
    · exact hpl.trans (hTC.base_pi.2.trans (congrArg HotImg.lg hRp))

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfterArena
