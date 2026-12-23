import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.F2.FlushCone.Cap16.FrontEnv
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.F2.Prove.F9.FlushInstCapM
import ConLecheX86.F2.Prove.F9.FlushInstComp0
import ConLecheX86.F2.Prove.F9.FlushInstTheM
import ConLecheX86.F2.Prove.F9.RetopLink
import ConLecheX86.F2.M4a.FrontPacked
import ConLecheX86.F2.FlushCone.Cap16.PartEnvFacts
import ConLecheX86.F2.FlushCone.Cap16.PartRetopEntry
import ConLecheX86.F2.M4a.FrontLinks
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R
import ConLecheX86.Hand.F2.Prove.F9.RetopLinkR
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.Head.KnotLinkB

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM tiles_of_node_below theFlushCM)
open ConLecheX86.F2.Prove.F9.ClCheckCap (retopSt GtRSm RetopHyp movedG tierOkSm)
open ConLecheX86.F2.Flush.Tiers (scrBase)

namespace ConLecheX86.F2.Prove.Cap16.PartTiled

section
variable [XHost] {L2 : Lim2} {F11 Front : Outer L2} {M : LMap} {Ln : Nat}
  {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}

theorem movedG_env (g : DG (theOuterCM F11 Front M Ln)) (wt : List (BitVec 32)) :
    (movedG F11 Front M Ln g wt).w.env = g.w.env := rfl

omit [XHost] in
/-- **THE RECORDS BELOW THE SCAN MARK, WHEN THE MARK IS ENV'S FIRST FREE WORD**. -/
theorem scanBelow_at_top {s : St L2} {img : ConLecheX86.Prove.Store.StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg} {sb : Nat} (hwf : s.core.store.WF2)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep s.core.store (fvW s) img e)
    (hdec : ((fvW s).base.decode s.core.store).isSome = true)
    (hsb : s.core.store.top ≤ sb) :
    ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow s e e.et sb := by
  refine ⟨e.off.length, Nat.le_refl _, Nat.le_of_eq hrep.off_len, ?_, ?_⟩
  · simp
  · intro k hk c o hc ho
    have hc' : (fvW s).base.consts[k]? = some c := hc
    refine ⟨?_, (hrep.crec k c o hc' ho).1, ?_⟩
    · intro h hh
      exact Nat.lt_of_lt_of_le
        (ConLecheX86.F2.Prove.Cap16.EnvFacts.live_of_decode hwf hdec hc' h hh).1 hsb
    · intro hk4 hc5
      refine ⟨hrep.tables_in k c o hc' ho hk4 hc5, ?_⟩
      intro h hh
      have hlen : e.off.length = (fvW s).base.consts.size := hrep.off_len
      have hks : k < (fvW s).base.consts.size := by omega
      have hTk : ConLecheX86.Prove.Env.tableOfK (fvW s) e.ews e.off k
          = some (ConLecheX86.Prove.Env.tableAt e.ews (ConLecheX86.Prove.Env.c5Of e.ews o) c) := by
        simp only [ConLecheX86.Prove.Env.tableOfK, hc', ho]
        simp [hk4, hc5]
      have hmem : ConLecheX86.Prove.Env.tableAt e.ews (ConLecheX86.Prove.Env.c5Of e.ews o) c
          ∈ (fvW s).base.tables.toList := by
        rw [hrep.tables]
        exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hks, hTk⟩
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hmem
      have hti : (fvW s).base.tables[i]?
          = some (ConLecheX86.Prove.Env.tableAt e.ews (ConLecheX86.Prove.Env.c5Of e.ews o) c) :=
        Array.getElem?_eq_some_iff.mpr ⟨by simpa using hi, by simpa using hgi⟩
      exact Nat.lt_of_lt_of_le
        (ConLecheX86.F2.Prove.Cap16.EnvFacts.tables_live_of_decode hwf hdec hti h hh).1 hsb

/-! ## Three more facts at the entry -/

end

end ConLecheX86.F2.Prove.Cap16.PartTiled
