import ConLecheX86.F2.Prove.F11.Blk.TailFlags2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCode2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail

open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove
open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo)

section Lemma

variable [XHost] (T : TierI)

theorem flags_runs {k nd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k)
    {a : IArgs T RbA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {p : BlockShape}
    {bits : Nat} {rt' : BitVec 64} {cw : List (BitVec 64)}
    (hpre : Pflags T nd a t s g p bits rt' cw)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 bits) g) s.dmem) :
    Runs (Kraken.Labels.label! "ib_read_block__flags") s (Tgt T nd a R ra t) := by
  rw [← RbCode.code_eq_text] at hk
  exact (flagsCuts T nd a R ra t g p bits rt' cw).runs_label
    (fun | .flags => flags_region T hk nd a R ra t g p bits rt' cw) .flags rfl hpre hmem

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
