import ConLecheX86.F2.Compose.Values.OrdRoomFc
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F1.PgViewC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F1.PgView (RestFam)
open ConLecheX86.Prove.F1.Decl (DeclsOK)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.FrMainC16 (OrdRoom BcapKeep)
open ConLecheX86.F2.Compose.Values.FrPreDeclM (declImg0)
open ConLecheX86.F2.Compose.Values.FrPreM (orderGhost)
open ConLecheX86.F2.Compose.Values.OrdRoomFc (KeepsCaps)

namespace ConLecheX86.F2.Compose.Values.FrArgsFc

variable [X86WP.XHost]

namespace Fam

end Fam

open ConLecheX86.F2.Prove.F1.PgView (lineFc)

theorem fr_args_c16_wiOf {T : ConLecheX86.F2.Prove.F10.BiInit.BiTabs} {M : LMap} {L : Nat} (hM : M.Is L)
    {room : Room} {preB : List (BitVec 8)} (W : BitVec 64) (e : MachineData)
    (x : ConLecheX86.F2.Prove.F10.FrMainC16.Args T (lineFc M.cStrbuf) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (hwi : x.wi.d = declImg0 M W)
    (ho : x.o = orderGhost M W)
    (hbi : ConLecheX86.F2.Prove.F10.BiInit.ArgsOK x.bi)
    (hbf : ConLecheX86.F2.Prove.F10.FrMainC16.BiFlags x.bi)
    (hids : IdsRoom x.ids)
    (hdecls : DeclsOK #[] ((lineFc M.cStrbuf).d x.wi))
    (hfok : ConLecheX86.Prove.Store.LitResOK x.bi.st ((lineFc M.cStrbuf).lit x.wi) ∧ ∀ rN p, Builtin.runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some rN →
      startMF2 rN.st = .ok p → (lineFc M.cStrbuf).ok #[] p x.wi)
    (hpre : preB.length < 2 ^ 64)
    (hinB : x.inB.length < 2 ^ 64)
    (hneeds : ∀ st img all d, ConLecheX86.F2.Prove.F10.FrMainC16.NeedsFrom st img all d →
      d.cap = ((lineFc M.cStrbuf).d x.wi).cap → d.bcap = ((lineFc M.cStrbuf).d x.wi).bcap →
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV.needs st img all d x.hi) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.frMainC T (lineFc M.cStrbuf) room ConLecheX86.F2.Prove.F10.HoistRoom.hoistV
      preB).args x e := by
  have hord : OrdRoom (lineFc M.cStrbuf) x.wi x.o := by
    rw [ho]
    exact ConLecheX86.F2.Compose.Values.OrdRoomFc.ordRoom_wiOf hM W M.cStrbuf x.wi hwi
  have hbk : BcapKeep (lineFc M.cStrbuf) x.wi :=
    ConLecheX86.F2.Compose.Values.OrdRoomFc.bcapKeep_wiOf M.cStrbuf x.wi
  exact ⟨hbi, hbf, hids, hdecls, hfok, hpre, hinB, hord, hbk, hneeds⟩

end ConLecheX86.F2.Compose.Values.FrArgsFc
