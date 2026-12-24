import ConLecheX86.Plain.F2.Prove.F1.PsLines6Cuts
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Code
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Read

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem ql_tmiss {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) :
    (Qlcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.tmiss g bi P) := by
  xenter hk
  have h0 := hpre.1
  xrun hk stops ["ps_plain__ql_slow"]
  xcut (.slow g)
  · exact h0.same
  · exact hm

set_option maxHeartbeats 4000000 in
theorem qp_tmiss {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) (P : List UInt8) :
    (Qpcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.tmiss g bi P) := by
  xenter hk
  have h0 := hpre.1
  xrun hk stops ["ps_plain__qp_slow"]
  xcut (.slow g)
  · exact h0.same
  · exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
