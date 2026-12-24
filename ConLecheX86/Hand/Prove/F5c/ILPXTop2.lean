import ConLecheX86.Hand.Prove.F5c.ILPXTop2Entry
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Idl
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Walk
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Note
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Ks
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Npok
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Npfull

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.F5c (ilpC ilpKC)
open ConLecheX86.F2.Prove.F5c.ILPTop (ilpPC ilpPC_true ilpPC_false)
open ConLecheX86.Hand.Lx (LXArgs ilpXC ilpXKC ilpAskC)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

/-- **`inst_lparams_x` meets `ilpXPC V p`** on every host that holds the text at `k`, when the base `inst_lparams`
meets `ilpPC V p` and `inst_lparams_ask` meets `ilpAskC V`. -/
theorem ilpx2_meets_ofP {V : Tables2} {p : Prop} {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hilp : (ilpPC V p).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hask : (ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask")) :
    (ilpXPC V p).Meets 0 (Kraken.Labels.label! "inst_lparams_x") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label (fun
    | .entry => r_entry hk hilp x R ra t
    | .idl i => r_idl hk x R ra t i
    | .walk => r_walk hk x R ra t
    | .npold => r_npold hk x R ra t
    | .nh => r_nh hk x R ra t
    | .npnote pws pa => r_npnote hk x R ra t pws pa
    | .npok pws pa => r_npok hk hask x R ra t pws pa
    | .npfull => r_npfull hk hilp x R ra t) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

/-- **`inst_lparams_x` meets `ilpXKC V`** (the live slots of memo kind 0 kept) on every host that holds the text at
`k`, when the base `inst_lparams` meets `ilpKC V` and `inst_lparams_ask` meets `ilpAskC V`. -/
theorem ilpx2_meets_ofK {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hilp : (ilpKC V).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hask : (ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask")) :
    (ilpXKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x") :=
  ilpXPC_true V ▸ ilpx2_meets_ofP hk ((ilpPC_true V).symm ▸ hilp) hask

/-- **`inst_lparams_x` meets `ilpXC V`** on every host that holds the text at `k`, when the base `inst_lparams`
meets `ilpC V` and `inst_lparams_ask` meets `ilpAskC V`. -/
theorem ilpx2_meets_of {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hilp : (ConLecheX86.F2.Prove.F5c.ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hask : (ConLecheX86.Hand.Lx.ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask")) :
    (ConLecheX86.Hand.Lx.ilpXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x") :=
  ilpXPC_false V ▸ ilpx2_meets_ofP hk ((ilpPC_false V).symm ▸ hilp) hask

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
