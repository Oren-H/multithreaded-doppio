import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.Hand.Prove.F5c.GxEntry2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Lx ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Prove.F5c.ILPX

variable [XHost]

/-- The 29 regions of the walk's cut table, at every bound `N` whose smaller bounds meet `goCbX` (`Hyps`). -/
structure Arms (V : Tables2) (dm : Nat) : Prop where
  entry : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.entry)
  notapp : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.notapp)
  appF : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (ls : LS V),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appF f a ls)
  appA : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (s1 : ILPX) (ls : LS V),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appA f a f' s1 ls)
  behk : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f' a' : Nat) (ls : LS V),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.behk f' a' ls)
  appT : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f' a' : Nat) (ls : LS V),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appT f' a' ls)
  aout : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.aout r ls)
  const : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (vs : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.const n vs w0 w1 w2 w3)
  lmiss : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (vs : Nat) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.lmiss n vs w2 w3)
  el : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.el n vs hs need i cells ls w2)
  look : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) (p j : Nat),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.look n vs hs need i cells ls w2 p j)
  found : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) (j : Nat),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.found n vs hs need i cells ls w2 j)
  put : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (r : Nat) (ls : LS V) (w2 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.put n vs hs need i cells r ls w2)
  np : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.np n vs hs need i cells ls w2)
  new : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.new n vs hs need i cells ls w2)
  constMk : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (vs : Nat) (vs' : Nat) (ls : LS V) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.constMk n vs vs' ls w2 w3)
  sort : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (u : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.sort u w0 w1 w2 w3)
  bin : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (b : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.bin ty b w0 w1 w2 w3)
  binT : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (b : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.binT ty b ls w0 w1 w2 w3)
  binB : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (b : Nat) (ty' : Nat) (s1 : ILPX) (ls : LS V) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.binB ty b ty' s1 ls w1 w2 w3)
  fvar : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (idx : Nat) (ty : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.fvar idx ty w0 w1 w2 w3)
  fvarT : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (idx : Nat) (ty : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.fvarT idx ty ls w0 w1 w2 w3)
  lett : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.lett ty v b w0 w1 w2 w3)
  letT : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.letT ty v b ls w0 w1 w2 w3)
  letV : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (ty' : Nat) (s1 : ILPX) (ls : LS V) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.letV ty v b ty' s1 ls w1 w2 w3)
  letB : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (ty' : Nat) (v' : Nat) (s1 : ILPX) (s2 : ILPX) (ls : LS V) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.letB ty v b ty' v' s1 s2 ls w2 w3)
  proj : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (sn : Nat) (i : Nat) (e : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.proj sn i e w0 w1 w2 w3)
  projE : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (sn : Nat) (i : Nat) (e : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.projE sn i e ls w0 w1 w2 w3)
  out : ∀ (N : Nat) (_ : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.out r ls w0 w1 w2 w3)

/-- **The walk at every bound**, when its 29 regions hold. -/
theorem goCbX_meets_of {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (A : Arms V dm) (cal : Callees V dm) :
    ∀ N, (goCbX V N).Meets 0 (Kraken.Labels.label! "inst_lparams_gx") := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have H : Hyps V dm N := ⟨cal, fun N' h => askCbX_meets hk (ih N' h)⟩
    intro x R ra t hcall hargs hacc _
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V N x R ra t).runs_label (fun
      | .entry => A.entry N H x R ra t
      | .notapp => A.notapp N H x R ra t
      | .appF f a ls => A.appF N H x R ra t f a ls
      | .appA f a f' s1 ls => A.appA N H x R ra t f a f' s1 ls
      | .behk f' a' ls => A.behk N H x R ra t f' a' ls
      | .appT f' a' ls => A.appT N H x R ra t f' a' ls
      | .aout r ls => A.aout N H x R ra t r ls
      | .const n vs w0 w1 w2 w3 => A.const N H x R ra t n vs w0 w1 w2 w3
      | .lmiss n vs w2 w3 => A.lmiss N H x R ra t n vs w2 w3
      | .el n vs hs need i cells ls w2 => A.el N H x R ra t n vs hs need i cells ls w2
      | .look n vs hs need i cells ls w2 p j => A.look N H x R ra t n vs hs need i cells ls w2 p j
      | .found n vs hs need i cells ls w2 j => A.found N H x R ra t n vs hs need i cells ls w2 j
      | .put n vs hs need i cells r ls w2 => A.put N H x R ra t n vs hs need i cells r ls w2
      | .np n vs hs need i cells ls w2 => A.np N H x R ra t n vs hs need i cells ls w2
      | .new n vs hs need i cells ls w2 => A.new N H x R ra t n vs hs need i cells ls w2
      | .constMk n vs vs' ls w2 w3 => A.constMk N H x R ra t n vs vs' ls w2 w3
      | .sort u w0 w1 w2 w3 => A.sort N H x R ra t u w0 w1 w2 w3
      | .bin ty b w0 w1 w2 w3 => A.bin N H x R ra t ty b w0 w1 w2 w3
      | .binT ty b ls w0 w1 w2 w3 => A.binT N H x R ra t ty b ls w0 w1 w2 w3
      | .binB ty b ty' s1 ls w1 w2 w3 => A.binB N H x R ra t ty b ty' s1 ls w1 w2 w3
      | .fvar idx ty w0 w1 w2 w3 => A.fvar N H x R ra t idx ty w0 w1 w2 w3
      | .fvarT idx ty ls w0 w1 w2 w3 => A.fvarT N H x R ra t idx ty ls w0 w1 w2 w3
      | .lett ty v b w0 w1 w2 w3 => A.lett N H x R ra t ty v b w0 w1 w2 w3
      | .letT ty v b ls w0 w1 w2 w3 => A.letT N H x R ra t ty v b ls w0 w1 w2 w3
      | .letV ty v b ty' s1 ls w1 w2 w3 => A.letV N H x R ra t ty v b ty' s1 ls w1 w2 w3
      | .letB ty v b ty' v' s1 s2 ls w2 w3 => A.letB N H x R ra t ty v b ty' v' s1 s2 ls w2 w3
      | .proj sn i e w0 w1 w2 w3 => A.proj N H x R ra t sn i e w0 w1 w2 w3
      | .projE sn i e ls w0 w1 w2 w3 => A.projE N H x R ra t sn i e ls w0 w1 w2 w3
      | .out r ls w0 w1 w2 w3 => A.out N H x R ra t r ls w0 w1 w2 w3) .entry rfl
      ⟨rfl, entry_facts hdf hargs hacc hal⟩ hmem

/-- **`inst_lparams_gx` meets `ilpGXC V`**, when the walk's 29 regions hold. -/
theorem ilpGX_meets_of {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (A : Arms V dm) (cal : Callees V dm) :
    (ilpGXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_gx") := by
  intro x R ra t hcall hargs hacc hstk
  exact goCbX_meets_of hk A cal (t.regs.rsp.toBitVec.toNat + 1) x R ra t hcall
    ⟨hargs, by have h : t.noMem.regs = t.regs := rfl; rw [h]; omega⟩ hacc hstk

/-- **`inst_lparams_ask` meets `ilpAskC V`**, when the walk's 29 regions hold. -/
theorem ilpAsk_meets_of {V : Tables2} {dm k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (A : Arms V dm) (cal : Callees V dm) :
    (ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask") := by
  intro x R ra t hcall hargs hacc hstk
  exact askCbX_meets hk (goCbX_meets_of hk A cal (t.regs.rsp.toBitVec.toNat + 1)) x R ra t hcall
    ⟨hargs, by have h : t.noMem.regs = t.regs := rfl; rw [h]; omega⟩ hacc hstk

end ConLecheX86.Hand.Prove.F5c.ILPX
