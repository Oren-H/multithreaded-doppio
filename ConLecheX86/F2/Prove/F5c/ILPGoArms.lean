import ConLecheX86.F2.Prove.F5c.ILPGoCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F5c.ILPGo

variable [XHost]

/-- The 21 regions of the walk's cut table, at every bound `N` whose smaller bounds meet `goCb` (`Hyps`). -/
structure Arms (V : Tables2) (dm : Nat) : Prop where
  entry : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.entry)
  miss : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) .miss
  app : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (a : Nat),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.app f a)
  appF : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (a : Nat) (ls : LS V),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.appF f a ls)
  appA : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (a : Nat) (f' : Nat) (s1 : ILPS) (ls : LS V),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.appA f a f' s1 ls)
  appT : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (a : Nat) (f' : Nat) (a' : Nat) (s1 : ILPS) (ls : LS V),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.appT f a f' a' s1 ls)
  const : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (vs : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.const n vs w0 w1 w2 w3)
  constLoop : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (vs : Nat) (hs : List Handle) (need : Nat) (i : Nat) (cells : List (BitVec 32)) (ls : LS V),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.constLoop n vs hs need i cells ls)
  constMk : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (vs : Nat) (vs' : Nat) (ls : LS V) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.constMk n vs vs' ls w2 w3)
  sort : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (u : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.sort u w0 w1 w2 w3)
  bin : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (b : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.bin ty b w0 w1 w2 w3)
  binT : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (b : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.binT ty b ls w0 w1 w2 w3)
  binB : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (b : Nat) (ty' : Nat) (s1 : ILPS) (ls : LS V) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.binB ty b ty' s1 ls w1 w2 w3)
  fvar : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (idx : Nat) (ty : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.fvar idx ty w0 w1 w2 w3)
  fvarT : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (idx : Nat) (ty : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.fvarT idx ty ls w0 w1 w2 w3)
  lett : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.lett ty v b w0 w1 w2 w3)
  letT : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.letT ty v b ls w0 w1 w2 w3)
  letV : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (ty' : Nat) (s1 : ILPS) (ls : LS V) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.letV ty v b ty' s1 ls w1 w2 w3)
  letB : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty : Nat) (v : Nat) (b : Nat) (ty' : Nat) (v' : Nat) (s1 : ILPS) (s2 : ILPS) (ls : LS V) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.letB ty v b ty' v' s1 s2 ls w2 w3)
  proj : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (sn : Nat) (i : Nat) (e : Nat) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.proj sn i e w0 w1 w2 w3)
  projE : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (sn : Nat) (i : Nat) (e : Nat) (ls : LS V) (w0 : BitVec 64) (w1 : BitVec 64) (w2 : BitVec 64) (w3 : BitVec 64),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.projE sn i e ls w0 w1 w2 w3)
  out : ∀ (N : Nat) (_ : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V),
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.out r ls)

/-- **The walk at every bound**, when its 22 regions hold. -/
theorem goCb_meets_of {V : Tables2} {dm : Nat} (A : Arms V dm) (cal : Callees V dm) :
    ∀ N, (goCb V N).Meets 0 (Kraken.Labels.label! "inst_lparams_go") := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have H : Hyps V dm N := ⟨cal, fun N' h => ih N' h⟩
    intro x R ra t hcall hargs hacc _
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V N x R ra t).runs_label (fun
      | .entry => A.entry N H x R ra t
      | .miss => A.miss N H x R ra t
      | .app f a => A.app N H x R ra t f a
      | .appF f a ls => A.appF N H x R ra t f a ls
      | .appA f a f' s1 ls => A.appA N H x R ra t f a f' s1 ls
      | .appT f a f' a' s1 ls => A.appT N H x R ra t f a f' a' s1 ls
      | .const n vs w0 w1 w2 w3 => A.const N H x R ra t n vs w0 w1 w2 w3
      | .constLoop n vs hs need i cells ls => A.constLoop N H x R ra t n vs hs need i cells ls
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
      | .out r ls => A.out N H x R ra t r ls) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

/-- **`inst_lparams_go` meets `ilpGoKC V`** (the live slots of kind 0 kept), when the walk's 22 regions hold. -/
theorem ilpGo_meets_ofK {V : Tables2} {dm : Nat} (A : Arms V dm) (cal : Callees V dm) :
    (ilpGoKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact goCb_meets_of A cal (t.regs.rsp.toBitVec.toNat + 1) x R ra t hcall
    ⟨hargs, by have h : t.noMem.regs = t.regs := rfl; rw [h]; omega⟩ hacc hstk

/-- **`inst_lparams_go` meets `ilpGoC V`**, when the walk's 22 regions hold. -/
theorem ilpGo_meets_of {V : Tables2} {dm : Nat} (A : Arms V dm) (cal : Callees V dm) :
    (ilpGoC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go") :=
  ilpGoKC_meets (ilpGo_meets_ofK A cal)

end ConLecheX86.F2.Prove.F5c.ILPGo
