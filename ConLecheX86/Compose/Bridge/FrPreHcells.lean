import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Prove.F0.LayoutCells

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Prep ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F10.Prep (nflag)
open ConLecheX86.Prove.F10.Hoist (HImg HCells HNeeds HAcc OpFlag hoistV depsA depsBytes opName opNames)
open ConLecheX86.Prove.F10.FrMain (FlagsOK fm_names_dec)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc zbytes padOf_lt wr_from wr_at)
open ConLecheX86.Model.Layout (W_HOISTIX C_HOISTIX W_END W_S S_HOISTIX_BASE)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')

namespace ConLecheX86.Compose.Bridge.FrPreHcells

/-! ## The finite check on the op flags -/

/-- Every well-known name whose flag number is `8 + g` (`g < 15`) is op `g` (a finite check). -/
theorem wk_op_flag : ∀ k ∈ WkN.all, ∀ g < 15, (wkFlag k).toNat % 32 = 8 + g → k.name = opName g := by
  decide +kernel

/-- Op `g`'s name carries the flag number `8 + g` (a finite check). -/
theorem opName_flag : ∀ g < 15, (ConLecheX86.Link.flagOf (opName g)).toNat % 32 = 8 + g := by
  decide +kernel

/-- A name with the flag number `8 + g` is op `g`. -/
theorem flagOf_op {N : Name} {g : Nat} (hg : g < 15)
    (h : (ConLecheX86.Link.flagOf N).toNat % 32 = 8 + g) : N = opName g := by
  unfold ConLecheX86.Link.flagOf at h
  cases hf : WkN.all.find? (fun k => k.name == N) with
  | none => rw [hf] at h; simp at h; omega
  | some k =>
    rw [hf] at h
    have hk := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    rw [← beq_iff_eq.1 hp]
    exact wk_op_flag k hk g hg h

/-! ## The ghost and the three facts -/

/-- **The ghost of the hoist area at the state block `W`**: its base `W + W_HOISTIX` and its `C_HOISTIX` bytes,
all zero. -/
def hiW (W : BitVec 64) : HImg := ⟨at' W W_HOISTIX, List.replicate C_HOISTIX 0#8⟩

/-- **The ghost of the hoist area of a call**: `hiW (Wof a)`. -/
def hiOf (a : CallArgs) : HImg := hiW (Wof a)

variable [XHost]

end ConLecheX86.Compose.Bridge.FrPreHcells
