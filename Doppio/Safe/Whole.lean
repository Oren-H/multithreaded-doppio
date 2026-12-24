module

public import Doppio.Start.Whole
public import Doppio.Safe.Args
public import Doppio.Safe.Calls

open Kraken.X64

public section

namespace ConLecheX86.Start.Safe

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem)

/-- **From the kernel's entry state with the command line `args` every run of the checked process ends at
`os_exit`.** -/
theorem start_safe {good : ByteArray → Prop} (G : Sets (host rest) image Ow Ar Rd Wr M0)
    (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    (htwo : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) (h64 : System.Platform.numBits = 64)
    (himg : X86WP.Heap.Heap) (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (p : Proc) (args : List (List UInt8)) (hs : StartState rest image himg args p)
    (hA : ReadingA Ar Wr M0 args p.m.data.regs.rsp.toBitVec p.m.data.dmem) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr)
      (@Ended (host rest) ⟨fun name => fileArg (args.drop 1) = some name, good⟩) p := by
  refine eventually_trans _ _ _ _
    (args_read rest image Ow Ar Rd Wr M0 ⟨fun name => fileArg (args.drop 1) = some name, good⟩ G E himg args p hs hA
      fun _ h => h) ?_
  rintro ⟨⟨d, pc⟩, inp⟩ (h | ⟨hpc, hin, hp, hNA, hInv⟩)
  · exact .done _ h
  · dsimp only at hpc hin hp hNA hInv
    subst hpc hin
    exact parsed_run rest image Ow Ar Rd Wr M0 _ G E himg
      (ready_run rest image Ow Ar Rd Wr M0 _ G E hcode hro himage himgset htwo h64 himg hI) d hp hNA hInv

end ConLecheX86.Start.Safe
