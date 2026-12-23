import ConLecheX86.F2.Prove.Store.GenMkTail2
import ConLecheX86.F2.Prove.Store.GenFix0
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk
open_if_ns ConLecheX86.Prove.Store.GenMk ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

/-- **The tail jump to `st_gen_fix0`**: as `fix_jump`, with `genFix0C` for `genFixC`. -/
theorem fix_jump0 {A : Type} {C : Contract A} {x : A} {xf : GenFix.Args} {F R : SepProp} {ra : Int64}
    {t s : MachineData}
    (hgf : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GenFix0.genFix0C.pre xf s.noMem ∗ (F ∗ R)))
    (hargs : GenFix0.genFix0C.args xf s.noMem) (hacc : GenFix0.genFix0C.acc xf s.noMem) (hstk : StackOK 0 s)
    (hpost : ∀ u, GenFix0.genFix0C.post xf s.noMem u ∗ F ⊢ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    {Q : MachineState → Prop} (hQ : ∀ st, C.Outcome 0 x R ra t st → Q st) :
    Runs (Kraken.Labels.label! "st_gen_fix0") s Q :=
  Contract.Meets.use hgf (call0_of_sat hal hdf hm) hargs hacc hstk
    (fun _ hst => Eventually.done _ (hQ _ (tail (xf := xf) hsp hsaved hkept hpost hres hends hst)))

end ConLecheX86.F2.Prove.Store.GenMk
