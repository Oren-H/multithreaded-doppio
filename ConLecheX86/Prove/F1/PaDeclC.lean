import ConLecheX86.Prove.F1.PaDeclFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.Exit ConLeche.Frontend
open ConLecheX86.Prove.F1 (end_mem bytesU Bnd Look below_of bnd_of cell_word)
open ConLecheX86.Model.Renum

namespace ConLecheX86.Prove.F1.PaDecl

open ConLecheX86.Prove.F1.Apply

variable [XHost]

/-- **The contract of `pa_decl`.** -/
def declC : Contract Args where
  pre x t := IdCells t.regs.r14.toBitVec x.m ∗ MaskScr t.regs.r14.toBitVec ∗ DeclCells t.regs.r14.toBitVec x.d ∗
    (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (wd x.lw 3 ↦₆₄* x.lps) ∗ (strPtr x.lw x.r ↦ᵣ x.sb)
  args x _ := LRecOK x ∧ Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap ∧ Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap ∧
    x.m.cap ≤ 2 ^ 32 ∧ DeclsOK x.ds x.d ∧ MaskRd x
  post x t _ := ∃∗ d' : DeclImg, ⌜DeclStep x d'⌝ ∗
    (IdCells t.regs.r14.toBitVec x.m ∗ MaskScr t.regs.r14.toBitVec ∗ DeclCells t.regs.r14.toBitVec d' ∗
      (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (wd x.lw 3 ↦₆₄* x.lps) ∗ (strPtr x.lw x.r ↦ᵣ x.sb))
  ends _ t a s := GiveUpAt t a s
  acc x t := DeclAcc t.regs.r14.toBitVec x.d ∧ RdOK x.m.nm.base (4 * x.m.cap) ∧
    RdOK x.m.ex.base (4 * x.m.cap) ∧ RdOK t.regs.rdi.toBitVec 96 ∧ RdOK (wd x.lw 3) (8 * x.lps.length) ∧
    RdOK (strPtr x.lw x.r) x.sb.length ∧ NamAcc t.regs.r14.toBitVec ∧ WrOK (xmB x.m.ex.base) (4 * x.m.xl)

end ConLecheX86.Prove.F1.PaDecl
