import ConLecheX86.F2.Prove.Walk.LrQBase
import ConLecheX86.F2.Prove.Walk.SpineCode
import ConLecheX86.F2.Prove.Walk.LrBKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.B.S
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

noncomputable def cuts (V : Tables2) (Λ : LvSide) (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (QCut V Λ) where
  lab
    | .entry => "inst_lr_go_s" | .ntab .. => "inst_lr_go_s__ntab" | .out .. => "inst_lr_go_s__out"
    | .kn .f .. => "inst_lr_go_s__fn" | .kn .a .. => "inst_lr_go_s__an" | .kl .f .. => "inst_lr_go_s__fl" | .kl .a .. => "inst_lr_go_s__al" | .kw .f .. => "inst_lr_go_s__fw" | .kw .a .. => "inst_lr_go_s__app"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false
    | .kn σ κ c => fun s => InL x t s 8 κ.rb κ.d ∧ s.regs.rdi.toBitVec.toNat = κ.c ∧ Done x t c.st κ σ.site ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∧ c.st.decodeE κ.c = some κ.E ∧ c.st.hasLP κ.c = false
    | .kl σ κ c => fun s => InL x t s 8 κ.rb κ.d ∧ s.regs.rdi.toBitVec.toNat = κ.c ∧ Done x t c.st κ σ.site ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∧ c.st.decodeE κ.c = some κ.E ∧ c.st.hasLP κ.c = true ∧
        lbrCut c.st κ.c κ.d = true
    | .kw σ κ st c r => fun s => InL x t s 8 κ.rb κ.d ∧ s.regs.rax.toBitVec.toNat = r ∧ Done x t st κ σ.site ∧
        Ans x t.regs.r15.toBitVec t.regs.r14.toBitVec κ st c r
    | .ntab c f' a' => fun s => InL x t s 8 (BitVec.ofNat 64 f') (dOf t) ∧ s.regs.r9.toBitVec = pack f' a' ∧
        c.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → st3.WF2 → Ext c.st st3 →
          go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st = some (r, st3) ∧
            Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) st3 r) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c
    | .out c r => fun s => InL x t s 8 s.regs.rbx.toBitVec (dOf t) ∧ s.regs.rax.toBitVec.toNat = r ∧
        go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st = some (r, c.st) ∧
        Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) c.st r ∧ (c.st.decodeE r).isSome ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R))
    | .kn _ _ c | .kl _ _ c | .kw _ _ _ c _ | .ntab c _ _ | .out c _ => fun _ => Satisfies (frameQ t ra dd ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
  meas
    | .entry => fun _ => 60 | .kn .f .. | .kl .f .. => fun _ => 40 | .kw .f .. => fun _ => 39 | .kn .a .. | .kl .a .. => fun _ => 38 | .kw .a .. => fun _ => 37
    | .ntab .. => fun _ => 36 | .out .. => fun _ => 1

end ConLecheX86.F2.Prove.Walk.Lr.B.S
