import ConLecheX86.F2.Prove.Walk.LrBCuts
import ConLecheX86.F2.Prove.Walk.LrWasCuts
import ConLecheX86.F2.Prove.Walk.LrWasBC
import ConLecheX86.F2.Prove.Walk.LrBWasCode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Walk.GoM (frame3 frame5 binNode mkB)

open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was.B

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

/-- The registers inside an arm, `j` bytes below the return cell. -/
def InL (x : LrArgs V Λ) (t s : MachineData) (j : Nat) (bx : BitVec 64) (d : Nat) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 j ∧ s.regs.rbx.toBitVec = bx ∧
    s.regs.rbp.toBitVec.toNat = d ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13.toBitVec = keyN 0 d x.gen.toNat ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 672

variable [XHost]

noncomputable def cuts (V : Tables2) (Λ : LvSide) (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V Λ) where
  lab
    | .entry => "inst_lr_was_b" | .miss => "inst_lr_was_b__miss" | .notapp => "inst_lr_was_b__notapp"
    | .proj .. => "inst_lr_was_b__proj" | .letE .. => "inst_lr_was_b__let" | .ntab .. => "inst_lr_was_b__ntab"
    | .out .. => "inst_lr_was_b__out"
    | .kn .f .. => "inst_lr_was_b__fn" | .kn .a .. => "inst_lr_was_b__an" | .kn .t .. => "inst_lr_was_b__tn" | .kn .b .. => "inst_lr_was_b__bn"
    | .kn .u .. => "inst_lr_was_b__un" | .kn .v .. => "inst_lr_was_b__vn" | .kn .w .. => "inst_lr_was_b__wn" | .kn .x .. => "inst_lr_was_b__xn"
    | .kl .f .. => "inst_lr_was_b__fl" | .kl .a .. => "inst_lr_was_b__al" | .kl .t .. => "inst_lr_was_b__tl" | .kl .b .. => "inst_lr_was_b__bl"
    | .kl .u .. => "inst_lr_was_b__ul" | .kl .v .. => "inst_lr_was_b__vl" | .kl .w .. => "inst_lr_was_b__wl" | .kl .x .. => "inst_lr_was_b__xl"
    | .kw .f .. => "inst_lr_was_b__fw" | .kw .a .. => "inst_lr_was_b__app" | .kw .t .. => "inst_lr_was_b__tw" | .kw .b .. => "inst_lr_was_b__bw"
    | .kw .u .. => "inst_lr_was_b__uw" | .kw .v .. => "inst_lr_was_b__vw" | .kw .w .. => "inst_lr_was_b__ww" | .kw .x .. => "inst_lr_was_b__xw"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        s.regs.rdi = t.regs.rdi ∧ x.pl = placeL x t
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rdx.toBitVec = keyL x t ∧ s.regs.rcx.toBitVec = slotL x t
    | .kn σ κ c => fun s => InL x t s σ.depth κ.rb κ.d ∧ s.regs.rdi.toBitVec.toNat = κ.c ∧ Done x t c.st κ σ ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∧ c.st.decodeE κ.c = some κ.E ∧ c.st.hasLP κ.c = false
    | .kl σ κ c => fun s => InL x t s σ.depth κ.rb κ.d ∧ s.regs.rdi.toBitVec.toNat = κ.c ∧ Done x t c.st κ σ ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∧ c.st.decodeE κ.c = some κ.E ∧ c.st.hasLP κ.c = true ∧
        lbrCut c.st κ.c κ.d = true
    | .kw σ κ st c r => fun s => InL x t s σ.depth κ.rb κ.d ∧ s.regs.rax.toBitVec.toNat = r ∧ Done x t st κ σ ∧
        Ans x t.regs.r15.toBitVec t.regs.r14.toBitVec κ st c r
    | .notapp => fun s => InL x t s 24 t.regs.rdi.toBitVec (dOf t) ∧
        ∀ f a, x.st.viewE? (hOf t) ≠ some (.app f a)
    | .proj sn i e _ _ => fun s => InL x t s 40 t.regs.rdi.toBitVec (dOf t) ∧
        x.st.viewE? (hOf t) = some (.proj sn i e)
    | .letE u v b _ _ => fun s => InL x t s 40 t.regs.rdi.toBitVec (dOf t) ∧ dOf t + 1 < satLbr ∧
        x.st.viewE? (hOf t) = some (.letE u v b)
    | .ntab c f' a' => fun s => InL x t s 24 (BitVec.ofNat 64 f') (dOf t) ∧ s.regs.r9.toBitVec = pack f' a' ∧
        c.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → st3.WF2 → Ext c.st st3 →
          go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st = some (r, st3) ∧
            Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) st3 r) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c
    | .out c r => fun s => InL x t s 24 s.regs.rbx.toBitVec (dOf t) ∧ s.regs.rax.toBitVec.toNat = r ∧
        go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st = some (r, c.st) ∧
        Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) c.st r ∧ (c.st.decodeE r).isSome ∧
        LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c
  mem
    | .entry | .miss => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R))
    | .kn σ κ c | .kl σ κ c | .kw σ κ _ c _ => fun _ => Satisfies (frameL x t ra dd κ σ.depth ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
    | .notapp => fun _ => Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R))
    | .proj _ _ _ w0 w1 | .letE _ _ _ w0 w1 => fun _ => Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, w0, w1⟩ 40 ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R))
    | .ntab c _ _ | .out c _ => fun _ => Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
  meas
    | .entry => fun _ => 60 | .miss => fun _ => 59 | .notapp => fun _ => 58 | .proj .. => fun _ => 57
    | .letE .. => fun _ => 56
    | .kn .f .. | .kl .f .. => fun _ => 40 | .kw .f .. => fun _ => 39 | .kn .a .. | .kl .a .. => fun _ => 38
    | .kw .a .. => fun _ => 37 | .ntab .. => fun _ => 36
    | .kn .t .. | .kl .t .. => fun _ => 30 | .kw .t .. => fun _ => 29 | .kn .b .. | .kl .b .. => fun _ => 28
    | .kw .b .. => fun _ => 27
    | .kn .u .. | .kl .u .. => fun _ => 26 | .kw .u .. => fun _ => 25 | .kn .v .. | .kl .v .. => fun _ => 24
    | .kw .v .. => fun _ => 23 | .kn .w .. | .kl .w .. => fun _ => 22 | .kw .w .. => fun _ => 21
    | .kn .x .. | .kl .x .. => fun _ => 20 | .kw .x .. => fun _ => 19
    | .out .. => fun _ => 1

abbrev PostL (V : Tables2) (Λ : LvSide) (dm dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) :
    MachineState → Prop :=
  (lrGoC V Λ dm dd).Outcome dd x R ra t

end ConLecheX86.F2.Prove.Walk.Lr.Was.B
