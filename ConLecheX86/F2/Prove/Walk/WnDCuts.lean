import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Walk.WnBBase
import ConLecheX86.F2.Prove.Walk.WnGLook
import ConLecheX86.F2.Prove.Walk.WkDeepCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN.D
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (BvKid In3 In5 binNode frame2 frame3 frame5 mkB)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM

open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

def cuts (V : Tables2) (dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_rev_go_d" | .bvar => "inst_rev_go_d__bvar" | .miss => "inst_rev_go_d__visit"
    | .appFc .. => "inst_rev_go_d__app_fc"
    | .appFw .. => "inst_rev_go_d__app_fw" | .appAv .. => "inst_rev_go_d__app_av" | .appA .. => "inst_rev_go_d__app_a"
    | .appT .. => "inst_rev_go_d__ntab"
    | .binTv .. => "inst_rev_go_d__bin_tv" | .binBv .. => "inst_rev_go_d__bin_bv" | .out3 .. => "inst_rev_go_d__out3"
    | .bin .. => "inst_rev_go_d__bin" | .binT .. => "inst_rev_go_d__bin_t" | .binB .. => "inst_rev_go_d__bin_b"
    | .letE .. => "inst_rev_go_d__let" | .letT .. => "inst_rev_go_d__let_t" | .letV .. => "inst_rev_go_d__let_v"
    | .letB .. => "inst_rev_go_d__let_b" | .proj .. => "inst_rev_go_d__proj" | .out .. => "inst_rev_go_d__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ x.pl = .own (slotN (keyOf x t))
    | .bvar => fun s => Head x t s ∧
        (BitVec.setWidth 64 (x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 1#8
    | .miss => fun s => Head x t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
    | .appFc f a => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rdi.toBitVec.toNat = f ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ lbrCut x.st f t.regs.rbp.toBitVec.toNat = true
    | .appFw f a c f' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rax.toBitVec.toNat = f' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        Enter x f t.regs.rbp.toBitVec.toNat x.st f' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .appAv a c f' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rdi.toBitVec.toNat = a ∧
        (∃ f, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a)) ∧ BvKid c.st a t.regs.rbp.toBitVec.toNat ∧
        (∀ a' st2 r st3, Enter x a t.regs.rbp.toBitVec.toNat c.st a' st2 → st2.mkApp2 f' a' = some (r, st3) →
          Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appA c f' a' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rax.toBitVec.toNat = a' ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appT c f' a' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.r9.toBitVec = pack f' a' ∧ c.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .bin lam ty b => fun s => Head x t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
    | .binT lam ty b c ty' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.rdi.toBitVec.toNat = ty' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧
        Enter x ty t.regs.rbp.toBitVec.toNat x.st ty' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .binB lam c ty' b' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.r12.toBitVec.toNat = ty' ∧ s.regs.rdi.toBitVec.toNat = b' ∧
        (∃ ty b, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b)) ∧
        (∀ r st3, mkB lam c.st ty' b' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE b').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .binTv lam ty b => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.rdi.toBitVec.toNat = ty ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧ BvKid x.st ty t.regs.rbp.toBitVec.toNat
    | .binBv lam b c ty' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat + 1 ∧
        t.regs.rbp.toBitVec.toNat + 1 < satLbr ∧
        s.regs.r12.toBitVec.toNat = ty' ∧ s.regs.rdi.toBitVec.toNat = b ∧
        (∃ ty, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b)) ∧
        BvKid c.st b (t.regs.rbp.toBitVec.toNat + 1) ∧
        (∀ b' st2 r st3, Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b' st2 → mkB lam st2 ty' b' = some (r, st3) →
          Run x t r st3) ∧
        (c.st.decodeE ty').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .letE ty v b => fun s => Head x t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
    | .letT ty v b c ty' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.rdi.toBitVec.toNat = ty' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧
        Enter x ty t.regs.rbp.toBitVec.toNat x.st ty' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .letV b c ty' v' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        s.regs.rdi.toBitVec.toNat = v' ∧
        (∃ ty v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b)) ∧
        (∀ b' st3 r st4, Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b' st3 →
          st3.mkLetE2 ty' v' b' = some (r, st4) → Run x t r st4) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE v').isSome ∧
        (∀ stp, lbrCut c.st b (t.regs.rbp.toBitVec.toNat + 1) = false → Left x.args x.vs.length x.k b (t.regs.rbp.toBitVec.toNat + 1) c.st stp → LeftAt x t stp) ∧ StOK x t.regs.r14.toBitVec c
    | .letB c ty' v' b' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.r12.toBitVec = pack ty' v' ∧ s.regs.rdi.toBitVec.toNat = b' ∧
        (∀ r st4, c.st.mkLetE2 ty' v' b' = some (r, st4) → Run x t r st4) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE v').isSome ∧ (c.st.decodeE b').isSome ∧
        StOK x t.regs.r14.toBitVec c
    | .proj sn i e => fun s => Head x t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e) ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
    | .out c r => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        Run x t r c.st ∧ StOK x t.regs.r14.toBitVec c
    | .out3 c r => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        Run x t r c.st ∧ StOK x t.regs.r14.toBitVec c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (St.init x) ∗ R))
    | .miss | .bvar | .bin .. | .letE .. | .proj .. => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (St.init x) ∗ R))
    | .appFc .. => fun _ => SepProp.Satisfies (frame3 t.regs.rsp.toBitVec ra.toBitVec (keyOf x t)
        (slotAddr x t) t.regs.rbx.toBitVec dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))
    | .appFw _ _ c _ | .appAv _ c _ | .appA c .. | .appT c .. | .out c _ => fun _ => SepProp.Satisfies (frame3
        t.regs.rsp.toBitVec ra.toBitVec (keyOf x t) (slotAddr x t) t.regs.rbx.toBitVec dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
    | .binTv .. => fun _ => SepProp.Satisfies (frame5 t.regs.rsp.toBitVec ra.toBitVec (keyOf x t) (slotAddr x t)
        t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))
    | .binT _ _ _ c _ | .binB _ c .. | .binBv _ _ c _ | .letT _ _ _ c _ | .letV _ c .. | .letB c ..
      | .out3 c _ => fun _ => SepProp.Satisfies (frame5 t.regs.rsp.toBitVec ra.toBitVec (keyOf x t) (slotAddr x t)
        t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
  meas
    | .entry => fun _ => 30 | .miss => fun _ => 29 | .bvar => fun _ => 28
    | .bin .. => fun _ => 27 | .letE .. => fun _ => 26 | .proj .. => fun _ => 25
    | .appFc .. => fun _ => 24 | .appFw .. => fun _ => 23 | .appAv .. => fun _ => 22
    | .appA .. => fun _ => 21 | .appT .. => fun _ => 20
    | .binTv .. => fun _ => 20 | .binT .. => fun _ => 19 | .binBv .. => fun _ => 18 | .binB .. => fun _ => 17
    | .letT .. => fun _ => 16 | .letV .. => fun _ => 15 | .letB .. => fun _ => 14
    | .out3 .. => fun _ => 2 | .out .. => fun _ => 1

theorem wpS_two {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp}
    {ra : BitVec 64} {t s : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hh : Head x t s) (hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (h : ∀ s' : MachineData, Saved2 x t s' → wpS rest Q E s' (Satisfies (GoM.frame2 t.regs.rsp.toBitVec ra (keyOf x t) (slotAddr x t) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R)))) :
    wpS (⸨prog|
      pushq %rdx
      pushq %rcx⸩ ++ rest) Q E s (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlim, hrsp, -⟩ := id hargs
  simp only [MachineData.noMem] at hrsp
  exact B.wpS_two hargs hacc hstk hdd ⟨by have := hrsp hg; lia, by lia⟩ hh fun s' ⟨h1, h2, h3, h4, h5, h6, _⟩ => h s' ⟨h1, h2, h3, h4, h5, h6, hg⟩

end ConLecheX86.F2.Prove.Walk.GoN.D
