import ConLecheX86.F2.Prove.Walk.WnQBase
import ConLecheX86.F2.Prove.Walk.WnBBase
import ConLecheX86.F2.Prove.Walk.WnBMiss
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B.R
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callW)
open ConLecheX86.F2.Prove.Walk.GoM (BvKid)
open ConLecheX86.F2.Prove.Walk.GoN.Q (In1 Same frame1)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

def cuts (V : Tables2) (dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (ConLecheX86.F2.Prove.Walk.GoN.Q.Cut V) where
  lab
    | .entry => "inst_rev_go_r" | .appFc .. => "inst_rev_go_r__app_fc" | .appFw .. => "inst_rev_go_r__app_fw" | .appAv .. => "inst_rev_go_r__app_av" | .appA .. => "inst_rev_go_r__app_a"
    | .appT .. => "inst_rev_go_r__ntab" | .out .. => "inst_rev_go_r__out"
  pre
    | .entry => fun s => Same t s
    | .appFc f a => fun s => In1 t s ∧ 48 ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rdi.toBitVec.toNat = f ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ lbrCut x.st f t.regs.rbp.toBitVec.toNat = true
    | .appFw f a c f' => fun s => In1 t s ∧ 48 ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rax.toBitVec.toNat = f' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        Enter x f t.regs.rbp.toBitVec.toNat x.st f' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .appAv a c f' => fun s => In1 t s ∧ 48 ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rdi.toBitVec.toNat = a ∧
        (∃ f, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a)) ∧ BvKid c.st a t.regs.rbp.toBitVec.toNat ∧
        (∀ a' st2 r st3, Enter x a t.regs.rbp.toBitVec.toNat c.st a' st2 → st2.mkApp2 f' a' = some (r, st3) →
          Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appA c f' a' => fun s => In1 t s ∧ 48 ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rax.toBitVec.toNat = a' ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appT c f' a' => fun s => In1 t s ∧ 48 ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.r9.toBitVec = pack f' a' ∧ c.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .out c r => fun s => In1 t s ∧ 48 ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        Run x t r c.st ∧ StOK x t.regs.r14.toBitVec c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (St.init x) ∗ R))
    | .appFc .. => fun _ => SepProp.Satisfies (frame1 t.regs.rsp.toBitVec ra.toBitVec t.regs.rbx.toBitVec dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))
    | .appFw _ _ c _ | .appAv _ c _ | .appA c .. | .appT c .. | .out c _ => fun _ => SepProp.Satisfies (frame1
        t.regs.rsp.toBitVec ra.toBitVec t.regs.rbx.toBitVec dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
  meas
    | .entry => fun _ => 30 | .appFc .. => fun _ => 24 | .appFw .. => fun _ => 23 | .appAv .. => fun _ => 22 | .appA .. => fun _ => 21 | .appT .. => fun _ => 20
    | .out .. => fun _ => 1

theorem kid_call1 [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_b").toBitVec)
    (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64)
    (hcl : ClassRoom dm (dd - 16) (s.regs.rsp.toBitVec - 8).toNat c.img.us s.regs.rdi.toBitVec.toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 16)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 16)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 16) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hway : ∀ (s' : MachineState) (c' : St V), s'.pc = Kraken.Labels.label! "wk_back" → s'.data.regs.r14 = s.regs.r14 → s'.data.regs.r15 = s.regs.r15 → s'.data.df = false →
      StOK (kidArgs x c E) s.regs.r14.toBitVec c' → Left x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st c'.st →
      (s'.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗ (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)) → Ex s'.pc s'.data)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callW (x := kidArgs x c E) (D := dd - 8) (F := F) htgt (ih (dd - 16) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hcl⟩ ?_ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'
  · intro m ra st hb
    obtain ⟨h1, h2, h3, h4, c', hc', hl, hm'⟩ := hb
    refine hway st c' h1 h2 h3 h4 hc' hl ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hm'
    exact Satisfies.mono (room_back (by lia) (by lia)) hm'

end ConLecheX86.F2.Prove.Walk.GoN.B.R
