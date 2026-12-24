import ConLecheX86.F2.Prove.Walk.WnGAppBase
import ConLecheX86.F2.Prove.Walk.GoMAppLem
import ConLecheX86.F2.Prove.Walk.WnGMiss
import ConLecheX86.F2.Prove.Walk.WnGMark
import ConLecheX86.F2.Prove.Walk.ClassRoom
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.F2.Prove.Walk.SpineCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Q
open ConLecheX86.F2.Prove.Walk.Whole (OutcomeW MeetsW wpS_callW)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (BvKid Keep addr_sub room_up wpS_open2')
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

def frame1 (r0 ra bx : BitVec 64) (dd : Nat) : SepProp :=
  (r0 ↦₆₄ ra) ∗ ((r0 - 8#64) ↦₆₄ bx) ∗ memRegion (r0 - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8)

theorem fold1 {r0 a : BitVec 64} {dd : Nat} (h8 : 8 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r0 - 8#64) ↦₆₄ a) ∗ memRegion (r0 - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ⊢ memRegion (r0 - BitVec.ofNat 64 dd) dd := by
  rw [addr_sub (a := 8) h8 hd, sepConj_comm]
  have h1 := room_up (r := r0) (v := a) (j := 8) (by lia) h8 hd
  rwa [show dd - (8 - 8) = dd by lia] at h1

theorem frame1_area (r0 ra bx : BitVec 64) {dd : Nat} (h8 : 8 ≤ dd) (hd : dd < 2 ^ 64) : frame1 r0 ra bx dd ⊢ (r0 ↦₆₄ ra) ∗ memRegion (r0 - BitVec.ofNat 64 dd) dd :=
  sepConj_mono_right (fold1 h8 hd)

def In1 (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ Keep t s

def Same (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp

inductive Cut (V : Tables2)
  | entry
  | appFc (f a : Nat)
  | appFw (f a : Nat) (c : St V) (f' : Nat)
  | appAv (a : Nat) (c : St V) (f' : Nat)
  | appA (c : St V) (f' a' : Nat)
  | appT (c : St V) (f' a' : Nat)
  | out (c : St V) (r : Nat)

variable [XHost]

def cuts (V : Tables2) (dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_rev_go_q" | .appFc .. => "inst_rev_go_q__app_fc" | .appFw .. => "inst_rev_go_q__app_fw" | .appAv .. => "inst_rev_go_q__app_av" | .appA .. => "inst_rev_go_q__app_a"
    | .appT .. => "inst_rev_go_q__ntab" | .out .. => "inst_rev_go_q__out"
  pre
    | .entry => fun s => Same t s
    | .appFc f a => fun s => In1 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rdi.toBitVec.toNat = f ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ lbrCut x.st f t.regs.rbp.toBitVec.toNat = true
    | .appFw f a c f' => fun s => In1 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rax.toBitVec.toNat = f' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        Enter x f t.regs.rbp.toBitVec.toNat x.st f' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .appAv a c f' => fun s => In1 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rdi.toBitVec.toNat = a ∧
        (∃ f, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a)) ∧ BvKid c.st a t.regs.rbp.toBitVec.toNat ∧
        (∀ a' st2 r st3, Enter x a t.regs.rbp.toBitVec.toNat c.st a' st2 → st2.mkApp2 f' a' = some (r, st3) →
          Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appA c f' a' => fun s => In1 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rax.toBitVec.toNat = a' ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appT c f' a' => fun s => In1 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.r9.toBitVec = pack f' a' ∧ c.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .out c r => fun s => In1 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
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

theorem kid_call1 [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_n").toBitVec)
    (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd - 16 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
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
    (by lia) hmem hal hdf ⟨hargs, hrm⟩ ?_ ?_ ?_ hacc hstk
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

theorem swk_call1 {e : Int64} (hc : MkApp.mkAppSwkC2.Meets 0 e) {dd : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {st : Store} {img : StoreImg2} {f a d : Nat} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : MkApp.SwkRegs { st := st, img := img, f := f, a := a, d := d } s)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (_ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2),
      st.mkApp2 f a = some (s'.regs.rax.toBitVec.toNat, st') → StoreImgOK2 st' img' → Grow2 img img' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := ({ st := st, img := img, f := f, a := a, d := d } : MkApp.SwkArgs)) (D := dd - 8)
    (F := F) htgt hc (by lia) (by lia) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open2' (fun st' img' hφ => ?_)
    obtain ⟨hrun, hok', hgr⟩ := hφ
    exact hret s' st' img' hrun hok' hgr
  · intro ra a' s' hends hm'
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

theorem go_back1 {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineState} {c : St V} {bx : BitVec 64} (h8 : 8 ≤ dd) (hdd : dd < 2 ^ 64)
    (hpc : s.pc = Kraken.Labels.label! "wk_back") (h14 : s.data.regs.r14 = t.regs.r14) (h15 : s.data.regs.r15 = t.regs.r15) (hdf : s.data.df = false) (hc : StOK x t.regs.r14.toBitVec c)
    (hl : LeftAt x t c.st) (hm : s.data.dmem ⊨ frame1 t.regs.rsp.toBitVec ra.toBitVec bx dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) : Post V dm dd x R ra t s :=
  go_back hpc h14 h15 hdf hc hl (Satisfies.mono (entails_trans (sepConj_mono_left (frame1_area _ _ _ h8 hdd)) (Entails.of_eq (sepConj_assoc _ _ _))) hm)

theorem ret_end {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hdd : dd < 2 ^ 64) (h8 : 8 ≤ dd) (c : St V) {r : Nat} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax.toBitVec.toNat = r)
    (hrun : Run x t.noMem r c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8)) ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))) :
    Post V dm dd x R ra t ⟨st, ra⟩ := by
  refine go_ret (v := ra.toBitVec) hdd c hrsp hdf hsaved hkept ?_ hc ?_
  · show Run x t st.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hrun
  · exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (fold1 h8 hdd))) hm

/-- The arguments at a smaller reservation of the makers. -/
theorem args_low {V : Tables2} {m dm dd : Nat} (h : m ≤ dm) {x : GoMArgs V} {t : MachineData} (ha : (goMC V dm true dd).args x t) : (goMC V m true dd).args x t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlim, hrsp, h17⟩ := ha
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, by lia, fun h => by have := hrsp h; lia, h17⟩

theorem jmp_tailW {α β : Type} {c : Contract β} {C : Contract α} {X : β → SepProp → Int64 → MachineData → MachineState → Prop} {X' : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat}
    {e : Int64} (hc : MeetsW c X d e) {y : β} {x : α} {F R : SepProp} {ra : Int64} {t s : MachineData} (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hdf : s.df = false) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hd : d ≤ 2 ^ 64)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre y s.noMem ∗ (F ∗ R)))
    (hargs : c.args y s.noMem) (hacc : c.acc y s.noMem) (hstk : StackOK d s) (hpost : ∀ u, (c.post y s.noMem u ∗ F) ⊢ C.post x t.noMem u) (hres : ∀ u, c.res y s.noMem u → C.res x t.noMem u)
    (hends : ∀ a u, c.ends y s.noMem a u → C.ends x t.noMem a u) (hX : ∀ st, X y (F ∗ R) ra s st → X' x R ra t st) {Q : MachineState → Prop} (hQ : ∀ st, OutcomeW C X' d x R ra t st → Q st) :
    Runs e s Q :=
  Runs.mono (hc y (F ∗ R) ra s (ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf hd hm) hargs hacc hstk) fun st h =>
    hQ st (h.imp (fun h => ConLecheX86.Prove.Kept.Tail.outcome_tail h hsp hsaved hkept hpost hres hends) (hX st))

theorem jmp_same {V : Tables2} {m dm dd : Nat} {A : GoMArgs V → MachineData → Prop} {e : Int64}
    (hc : MeetsW { goMC V m true dd with args := fun x t => (goMC V m true dd).args x t ∧ A x t } (Back dd) dd e) (hA : ∀ x t s, Same t s → A x t → A x s.noMem)
    {x : GoMArgs V} {R : SepProp} {ra : Int64} {t s : MachineData} (hs : Same t s) (hargs : (goMC V m true dd).args x t.noMem) (ha : A x t) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R)) : Runs e s (Post V dm dd x R ra t) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hbp⟩ := id hs
  obtain ⟨-, -, h12, h13, h14, h15⟩ := id hsaved
  refine jmp_tailW (C := goMC V dm true dd) (X' := Back dd) hc (y := x) (x := x) (F := emp) (R := R) (ra := ra) (t := t) hsp hsaved hkept hdf (by rw [hsp]; exact hal) (Nat.le_of_lt hdd) ?_ ⟨?_, hA x t s hs ha⟩ ?_
    (by simpa only [StackOK, hsp] using hstk) (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => ?_) (fun st h => ?_) (fun _ h => h)
  · rw [emp_sepConj]
    show s.dmem ⊨ _ ∗ _ ∗ ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ WalkCellsM s.regs.r14.toBitVec x x.gen x.ws) ∗ R)
    rw [h14, h15]; exact hm
  · simpa only [goMC, MachineData.noMem, hsp, hdi, hbp, h13] using hargs
  · simpa only [goMC, MachineData.noMem, h14, h15] using hacc
  · rw [sepConj_emp]
    simp only [goMC, MachineData.noMem, hdi, hbp, h14, h15]
    exact entails_refl _
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2.trans h14, h3.trans h15, h4, ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5⟩
  · obtain ⟨h1, h2, h3, h4, c, hc', hl, hm'⟩ := h
    rw [emp_sepConj, hsp, h14, h15] at hm'
    refine ⟨h1, h2.trans h14, h3.trans h15, h4, c, h14 ▸ hc', ?_, hm'⟩
    simpa only [LeftAt, hdi, hbp] using hl

end ConLecheX86.F2.Prove.Walk.GoN.Q
