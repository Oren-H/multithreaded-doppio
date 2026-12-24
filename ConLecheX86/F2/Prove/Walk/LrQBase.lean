import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.GoMOut
import ConLecheX86.F2.Prove.Walk.JmpTail

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (addr_sub)

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

inductive Arm | f | a

abbrev Arm.site : Arm → Site
  | .f => .f
  | .a => .a

inductive QCut (V : Tables2) (Λ : LvSide)
  | entry
  | kn (σ : Arm) (κ : Kd) (c : LSt V Λ)
  | kl (σ : Arm) (κ : Kd) (c : LSt V Λ)
  | kw (σ : Arm) (κ : Kd) (st : Store) (c : LSt V Λ) (r : Handle)
  | ntab (c : LSt V Λ) (f' a' : Nat)
  | out (c : LSt V Λ) (r : Nat)

def frameQ (t : MachineData) (ra : Int64) (dd : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8)

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem frameQ_room (t : MachineData) (ra : Int64) {dd : Nat} (_ : dd < 2 ^ 64) (_ : 8 ≤ dd) : ∃ W : SepProp, frameQ t ra dd =
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 8 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗ W :=
  ⟨(t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec), by unfold frameQ; ac_rfl⟩

theorem frameQ_fold {r0 c : BitVec 64} {dd : Nat} (h8 : 8 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r0 - 8#64) ↦₆₄ c) ∗ memRegion (r0 - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ⊢ memRegion (r0 - BitVec.ofNat 64 dd) dd := by
  rw [addr_sub (a := 8) h8 hd]
  have h1 := ConLecheX86.F2.Prove.Walk.GoM.room_up (r := r0) (v := c) (j := 8) (by lia) h8 hd
  simp only [show (8 : Nat) - 8 = 0 from rfl, Nat.sub_zero] at h1
  rw [sepConj_comm]
  exact h1

theorem frameQ_bytes (t : MachineData) (ra : Int64) {dd : Nat} (h8 : 8 ≤ dd) (hdd : dd < 2 ^ 64) :
    frameQ t ra dd ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd := by
  unfold frameQ; exact sepConj_mono_right (frameQ_fold h8 hdd)

theorem back_kidQ {dd : Nat} {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t : MachineData} {σ : Site} {κ : Kd} {c c' : LSt V Λ} {st : MachineState}
    (hdd : dd < 2 ^ 64) (h8 : 8 ≤ dd) (hE : (x.st.decodeE (hOf t)).isSome) (hD : Done x t c.st κ σ) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c)
    (hpc : st.pc = Kraken.Labels.label! "wk_back") (h14 : st.data.regs.r14 = t.regs.r14) (h15 : st.data.regs.r15 = t.regs.r15) (hdf : st.data.df = false)
    (hc' : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c') (hx : Ext c.st c'.st) (hk : kidF x κ.c κ.d c'.st = kidF x κ.c κ.d c.st)
    (hm : st.data.dmem ⊨ frameQ t ra dd ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c' ∗ R)) : LrBackX x dd R ra t st := by
  refine ⟨hpc, h14, h15, hdf, c', hc', left_site hE hD hc.ext ⟨hc.ok.wf2, hc'.ok.wf2, hx⟩ hk, ?_⟩
  have h := Satisfies.mono (sepConj_mono_left (frameQ_bytes t ra h8 hdd)) hm
  rwa [sepConj_assoc] at h

open ConLecheX86.F2.Prove.Walk.GoM (wpS_open2') in
theorem swk_callD {e : Int64} (hc : MkApp.mkAppSwkC2.Meets 0 e) {D : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {st : Store} {img : StoreImg2} {f a d : Nat} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (h8 : 8 ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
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
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := ({ st := st, img := img, f := f, a := a, d := d } : MkApp.SwkArgs)) (D := D)
    (F := F) htgt hc (by lia) (by lia) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open2' (fun st' img' hφ => ?_)
    obtain ⟨hrun, hok', hgr⟩ := hφ
    exact hret s' st' img' hrun hok' hgr
  · intro ra a' s' hends hm'
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

omit [XHost] in
theorem LPre.of_regs {x : LrArgs V Λ} {t s : MachineData} (h : LPre x t) (e : s.regs = t.regs) : LPre x s :=
  ⟨h.ok, h.vok, h.args, h.closed, h.kn, h.kok, h.top, h.wlen, h.wbase, h.memo, h.stamps, h.lok, by rw [e]; exact h.r12, h.q, by rw [e]; exact h.fits⟩

theorem jmp_left {α β : Type} {c : Contract β} {X : β → SepProp → Int64 → MachineData → MachineState → Prop} {C : Contract α} {d : Nat} {e : Int64} (hc : MeetsW c X d e)
    {y : β} {x : α} {F R : SepProp} {ra : Int64} {t s : MachineData} (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s) (hdf : s.df = false)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hd : d ≤ 2 ^ 64)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre y s.noMem ∗ (F ∗ R)))
    (hargs : c.args y s.noMem) (hacc : c.acc y s.noMem) (hstk : StackOK d s) (hpost : ∀ u, (c.post y s.noMem u ∗ F) ⊢ C.post x t.noMem u)
    (hres : ∀ u, c.res y s.noMem u → C.res x t.noMem u) (hends : ∀ a u, c.ends y s.noMem a u → C.ends x t.noMem a u)
    {Q : MachineState → Prop} (hQ : ∀ st, C.Outcome d x R ra t st → Q st) (hX : ∀ st, X y (F ∗ R) ra s st → Q st) : Runs e s Q :=
  Runs.mono (hc y (F ∗ R) ra s (ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf hd hm) hargs hacc hstk) fun _ ho =>
    ho.elim (fun h => hQ _ (ConLecheX86.Prove.Kept.Tail.outcome_tail h hsp hsaved hkept hpost hres hends)) (hX _)

theorem tail_jump {dm dd : Nat} {C : Contract (LrArgs V Λ)} {e : Int64} (hC : MeetsW C (lrX dd) dd e) {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData}
    (hregs : s.regs = t.regs) (hdf : s.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (hstk : StackOK dd t)
    (hargs : C.args x s.noMem) (hacc : C.acc x s.noMem)
    (hpre : ∀ u, C.pre x u = lrCells x u.regs.r15.toBitVec u.regs.r14.toBitVec (LSt.init x))
    (hpost : ∀ u, C.post x s.noMem u = (lrGoC V Λ dm dd).post x t.noMem u)
    (hends : ∀ a u, C.ends x s.noMem a u → (lrGoC V Λ dm dd).ends x t.noMem a u)
    (hm : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) ∗ R)) :
    Runs e s (PostL V Λ dm dd x R ra t) := by
  refine jmp_left hC (C := lrGoC V Λ dm dd) (y := x) (x := x) (F := SepProp.emp) (R := R) (ra := ra) (t := t) (by rw [hregs]) ⟨by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs]⟩
    Kept.intro hdf (by rw [hregs]; exact hal) (Nat.le_of_lt hdd) ?_ hargs hacc (by show StackAt dd s.regs.rsp.toBitVec; rw [hregs]; exact hstk) (fun u => ?_) (fun _ _ => trivial) hends
    (fun _ h => Or.inl h) (fun st h => Or.inr ?_)
  · rw [hpre, emp_sepConj]
    show s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ _) ∗ memRegion (s.regs.rsp.toBitVec - _) dd ∗ (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec _ ∗ R)
    rw [hregs]; exact hm
  · rw [sepConj_emp, hpost]; exact entails_refl _
  · obtain ⟨h1, h2, h3, h4, c, hc, hrun, hmm⟩ := h
    rw [emp_sepConj, hregs] at hmm
    rw [hregs] at h2 h3 hc hrun
    exact ⟨h1, h2, h3, h4, c, hc, hrun, hmm⟩

end ConLecheX86.F2.Prove.Walk.Lr
