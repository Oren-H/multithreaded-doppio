import ConLecheX86.F2.Prove.F1.Gap.Buf
import ConLecheX86.F2.Prove.F1.PaConst
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F1.Gap.LevelMask

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc any_absorb any_frame drop3 Kept.trans')
open ConLecheX86.Prove.F1.ListBuf
open ConLecheX86.Prove.F1.PaConst (regs ids64 hsOf hsOf_succ buf bufOut bufAcc grant_call regs_const wpS_rd wpS_wr rd32_at toNat_sw32 toNat_sw32')
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Gap
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf lmask beyond covers_snoc)

namespace ConLecheX86.F2.Prove.F1.Gap.PaConst

/-- `pa_const:` (20 instructions). -/
def b0 : Program := ⸨prog|
pa_const:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %rdi
  subq $8, %rsp
  movq 1024(%r14), %r10
  cmpq %rax, %rsi
  jae cl_reject
  movl (%r10,%rsi,4), %ebx
  testl %ebx, %ebx
  je cl_reject
  movq %rdx, %rbp
  movq %rcx, %r12
  movq %rax, %r8
  movq 1032(%r14), %r9
  xorl %ecx, %ecx
  movl %ecx, 4032(%r14)⸩

/-- `pa_const__loop:` one more level id, up to its mask (9 instructions). -/
def b1 : Program := ⸨prog|
pa_const__loop:
  cmpq %r12, %rcx
  jae pa_const__done
  movq (%rbp,%rcx,8), %rax
  cmpq %r8, %rax
  jae cl_reject
  movl $-2147483648, %r11d
  cmpq $131072, %rax
  jae pa_const__lmask1
  movl 57741376(%r14,%rax,4), %r11d⸩

/-- `pa_const__lmask1:` its mask and its handle (7 instructions). -/
def b2 : Program := ⸨prog|
pa_const__lmask1:
  orl %r11d, 4032(%r14)
  movl (%r9,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movl %eax, (%rbp,%rcx,4)
  addq $1, %rcx
  jmp pa_const__loop⸩

/-- `pa_const__done:` the line's id, the two makers, the end up to the mask. -/
def b3 : Program := ⸨prog|
pa_const__done:
  movq 1040(%r14), %r10
  movq 8(%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  movq %rbp, %rdi
  movq %r12, %rsi
  callq st_mk_llist
  movl %ebx, %edi
  movl %eax, %esi
  callq st_mk_const
  addq $8, %rsp
  popq %rcx
  popq %r12
  popq %rbp
  popq %rbx
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae pa_const__xmask2
  movl 4032(%r14), %r8d
  movl %r8d, -536868800(%rdx,%rcx,4)⸩

/-- `pa_const__xmask2:` the handle, the counter. -/
abbrev b4 : Program := ConLecheX86.F2.Prove.F1.IdTail.halfExpr "pa_const__xmask2"

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## The level ids -/

/-- The levels of the ids, each bound: what the model looks up. -/
theorem mapM_look {a : Array Handle} {r : IdRen} {cells : List (BitVec 32)} {n cap : Nat} {g : Bool} (h : KindOK a r cells n cap g) :
    ∀ {us : List Nat}, (∀ u ∈ us, cells.getD u 0#32 ≠ 0#32) → (us.map r.word).mapM (lk a) = .ok (us.map fun u => (cells.getD u 0#32).toNat)
  | [], _ => rfl
  | u :: us, hu => by
    have ih := mapM_look h (us := us) fun v hv => hu v (List.mem_cons_of_mem _ hv)
    rw [List.map_cons, List.mapM_cons, ih, h.look (hu u (List.mem_cons_self ..))]
    simp only [bind, Except.bind, List.map_cons]
    rfl

theorem hsOf_nat (m : MapImg) (us : List Nat) : (hsOf m us us.length).map (·.toNat) = us.map fun u => (m.cells.getD u 0#32).toNat := by
  simp only [hsOf, List.take_length, List.map_map]
  rfl

/-- The step of a constant's record from its two makers. -/
theorem const_node {p : PState} {m : RenMap} {img : StoreImg2} {ids : IdImg} {g : Bool} (hok : GapOK p m img ids g) {n : Nat} {us : List Nat} (hn : ids.nm.cells.getD n 0#32 ≠ 0#32)
    (hus : ∀ u ∈ us, ids.lv.cells.getD u 0#32 ≠ 0#32) {hl h : Handle} {st1 st2 : Store} (h1 : p.st.internLsC2 (us.map fun u => (ids.lv.cells.getD u 0#32).toNat) = some (hl, st1))
    (h2 : st1.mkConst2 (ids.nm.cells.getD n 0#32).toNat hl = some (h, st2)) :
    exprNodeMkF2 p (exprIds m.names.word m.levels.word m.exprs.word (.const n us)) = .ok (h, st2) := by
  simp only [exprIds, exprNodeMkF2]
  rw [mapM_look hok.lv hus, hok.nm.look hn]
  simp only [bind, Except.bind, liftO, h1, h2]

theorem take_succ_ne {us : List Nat} {i : Nat} {P : Nat → Prop} (hi : i < us.length) (h : ∀ u ∈ us.take i, P u) (hu : P us[i]) : ∀ u ∈ us.take (i + 1), P u := by
  intro u hu'
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append, List.mem_singleton] at hu'
  rcases hu' with h1 | h1
  · exact h u h1
  · rw [h1]; exact hu

/-- **A level list made by `st_mk_llist`**: one mask that covers every level of it. -/
theorem covers_llistC {T : ConLecheX86.F2.Prove.F1.Masks.NTab} {st st' : Store} {us : List Handle} {h : Handle} {m : BitVec 32} (hwf : st.WF) (hu : ∀ u ∈ us, (st.decodeL u).isSome)
    (hi : st.internLsC2 us = some (h, st')) (hc : ∀ u ∈ us, Covers T m (NamesOf st u)) : Covers T m (NamesOf st' h) := by
  have hk : st.KidsOK (.ls us) := hu
  obtain ⟨-, hX, hN, -⟩ := ConLecheX86.Link.internC2_spec (v := .ls us) hwf hk hi
  by_cases hb : m.getLsbD 31 = true
  · exact .inl hb
  refine .inr fun n hn => ?_
  rcases (ConLecheX86.F2.Prove.F1.Masks.nameIn_node hN).mp hn with e | ⟨c, hcv, hnc⟩
  · cases e
  · have hpres := ConLecheX86.Link.kidsOK_present hk c (ConLecheX86.F2.Prove.F1.Masks.kidsU_kids hcv)
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hpres
    have hnode : st.node? c = some ent.node := by unfold Store.node?; rw [he]; rfl
    exact ((hc c hcv).resolve_left hb) n (hnc.back hwf hX hnode)

/-- An id from `2 ^ 17` on has no mask, for the id as the loop has it. -/
theorem lmask_ge {l : List (BitVec 32)} {u : Nat} (hu : u < 2 ^ 32) (hl : l.length = 2 ^ 17) (h : (BitVec.ofNat 64 u).ult 131072#64 = false) : beyond = lmask l u := by
  have := lmask_of_ge hl h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this

/-! ## The stack: five slots -/

/-- The grant of `dg + 48` bytes below the return cell: the five slots, the makers' part. -/
theorem grant5 (r : BitVec 64) (dg : Nat) (hd : dg + 48 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 48)) (dg + 48) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ memRegion (r - 40#64 - BitVec.ofNat 64 (dg + 8)) (dg + 8))))) := by
  have e : ∀ (a b : BitVec 64), r - a - b = r - (a + b) := fun a b => by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [show dg + 48 = dg + 40 + 8 by lia, grant_call r (dg + 40) (by lia), show dg + 40 = dg + 32 + 8 by lia, grant_call _ (dg + 32) (by lia),
    show dg + 32 = dg + 24 + 8 by lia, grant_call _ (dg + 24) (by lia), show dg + 24 = dg + 16 + 8 by lia, grant_call _ (dg + 16) (by lia),
    show dg + 16 = dg + 8 + 8 by lia, grant_call _ (dg + 8) (by lia)]
  simp only [e]
  rfl

/-- The rewritten buffer as its bytes. -/
theorem buf_back {A : BitVec 64} {hs : List (BitVec 32)} {c : Nat} (hl : hs.length = c) (hb : 8 * c < 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 A hs ∗ memRegion (A + BitVec.ofNat 64 (4 * c)) (4 * c) ⊢ memRegion A (8 * c) := by
  have h := LB_region (A := A) (ws := List.replicate c 0#64) (hs := hs) (by simp [hl]) (by simp; lia)
  rw [LB_full (by simp [hl])] at h
  simp only [List.length_replicate] at h
  exact h

/-- The memory before the common end: the slots as the grant, the rewritten buffer as its bytes. -/
theorem fin5 {r A : BitVec 64} {dg c : Nat} {hs : List (BitVec 32)} {w a b d e : BitVec 64} {S F : SepProp} (hl : hs.length = c) (hb : 8 * c < 2 ^ 64) (hd : dg + 48 < 2 ^ 64) :
    (r ↦₆₄ w) ∗ (((r - 8#64) ↦₆₄ a) ∗ (((r - 16#64) ↦₆₄ b) ∗ (((r - 24#64) ↦₆₄ d) ∗ (((r - 32#64) ↦₆₄ e) ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 40#64 - 8#64) 8 ∗
      (memRegion (r - 40#64 - 8#64 - BitVec.ofNat 64 dg) dg ∗ (S ∗ ((ConLecheX86.Prove.Store.pointsToWords32 A hs ∗ memRegion (A + BitVec.ofNat 64 (4 * c)) (4 * c)) ∗ F))))))))) ⊢
    (r ↦₆₄ w) ∗ (memRegion (r - BitVec.ofNat 64 (dg + 48)) (dg + 48) ∗ (S ∗ (memRegion A (8 * c) ∗ F))) := by
  rw [grant5 r dg hd, grant_call (r - 40#64) dg (by lia)]
  simp only [sepConj_assoc]
  refine sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))))))))
  rw [← sepConj_assoc]
  exact sepConj_mono_left (buf_back hl hb)

variable [XHost]

abbrev paConstG (V : Tables2) : Contract (GArgs V ExprRec) := applyBG V LineRec.expr exprEntryF2 regs buf bufOut bufAcc

/-- The callee's stack at a call made with the five slots taken. -/
theorem stack48 {d : Nat} {r : BitVec 64} (h : StackAt (d + 48) r) : StackAt d (r - 48#64) := by
  have e : r - 48#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 48) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

inductive Cut | entry | loop (i : Nat) (k : BitVec 32) | mask (i : Nat) (k : BitVec 32) | done (k : BitVec 32)

/-- What the entry checked and the call's facts, kept through the loop. -/
def Fix (V : Tables2) (dg : Nat) (x : GArgs V ExprRec) (n : Nat) (us : List Nat) (t : MachineData) : Prop :=
  GapOK x.p x.m x.img x.ids x.g ∧ V.ok x.p.st x.img x.vi ∧ StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧ ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec ∧
  WrOK t.regs.rdx.toBitVec (8 * us.length) ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ x.i < x.ids.cap ∧ x.ids.nm.cells.getD n 0#32 ≠ 0#32 ∧
  8 * us.length < 2 ^ 64 ∧ (∀ u ∈ us, u < 2 ^ 64) ∧ StackAt (dg + 48) t.regs.rsp.toBitVec ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dg + 48 < 2 ^ 64

/-- At the loop's head after `i` level ids. -/
def LoopRegs (V : Tables2) (x : GArgs V ExprRec) (n : Nat) (us : List Nat) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = BitVec.setWidth 64 (x.ids.nm.cells.getD n 0#32) ∧ s.regs.rbp.toBitVec = t.regs.rdx.toBitVec ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 us.length ∧
  s.regs.r8.toBitVec = BitVec.ofNat 64 x.ids.cap ∧ s.regs.r9.toBitVec = x.ids.lv.base ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 i ∧ i ≤ us.length ∧
  ∀ u ∈ us.take i, x.ids.lv.cells.getD u 0#32 ≠ 0#32

/-- The word `k` covers the level names of the first `i` levels. -/
def Mac {V : Tables2} (x : GArgs V ExprRec) (us : List Nat) (i : Nat) (k : BitVec 32) : Prop :=
  ∀ h ∈ (us.take i).map fun u => (x.ids.lv.cells.getD u 0#32).toNat, Covers x.ids.tab k (NamesOf x.p.st h)

def LoopMem (V : Tables2) (dg : Nat) (x : GArgs V ExprRec) (us : List Nat) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (k : BitVec 32) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (dg + 8)) (dg + 8) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ (GCellsK t.regs.r14.toBitVec x.ids x.g k ∗
      LB t.regs.rdx.toBitVec (ids64 us) (hsOf x.ids.lv us i)))) ∗ R)

def cuts (V : Tables2) (dg : Nat) (x : GArgs V ExprRec) (n : Nat) (us : List Nat) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_const" | .loop .. => "pa_const__loop" | .mask .. => "pa_const__lmask1" | .done _ => "pa_const__done"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ (paConstG V).args x t ∧ (paConstG V).acc x t ∧ StackAt (dg + 48) t.regs.rsp.toBitVec ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8
    | .loop i k => fun s => LoopRegs V x n us t i s ∧ Fix V dg x n us t ∧ Mac x us i k
    | .mask i k => fun s => LoopRegs V x n us t i s ∧ Fix V dg x n us t ∧ Mac x us i k ∧ ∃ h : i < us.length, us[i] < x.ids.cap ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 us[i] ∧
        BitVec.setWidth 32 s.regs.r11.toBitVec = lmask x.ids.lvm us[i]
    | .done k => fun s => LoopRegs V x n us t us.length s ∧ Fix V dg x n us t ∧ Mac x us us.length k
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 48)) (dg + 48) ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ (GCells t.regs.r14.toBitVec x.ids x.g ∗
          (t.regs.rdx.toBitVec ↦₆₄* ids64 us)))) ∗ R))
    | .loop i k => fun _ => Satisfies (LoopMem V dg x us R ra t i k)
    | .mask i k => fun _ => Satisfies (LoopMem V dg x us R ra t i k)
    | .done k => fun _ => Satisfies (LoopMem V dg x us R ra t us.length k)
  meas
    | .entry => fun _ => 2 ^ 65 + 2
    | .loop i _ => fun _ => 2 * (us.length - i) + 1
    | .mask i _ => fun _ => 2 * (us.length - i)
    | .done _ => fun _ => 0

/-- The entry: the line's id, the name, the five slots. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 48 < 2 ^ 64) (x : GArgs V ExprRec) {n : Nat} {us : List Nat} (hx : x.r = .const n us) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts V dg x n us R ra t).Region ((paConstG V).Outcome (dg + 48) x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam, hba⟩, hstk, hal⟩ := hpre
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hregs]; exact StackOK.wr (t := t) hstk (by lia) (j := 8) (n := 8) (by lia) (by lia)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by rw [hregs]; exact StackOK.wr (t := t) hstk (by lia) (j := 16) (n := 8) (by lia) (by lia)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := by rw [hregs]; exact StackOK.wr (t := t) hstk (by lia) (j := 24) (n := 8) (by lia) (by lia)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := by rw [hregs]; exact StackOK.wr (t := t) hstk (by lia) (j := 32) (n := 8) (by lia) (by lia)
  rw [hx] at hrg hba
  obtain ⟨hsi, hcx, hb8, hu64⟩ := hrg
  replace hsi : s.regs.rsi.toBitVec.toNat = n := by rw [hregs]; exact hsi
  replace hdi' : s.regs.rdi.toBitVec.toNat = x.i := by rw [hregs]; exact hdi
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hregs]; exact hsa.state
  obtain ⟨hNm, hLv, hEx, -⟩ := id hia
  have hlen := hok.nm.len
  have hcap := hok.cap
  rw [grant5 _ _ hdg, ← hregs]
  simp only [GCells, IdCells, ConLecheX86.Prove.F1.Apply.MaskScr]
  xrun hk
  rotate_left 2
  have i0 := idx_lt hcap (Nat.le_refl _) (by assumption : s.regs.rdi.toBitVec.ult _ = true)
  have i1 := idx_lt hcap hlen (by assumption : s.regs.rsi.toBitVec.ult _ = true)
  have j1 := idx_lt hcap (Nat.le_refl _) (by assumption : s.regs.rsi.toBitVec.ult _ = true)
  xrun hk
  rotate_left 1
  have w1 := word_ne (by assumption : (x.ids.nm.cells.getD ((s.regs.rsi.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false)
  rw [idx_word (by lia), hsi] at w1
  · xcut (.loop 0 0#32)
    · refine ⟨⟨?_, hdf, hkept, by show s.regs.r13 = _; rw [hregs], by show s.regs.r14 = _; rw [hregs], by show s.regs.r15 = _; rw [hregs], ?_, by show s.regs.rdx.toBitVec = _; rw [hregs], ?_, rfl, rfl, rfl,
        Nat.zero_le _, by simp⟩, ⟨hok, hvok, hsa, hva, hia, hnam, hba, hdi, by lia, w1, hb8, hu64, hstk, hal, hdg⟩, fun h hh => by cases hh⟩
      · show s.regs.rsp.toBitVec - 40#64 = _; rw [hregs]
      · show BitVec.setWidth 64 (x.ids.nm.cells.getD ((s.regs.rsi.toBitVec * 4#64).toNat / 4) 0#32) = _
        rw [idx_word (by lia), hsi]
      · show s.regs.rcx.toBitVec = _
        apply BitVec.eq_of_toNat_eq
        rw [hregs, hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    · show m ⊨ LoopMem V dg x us R ra t 0 0#32
      unfold LoopMem
      simp only [GCellsK, IdCells]
      rw [show hsOf x.ids.lv us 0 = [] from rfl, LB_nil, ← hregs]
      xsep hm
    · show 2 * (us.length - 0) + 1 < 2 ^ 65 + 2
      lia
  all_goals
    xend
    exact bufG_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) (by show s.regs.r14 = _; rw [hregs]) (by show s.regs.r15 = _; rw [hregs]) hdf hkept
      (Satisfies.mono (by repeat (first | exact any_end | refine any_more ?_)) hm)

set_option maxHeartbeats 800000 in
/-- One level id more, or behind the loop. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (x : GArgs V ExprRec) {n : Nat} {us : List Nat} (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat)
    (k0 : BitVec 32) : (cuts V dg x n us R ra t).Region ((paConstG V).Outcome (dg + 48) x R ra t) (.loop i k0) := by
  xenter hk
  obtain ⟨hR, hfix, hmac⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, hcx, hi, hlt⟩ := id hR
  obtain ⟨hok, hvok, hsa, hva, hia, hnam, hba, hdi, hicap, hn, hb8, hu64, hstk, hal, hdg⟩ := id hfix
  have hS : WrOK t.regs.r14.toBitVec 4096 := hsa.state
  have hLM := hnam.2
  have hllm := hok.masks.llen
  simp only [LoopMem, GCellsK, IdCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
  rw [← h14] at hS hLM ⊢
  have hcap := hok.cap
  have hlen : (hsOf x.ids.lv us i).length = i := by simp [hsOf, hi]
  have hwl : (ids64 us).length = us.length := by simp [ids64]
  xstep 3
  rotate_left 1
  ·
    rename_i hult
    have hlt' : i < us.length := by
      rw [hcx, h12] at hult
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hult
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at hult
      exact hult
    have haddr : s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 8#64 = t.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * (hsOf x.ids.lv us i).length) := by
      rw [hbp, hcx, hlen]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia
    have hacc0 : RdOK (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by
      rw [haddr]
      exact (RdOK.of_wr hba).within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hlen]; lia)
    refine wpS_rd (LB_rd (ws := ids64 us) (by xent) (by rw [hlen, hwl]; exact hlt') haddr) (fun r0 => ?_)
    have hwi : (ids64 us).getD (hsOf x.ids.lv us i).length 0#64 = BitVec.ofNat 64 us[i] := by
      rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hwl]; exact hlt'), Option.getD_some]
      simp [ids64]
    have hui : us[i] < 2 ^ 64 := hu64 _ (List.getElem_mem hlt')
    xstep 3
    rotate_left 1
    ·
      rename_i hul
      rw [hwi, hr8] at hul
      have hul' : us[i] < x.ids.cap := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hul
        rw [Nat.mod_eq_of_lt hui, Nat.mod_eq_of_lt (by lia)] at hul
        exact hul
      have h32 : us[i] < 2 ^ 32 := by lia
      clear r0
      rw [hwi]
      obtain ⟨U, hU, hUt⟩ : ∃ U : BitVec 64, BitVec.ofNat 64 us[i] = U ∧ U.toNat = us[i] := ⟨_, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hui]⟩
      rw [hU]
      xstep 3
      ·
        rename_i hge
        xcut (.mask i k0)
        · exact ⟨hR, hfix, hmac, hlt', hul', hU.symm, lmask_ge h32 hllm (hU ▸ hge)⟩
        · show m ⊨ LoopMem V dg x us R ra t i k0
          unfold LoopMem
          simp only [GCellsK, IdCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
          rw [← h14]
          xsep hm
        · show 2 * (us.length - i) < 2 * (us.length - i) + 1
          lia
      · rename_i hlm
        obtain ⟨hltl, hlmask⟩ := lmask_of_lt hllm hlm
        have hltw : U.toNat < 131072 := by rw [hllm] at hltl; exact hltl
        refine ConLecheX86.F2.Prove.F1.Masks.mask_look 57741376 (S := s.regs.r14.toBitVec) (idx := U) (vs := x.ids.lvm) (n := 2 ^ 17) (by xent) hltl hLM (by decide) (by lia) (fun hm1 ha1 => ?_)
        rw [hUt] at hlmask
        xrunH hk
        xcut (.mask i k0)
        · exact ⟨hR, hfix, hmac, hlt', hul', hU.symm, by rw [← hlmask, ← hUt]⟩
        · show m ⊨ LoopMem V dg x us R ra t i k0
          unfold LoopMem
          simp only [GCellsK, IdCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
          rw [← h14]
          xsep hm
        · show 2 * (us.length - i) < 2 * (us.length - i) + 1
          lia
    all_goals
      xend
      exact bufG_end (Or.inr (Or.inl rfl)) h14 h15 hdf hkept (Satisfies.mono (by repeat (first | exact any_end | refine any_more ?_)) hm)
  ·
    rename_i hge
    have hic : i = us.length := by
      rw [hcx, h12] at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at hge
      lia
    subst hic
    xcut (.done k0)
    · exact ⟨hR, hfix, hmac⟩
    · show m ⊨ LoopMem V dg x us R ra t us.length k0
      unfold LoopMem
      simp only [GCellsK, IdCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
      rw [← h14]
      exact hm
    · show 0 < 2 * (us.length - us.length) + 1
      lia

set_option maxHeartbeats 800000 in
/-- The next id's mask joins the others', its handle takes the id's place. -/
theorem r_mask {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (x : GArgs V ExprRec) {n : Nat} {us : List Nat} (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat)
    (k0 : BitVec 32) : (cuts V dg x n us R ra t).Region ((paConstG V).Outcome (dg + 48) x R ra t) (.mask i k0) := by
  xenter hk
  obtain ⟨hR, hfix, hmac, hlt', hul', hax, hr11⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, hcx, hi, hlt⟩ := id hR
  obtain ⟨hok, hvok, hsa, hva, hia, hnam, hba, hdi, hicap, hn, hb8, hu64, hstk, hal, hdg⟩ := id hfix
  have hS : WrOK t.regs.r14.toBitVec 4096 := hsa.state
  have hcap := hok.cap
  have hlen : (hsOf x.ids.lv us i).length = i := by simp [hsOf, hi]
  have hwl : (ids64 us).length = us.length := by simp [ids64]
  have hui : us[i] < 2 ^ 64 := hu64 _ (List.getElem_mem hlt')
  have hlvl := hok.lv.len
  simp only [LoopMem, GCellsK, IdCells]
  rw [← h14] at hS ⊢
  xstep 2
  have hk1 : (s.regs.r9.toBitVec + s.regs.rax.toBitVec * 4#64 - x.ids.lv.base).toNat = 4 * us[i] := by
    rw [hr9, hax, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  refine wpS_rd (rd32_at (a := x.ids.lv.base) (vs := x.ids.lv.cells) (by xent) hk1 (by lia)) (fun r1 => ?_)
  have hacc1 : RdOK (s.regs.r9.toBitVec + s.regs.rax.toBitVec * 4#64) 4 := (RdOK.of_wr hia.2.1).within (by rw [hk1]; lia)
  have haddr4 : s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64 = t.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * (hsOf x.ids.lv us i).length) := by
    rw [hbp, hcx, hlen]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have hacc2 : WrOK (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
    rw [haddr4]
    exact hba.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hlen]; lia)
  refine wpS_wr (LB_wr (ws := ids64 us) (by xent) (by rw [hlen, hwl]; exact hlt') (by rw [hwl]; exact hb8) haddr4 (x.ids.lv.cells.getD us[i] 0#32)) (fun w0 => ?_)
  xrunH hk
  rotate_left 1
  ·
    have hb := word_ne (by assumption : (x.ids.lv.cells.getD us[i] 0#32 == 0#32) = false)
    xcut (.loop (i + 1) (k0 ||| lmask x.ids.lvm us[i]))
    · refine ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, ?_, hlt', take_succ_ne hlt' hlt hb⟩, hfix, ?_⟩
      · show s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
        rw [hcx, BitVec.ofNat_add]
      · unfold Mac
        rw [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some, List.map_append]
        exact covers_snoc hmac (hok.masks.lv.lmask hb)
    · show m ⊨ LoopMem V dg x us R ra t (i + 1) (k0 ||| lmask x.ids.lvm us[i])
      unfold LoopMem
      simp only [GCellsK, IdCells]
      rw [hsOf_succ _ hlt', ← hr11, ← h14]
      xsep hm
    · show 2 * (us.length - (i + 1)) + 1 < 2 * (us.length - i)
      lia
  all_goals
    xend
    exact bufG_end (Or.inr (Or.inl rfl)) h14 h15 hdf hkept (Satisfies.mono (by repeat (first | exact any_end | refine any_more ?_)) hm)

set_option maxHeartbeats 1600000 in
/-- Behind the loop: the line's id, the two makers, the common end. -/
theorem r_done {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (dg : Nat)
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dg (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dg (Kraken.Labels.label! "st_mk_const"))
    (hgap : ConLecheX86.F2.Prove.F1.IdTail.gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V ExprRec) {n : Nat} {us : List Nat} (hx : x.r = .const n us) (R : SepProp)
    (ra : Int64) (t : MachineData) (k0 : BitVec 32) : (cuts V dg x n us R ra t).Region ((paConstG V).Outcome (dg + 48) x R ra t) (.done k0) := by
  have hk2 : XInfixAt b4 (k + (b0 ++ b1 ++ b2 ++ b3).length) := infix_right_at (A := b0 ++ b1 ++ b2 ++ b3) hk rfl
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, hcx, hi, hlt⟩, hfix, hmac⟩ := hpre
  obtain ⟨hok, hvok, hsa, hva, hia, hnam, hba, hdi, hicap, hn, hb8, hu64, hstk, hal, hdg⟩ := id hfix
  have hcap := hok.cap
  have hlenE := hok.ex.len
  have hEx := hia.2.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hl : (hsOf x.ids.lv us us.length).length = (ids64 us).length := by simp [hsOf, ids64]
  have hl' : (hsOf x.ids.lv us us.length).length = us.length := by simp [hsOf]
  have hwl : (ids64 us).length = us.length := by simp [ids64]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hsa
  have hva' : V.acc s.regs.r14.toBitVec x.vi := by rw [h14]; exact hva
  have hus : ∀ u ∈ us, x.ids.lv.cells.getD u 0#32 ≠ 0#32 := by rw [List.take_length] at hlt; exact hlt
  have hrsp48 : RdOK s.regs.rsp.toBitVec 48 := by
    rw [hsp]
    exact StackOK.rd (t := t) hstk (by lia) (j := 40) (n := 48) (by lia) (by lia)
  have hidx : t.regs.rdi.toBitVec.toNat < x.ids.ex.cells.length := by lia
  simp only [LoopMem, GCellsK, IdCells]
  rw [LB_full hl, hwl, ht, ← h14, ← h15, grant_call _ _ (by lia)]
  xrunH hk
  rotate_left 1
  have w0 := (by assumption : x.ids.ex.cells.getD ((t.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 = 0#32)
  rw [idx_word (by lia), hdi] at w0
  · xcallHe (hll (hsOf x.ids.lv us us.length)) with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLListVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hbp]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hacc =>
      refine ⟨hsa', hva', ?_⟩
      show RdOK s.regs.rbp.toBitVec (4 * (hsOf x.ids.lv us us.length).length)
      rw [hbp, hl']
      exact (RdOK.of_wr hba).within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8)
      rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact stack48 hstk
    case hargs =>
      refine ⟨hok.st, hvok, ?_, ?_⟩
      · intro v hv
        simp only [hsOf, List.take_length, List.mem_map] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        exact hok.lvDec _ (hok.lv.look_mem (hus u hu))
      · show s.regs.r12.toBitVec.toNat = (hsOf x.ids.lv us us.length).length
        rw [h12, hl', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (bufG_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
        (Satisfies.mono (by repeat (first | exact any_end | refine any_more ?_)) hm')))
    case hret =>
      intro s1 _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ
      simp only [afterCall] at hmk1
      rw [hsOf_nat] at hmk1
      have hsome := ConLecheX86.Link.decodeLList_isSome x.p.st (us.map fun u => (x.ids.lv.cells.getD u 0#32).toNat)
      rw [List.all_eq_true.2 (by
        intro h hh
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
        exact hok.lvDec _ (hok.lv.look_mem (hus u hu)))] at hsome
      obtain ⟨lus, hlus⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨-, hX1, hdls⟩ := ConLecheX86.Link.internLsC2_spec hok.st.wf hlus hmk1
      have hdls' : (st1.decodeLs s1.regs.rax.toBitVec.toNat).isSome := by rw [hdls]; rfl
      have hl32 := ConLecheX86.F2.Prove.F1.PaConst.lt32_of_decodeLs2 hok1 hdls'
      obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (hok.nm.look_mem hn))
      xrunH hk
      xcallHe hmc with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hacc => exact ⟨StoreAcc2.of_grow hsa' hgr1, hva1, trivial⟩
      case hstk =>
        show StackAt dg (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact stack48 hstk
      case hargs =>
        refine ⟨hok1, hvok1, hD _ _ _ hvok1, ?_, ?_⟩
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]
          rw [hbx, toNat_sw32', ConLecheX86.Link.decodeN_ext hX1 hnq]; rfl
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]
          rw [toNat_sw32 hl32]
          exact hdls'
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (bufG_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
          (Satisfies.mono (by repeat (first | exact any_end | refine any_more ?_)) hm')))
      case hret =>
        intro s2 _
        refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, -⟩ := hφ
        simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
        rw [hbx, toNat_sw32', toNat_sw32 hl32] at hmk2
        obtain ⟨-, hX2, hdec⟩ := ConLecheX86.Link.mkConst2_spec hok1.wf (ConLecheX86.Link.decodeN_ext hX1 hnq) hdls hmk2
        xstep 5
        show wpS (ConLecheX86.F2.Prove.F1.IdTail.tailExpr "pa_const__xmask2") _ _ _ _
        refine wpS_conseq ?_ (term_tail (R := bufOut x.r t.noMem ∗ R) hdg (ConLecheX86.F2.Prove.F1.IdTail.end_expr hgap hk2) (k := k0) (fun st h => Or.inl (bufG_of h)) ?_ ?_ rfl ?_ hal hstk hok hsa hia hnam ?_ hicap w0 rfl ?_ (hX1.trans hX2) hok2
          (by rw [hdec]; rfl) hvok2 (by rw [← h14]; exact hva2) (ConLecheX86.F2.Prove.F1.Apply.grow_trans hgr1 hgr2)
          (fun _ => ConLecheX86.F2.Prove.F1.Masks.covers_const hok1.wf (by rw [ConLecheX86.Link.decodeN_ext hX1 hnq]; rfl) hdls' hmk2 (covers_llistC hok.st.wf (fun u hu => ?_) hmk1 (fun u hu => ?_))))
        · intro m hm
          rw [show bufOut x.r t.noMem = memRegion t.regs.rdx.toBitVec (8 * us.length) by rw [hx]; rfl, ht, ← h14, ← h15]
          refine Satisfies.mono (fin5 (a := t.regs.rbx.toBitVec) (b := t.regs.rbp.toBitVec) (d := t.regs.r12.toBitVec) (e := t.regs.rdi.toBitVec) hl' hb8 hdg) ?_
          rw [hbp] at hm
          simp only [GCellsK, IdCells]
          xnormt
          xsep hm
        · exact UInt64.toBitVec_inj.1 ht.symm
        · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
        · exact hkept
        · exact hdi
        · rw [hx]
          exact const_node hok hn hus hmk1 hmk2
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
          exact hok.lvDec _ (hok.lv.look_mem (hus v hv))
        · exact hmac u (by rw [List.take_length]; exact hu)
  all_goals
    xend
    exact bufG_end (Or.inr (Or.inl rfl)) h14 h15 hdf hkept (Satisfies.mono (by repeat (first | exact any_end | refine any_more ?_)) hm)

end ConLecheX86.F2.Prove.F1.Gap.PaConst
