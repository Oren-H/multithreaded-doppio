import ConLecheX86.Prove.F1.PiObjlist
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.IndLRec

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PgInd

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue)
open X86WP.Heap.SepProp

def b0 : Program := ⸨prog|
pg_ind:
  pushq %rbx
  callq ps_skip_ws
  movq %rdx, %rbx
  movq 776(%r14), %rax
  movq 792(%r14), %rcx
  subq %rax, %rcx
  cmpq $80, %rcx
  jb cl_exhausted
  leaq 80(%rax), %rcx
  movq %rcx, 784(%r14)
  movq 800(%r14), %rcx
  movq %rcx, 808(%r14)
  movq 752(%r14), %rcx
  movq %rcx, 760(%r14)
  movq %rbx, %rdi
  movl $5, %esi
  movq %rax, %rdx
  callq pi_obj
  movq 776(%r14), %rax
  leaq 1280(%r14), %rsi
  movq $22, 0(%rsi)
  movq $0, 8(%rsi)
  movq 64(%rax), %rcx
  movq %rcx, 16(%rsi)
  movq 72(%rax), %rcx
  movq %rcx, 24(%rsi)
  movq 24(%rax), %rcx
  movq %rcx, 32(%rsi)
  movq 32(%rax), %rcx
  movq %rcx, 40(%rsi)
  movq 48(%rax), %rcx
  movq %rcx, 48(%rsi)
  movq 56(%rax), %rcx
  movq %rcx, 56(%rsi)
  popq %rbx
  retq⸩

def code : Program := b0

/-- The hand-written block is the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pg_ind := by rfl

/-! ## The contract -/

/-- `pg_ind`'s ghost values: the cursor and the line from it, the state block, the reader's cells before the line,
LREC's eight words before. -/
structure IArgs where
  p : BitVec 64
  L : List (BitVec 8)
  S : BitVec 64
  c : Cells
  lr : List (BitVec 64)

/-- The three base cells of the state block (S_LIST_BASE, S_IND_BASE, S_RULE_BASE). -/
def BaseCells (S : BitVec 64) (c : Cells) : SepProp :=
  ((S + 752#64) ↦₆₄ c.LA.b) ∗ ((S + 776#64) ↦₆₄ c.IA.b) ∗ ((S + 800#64) ↦₆₄ c.RA.b)

/-- The cells at the line's start: LISTBUF's and RULEBUF's tops at their bases, INDBUF's 10 words up (the IND
block's room). -/
def reset (c : Cells) : Cells :=
  { c with LA := { c.LA with n := 0 }, IA := { c.IA with n := 10 }, RA := { c.RA with n := 0 } }

/-- LREC after an inductive line: D_IND (22), index 0, the IND block's words 8, 9 (types), 3, 4 (ctors),
6, 7 (recs). -/
def lrecOf (W : List (BitVec 64)) : List (BitVec 64) :=
  [22#64, 0#64, W.getD 8 0#64, W.getD 9 0#64, W.getD 3 0#64, W.getD 4 0#64, W.getD 6 0#64, W.getD 7 0#64]

/-- An area does not wrap past `2 ^ 64`. -/
def Fits (A : Area) : Prop := A.b.toNat + 8 * A.W.length < 2 ^ 64

def IndRes (x : IArgs) (rdx : BitVec 64) (c' : Cells) : Prop :=
  ∃ q v d, rdx = x.p + BitVec.ofNat 64 q ∧ q ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take q ∧
    parseValue (Json.skipWs (line x.L)) = some (v, (line x.L).drop q) ∧ decodeInductive v = .ok d ∧
    IndLRec (lrecOf c'.IA.W) c' d ∧ (reset x.c).Keep c' (Span 0 10) (fun _ => False) ∧ c'.OK ∧
    IndApartAt (lrecOf c'.IA.W) c' d

variable [XHost]

/-- **`pg_ind`'s contract** (grant 288: the saved `rbx`, a callee's return cell and `pi_obj`'s grant at rank 2). -/
def pgIndC : Contract IArgs where
  pre x _ := (x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S x.c ∗ BaseCells x.S x.c ∗ ((x.S + 1280#64) ↦₆₄* x.lr)
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧ t.regs.r14.toBitVec = x.S ∧
    Fits x.c.LA ∧ Fits x.c.IA ∧ Fits x.c.RA ∧ x.lr.length = 8
  post x _ s := ∃∗ c' : Cells, ⌜IndRes x s.regs.rdx.toBitVec c'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S c' ∗ BaseCells x.S x.c ∗ ((x.S + 1280#64) ↦₆₄* lrecOf c'.IA.W))
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length ∧ ObjAcc x.S x.c ∧ X86WP.RdOK (x.S + 752#64) 8 ∧
    X86WP.RdOK (x.S + 776#64) 8 ∧ X86WP.RdOK (x.S + 800#64) 8 ∧ X86WP.WrOK (x.S + 1280#64) 64

theorem pre_eq (x : IArgs) (t : MachineData) :
    pgIndC.pre x t = (x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S x.c ∗ BaseCells x.S x.c ∗
      ((x.S + 1280#64) ↦₆₄* x.lr) := rfl

theorem post_eq (x : IArgs) (t s : MachineData) :
    pgIndC.post x t s = ∃∗ c' : Cells, ⌜IndRes x s.regs.rdx.toBitVec c'⌝ ∗
      ((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S c' ∗ BaseCells x.S x.c ∗
        ((x.S + 1280#64) ↦₆₄* lrecOf c'.IA.W)) := rfl

omit [XHost] in
theorem BaseCells_def (S : BitVec 64) (c : Cells) :
    BaseCells S c = (((S + 752#64) ↦₆₄ c.LA.b) ∗ ((S + 776#64) ↦₆₄ c.IA.b) ∗ ((S + 800#64) ↦₆₄ c.RA.b)) := by
  rw [BaseCells]

omit [XHost] in
theorem lrecOf_def (W : List (BitVec 64)) :
    lrecOf W = [22#64, 0#64, W.getD 8 0#64, W.getD 9 0#64, W.getD 3 0#64, W.getD 4 0#64, W.getD 6 0#64,
      W.getD 7 0#64] := by
  rw [lrecOf]

omit [XHost] in
theorem reset_def (c : Cells) :
    reset c = { c with LA := { c.LA with n := 0 }, IA := { c.IA with n := 10 }, RA := { c.RA with n := 0 } } := by
  rw [reset]

/-! ## The cut -/

inductive Cut | entry

def cuts (x : IArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pg_ind"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pgIndC.args x s ∧ pgIndC.acc x s ∧
        StackAt 288 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 288) 288 ∗ (pgIndC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1

/-! ## Helpers -/

omit [XHost] in
/-- The grant below the entry `rsp`: the saved `rbx`, a callee's return cell, `pi_obj`'s grant at rank 2. -/
theorem grantI (q : BitVec 64) :
    memRegion (q - BitVec.ofNat 64 288) 288 =
      memRegion (q - BitVec.ofNat 64 8) 8 ∗ (memRegion (q - BitVec.ofNat 64 16) 8 ∗
        memRegion (q - BitVec.ofNat 64 16 - BitVec.ofNat 64 (dObj 2)) (dObj 2)) := by
  have step : ∀ (q : BitVec 64) (d : Nat), 8 ≤ d → d < 2 ^ 64 →
      memRegion (q - BitVec.ofNat 64 d) d =
        memRegion (q - 8#64) 8 ∗ memRegion ((q - 8#64) - BitVec.ofNat 64 (d - 8)) (d - 8) :=
    fun q d h1 h2 => X86WP.region_top_split (n := 8) h1 h2
  rw [step q 288 (by omega) (by omega), step (q - 8#64) (288 - 8) (by omega) (by omega)]
  have e16 : q - 8#64 - 8#64 = q - 16#64 := by rw [BitVec.sub_sub]; rfl
  rw [e16]
  rfl

omit [XHost] in
theorem len8 {l : List (BitVec 64)} (h : l.length = 8) :
    ∃ l0 l1 l2 l3 l4 l5 l6 l7, l = [l0, l1, l2, l3, l4, l5, l6, l7] := by
  match l, h with
  | [l0, l1, l2, l3, l4, l5, l6, l7], _ => exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, rfl⟩

omit [XHost] in
/-- An owned word list of at least 10 words: its first ten words as cells. -/
theorem words10 (a : BitVec 64) (W : List (BitVec 64)) (h : 10 ≤ W.length) :
    (a ↦₆₄* W) = ((a ↦₆₄ W.getD 0 0#64) ∗ ((a + 8#64) ↦₆₄ W.getD 1 0#64) ∗ ((a + 16#64) ↦₆₄ W.getD 2 0#64) ∗
      ((a + 24#64) ↦₆₄ W.getD 3 0#64) ∗ ((a + 32#64) ↦₆₄ W.getD 4 0#64) ∗ ((a + 40#64) ↦₆₄ W.getD 5 0#64) ∗
      ((a + 48#64) ↦₆₄ W.getD 6 0#64) ∗ ((a + 56#64) ↦₆₄ W.getD 7 0#64) ∗ ((a + 64#64) ↦₆₄ W.getD 8 0#64) ∗
      ((a + 72#64) ↦₆₄ W.getD 9 0#64) ∗ ((a + 80#64) ↦₆₄* W.drop 10)) := by
  match W, h with
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: w9 :: rest, _ =>
    simp only [pointsToWords64_cons, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
      List.drop_zero, BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
/-- The room test passed: INDBUF holds at least 10 words. -/
theorem room10 {len : Nat} (hl : 8 * len < 2 ^ 64)
    (h : (BitVec.ofNat 64 (8 * len)).ult 80#64 = false) : 10 ≤ len := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h
  rw [Nat.mod_eq_of_lt hl] at h
  have : (80#64 : BitVec 64).toNat = 80 := rfl
  omega

omit [XHost] in
theorem reset_ok {c : Cells} (hL : Fits c.LA) (hI : Fits c.IA) (hR : Fits c.RA) (h10 : 10 ≤ c.IA.W.length) :
    (reset c).OK := by
  rw [reset_def]
  exact ⟨⟨Nat.zero_le _, hL⟩, ⟨h10, hI⟩, ⟨Nat.zero_le _, hR⟩⟩

theorem objAcc_reset {S : BitVec 64} {c : Cells} (h : ObjAcc S c) : ObjAcc S (reset c) := by
  rw [reset_def]; exact h

omit [XHost] in
theorem bw5 : blockWords 5 = 10 := by
  unfold blockWords; rw [tabOf_words]; rfl

omit [XHost] in
/-- LREC's cells, at offsets from its base. -/
theorem lrec_cells (r : BitVec 64) (l1 l2 l3 l4 l5 l6 l7 : BitVec 64) :
    (((r + 1288#64) ↦₆₄ l1) ∗ ((r + 1296#64) ↦₆₄ l2) ∗ ((r + 1304#64) ↦₆₄ l3) ∗ ((r + 1312#64) ↦₆₄ l4) ∗
      ((r + 1320#64) ↦₆₄ l5) ∗ ((r + 1328#64) ↦₆₄ l6) ∗ ((r + 1336#64) ↦₆₄ l7)) =
    (((r + 1280#64 + 8#64) ↦₆₄ l1) ∗ ((r + 1280#64 + 16#64) ↦₆₄ l2) ∗ ((r + 1280#64 + 24#64) ↦₆₄ l3) ∗
      ((r + 1280#64 + 32#64) ↦₆₄ l4) ∗ ((r + 1280#64 + 40#64) ↦₆₄ l5) ∗ ((r + 1280#64 + 48#64) ↦₆₄ l6) ∗
      ((r + 1280#64 + 56#64) ↦₆₄ l7)) := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
/-- LREC's eight cells as written, folded into its word list. -/
theorem lrec_fold (lq a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) (F : SepProp) :
    (((lq + 56#64) ↦₆₄ a7) ∗ ((lq + 48#64) ↦₆₄ a6) ∗ ((lq + 40#64) ↦₆₄ a5) ∗ ((lq + 32#64) ↦₆₄ a4) ∗
      ((lq + 24#64) ↦₆₄ a3) ∗ ((lq + 16#64) ↦₆₄ a2) ∗ ((lq + 8#64) ↦₆₄ a1) ∗ (lq ↦₆₄ a0) ∗ F) =
    ((lq ↦₆₄* [a0, a1, a2, a3, a4, a5, a6, a7]) ∗ F) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  ac_rfl

/-- A jump to `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem pg_rej {x : IArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) :
    pgIndC.Outcome 288 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-- A give-up of a callee: the contract's end, the caller's frame unchanged. -/
theorem pg_end {x : IArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    pgIndC.Outcome 288 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨hg, hm⟩

/-- A return of `pg_ind`: what the contract's outcome asks, from the result and the memory. -/
theorem pg_ret {x : IArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (cf : Cells)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : IndRes x st.regs.rdx.toBitVec cf)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 288) 288 ∗
      (((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S cf ∗ BaseCells x.S x.c ∗
        ((x.S + 1280#64) ↦₆₄* lrecOf cf.IA.W)) ∗ R)) :
    pgIndC.Outcome 288 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
  rw [post_eq]
  exact X86WP.Heap.Entails.sepExists_right cf (SepProp.pure_intro hres)

/-! ## The region -/

set_option maxHeartbeats 1000000 in
theorem r_entry {kk : Nat} (hk : XInfixAt code kk)
    (hobj : (objC 2).Meets (dObj 2) (Kraken.Labels.label! "pi_obj"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : IArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pgIndC.Outcome 288 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hLI, hS, hfL, hfI, hfR, hlr8⟩,
    ⟨hrL, hacc, hr752, hr776, hr800, hw1280⟩, hstk⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hr56, hw64, ⟨hwLA, hwL760⟩, ⟨hwIA, hwI784⟩, ⟨hwRA, hwR808⟩, hdacc⟩ := hacc0
  rw [← hS] at hr56 hw64 hwL760 hwI784 hwR808 hr752 hr776 hr800 hw1280
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, hlr⟩ := len8 hlr8
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hdo : dObj 2 = 272 := rfl
  have hsr : RdOK (s.regs.rsp.toBitVec - 16#64) 24 := hstk.1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hsw : WrOK (s.regs.rsp.toBitVec - 16#64) 24 := hstk.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [pre_eq, grantI, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, BaseCells_def, hlr, ← hS]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  xrun hk
  xcallHe hws with (⟨x.p, x.L⟩ : LineArgs) (frame := f1)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, memRegion_zero, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hdi, hLI⟩
  case hacc => exact hrL
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 hres1
    obtain ⟨j, hj, hrd1, -, hnolf1, hwsd1⟩ := hres1
    simp only [X86WP.afterCall] at hrd1 hj hnolf1 hwsd1
    simp only [SkipWs.skipWsC, X86WP.afterCall, Reg64s.get64, MachineData.noMem, memRegion_zero]
    rw [ObjList.ro_split x.p x.L (c := j) (by omega), ← hrd1]
    xnormt
    xrun hk
    · xend
      exact pg_rej hm (by simp only [← SepProp.sepConj_assoc]; exact ObjList.any_frame) hsaved.2.2.2.2.1
        hsaved.2.2.2.2.2 (by first | exact hdf | rfl) hkept
    · rename_i hroom
      have hfI' : x.c.IA.b.toNat + 8 * x.c.IA.W.length < 2 ^ 64 := hfI
      have h10 : 10 ≤ x.c.IA.W.length := room10 (by omega) hroom
      have hokr : (reset x.c).OK := reset_ok hfL hfI hfR h10
      have hLj : LineInv (x.L.drop j) := ObjList.lineInv_drop hLI hnolf1
      have hrLj : RdOK s1.regs.rdx.toBitVec (x.L.drop j).length := by
        rw [List.length_drop]; exact ObjList.rd_from hrL hrd1 (by omega) (by omega)
      xcallHe hobj with (⟨s1.regs.rdx.toBitVec, x.L.drop j, 5, x.S, reset x.c, 0⟩ : OArgs) (frame := f2)
      case hd => rw [hdo]; omega
      case hmem =>
        simp only [objC_pre, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
        simp only [reset_def, Nat.mul_zero, BitVec.add_zero, Nat.reduceMul]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
      case hdf => rfl
      case hargs =>
        rw [objC_args]
        refine ⟨rfl, hLj, rfl, (by decide : 1 ≤ 5), (by decide : 5 ≤ 5), (by decide : rank 5 ≤ 2), ?_, hS, hokr, ?_⟩
        · show x.c.IA.b = (areaOf 5 (reset x.c)).b + BitVec.ofNat 64 (8 * 0)
          simp only [areaOf_def, reset_def, Nat.mul_zero, BitVec.add_zero]
          rfl
        · show 0 + blockWords 5 ≤ (areaOf 5 (reset x.c)).n
          rw [bw5, areaOf_def, reset_def]; simp
      case hacc => exact ⟨hrLj, objAcc_reset hacc⟩
      case hstk =>
        show StackAt (dObj 2) (s.regs.rsp.toBitVec - 8#64 - 8#64)
        rw [hdo]
        refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;>
        · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case hend =>
        intro ra' a' s' hends hm'
        refine X86WP.Runs.done (Or.inl (pg_end (ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept) ?_))
        repeat (first | exact hm' | replace hm' := ObjList.any_absorbL hm')
      case hret =>
        intro s2 _
        simp only [objC_post]
        refine ObjList.wpS_open1 (fun c' hres' => ?_)
        obtain ⟨q, v, o, hrdq, hq, hnolfq, hval, hdec, hblk', hkeep', hok', -, -, hfr'⟩ := hres'
        simp only [X86WP.afterCall] at hrdq
        simp only [List.length_drop] at hq
        simp only [X86WP.afterCall, Reg64s.get64]
        have hbI : c'.IA.b = x.c.IA.b := hkeep'.2.2.1.1
        have hlI : c'.IA.W.length = x.c.IA.W.length := hkeep'.2.2.1.2.1
        rw [ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, words10 c'.IA.b c'.IA.W (by omega), hbI, ← hS]
        xnormt
        xrun hk
        rw [lrec_cells s.regs.r14.toBitVec]
        generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hw1280 ⊢
        xrun hk
        xend
        dsimp only at hnolfq hval hdec hblk' hkeep'
        have h10x : 10 ≤ c'.IA.W.length := by omega
        have h54 : ¬ ((5 : Nat) = 4) := by decide
        simp only [h54, ↓reduceIte, bw5] at hkeep'
        obtain ⟨d, hdI, ho⟩ : ∃ d, decodeInductive v = .ok d ∧ o = ofDecl d := by
          unfold decodeK at hdec
          simp only [show ((5 : Nat) = 1) = False by decide, show ((5 : Nat) = 2) = False by decide,
            show ((5 : Nat) = 3) = False by decide, show ((5 : Nat) = 4) = False by decide, ↓reduceIte] at hdec
          cases hd : decodeInductive v with
          | error e => rw [hd] at hdec; cases hdec
          | ok d => rw [hd] at hdec; cases hdec; exact ⟨d, rfl, rfl⟩
        obtain ⟨ts, cs, rs, rfl⟩ := decodeInductive_ind hdI
        subst ho
        have hb : BlockAt 5 c'.LA c'.IA c'.RA 0 (.ind ts cs rs) := hblk'
        rw [BlockAt_ind] at hb
        obtain ⟨-, hT, hC, hR⟩ := hb
        refine pg_ret c' ?_ (by first | rfl | exact hdf) hsaved hkept ?_ ?_
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]
        · refine ⟨j + q, v, .ind ts cs rs, ?_, by omega, NatList.nolf_add hnolf1 hnolfq, ?_, hdI, ?_, hkeep', hok',
            ?_⟩
          · show s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (j + q)
            rw [hrdq, hrd1, BitVec.ofNat_add, BitVec.add_assoc]
          · have hl : line (x.L.drop j) = (line x.L).drop j := (NatList.line_drop_eq (by omega) hnolf1).symm
            rw [← hwsd1, ← hl, hval, hl, List.drop_drop]
          · rw [IndLRec_def, lrecOf_def]
            exact ⟨ts, cs, rs, rfl, rfl, rfl, rfl, hT, hC, hR⟩
          ·
            have hfr5 := hfr'
            rw [fresh_ind] at hfr5
            obtain ⟨-, -, hTn, -⟩ := hT
            obtain ⟨-, -, hCn, -⟩ := hC
            obtain ⟨-, -, hRn, -⟩ := hR
            simp only [Nat.zero_add] at hfr5 hTn hCn hRn
            rw [IndApartAt_def]
            intro ts' cs' rs' heq ot oc oR hTl hCl hRl
            cases heq
            have hTl' : ListIn c'.IA.b c'.IA.n 20 (c'.IA.W.getD 8 0#64) (c'.IA.W.getD 9 0#64) ot := hTl
            have hCl' : ListIn c'.IA.b c'.IA.n 10 (c'.IA.W.getD 3 0#64) (c'.IA.W.getD 4 0#64) oc := hCl
            have hRl' : ListIn c'.IA.b c'.IA.n 15 (c'.IA.W.getD 6 0#64) (c'.IA.W.getD 7 0#64) oR := hRl
            rw [wOff_of_listIn hok'.2.1 hTl', wOff_of_listIn hok'.2.1 hCl', wOff_of_listIn hok'.2.1 hRl', hTn, hCn,
              hRn] at hfr5
            exact hfr5
        · show m ⊨ _
          rw [lrec_fold, ← words10 x.c.IA.b c'.IA.W h10x] at hm
          rw [← hsp, grantI, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, BaseCells_def, lrecOf_def, ← hS,
            hlq, hbI, ObjList.ro_split x.p x.L (c := j) (by omega), ← hrd1]
          xnormt
          xsep hm

/-- **`pg_ind` meets its contract** on every host that holds its code, at every placement `kk`, given
`pi_obj`'s contract at rank bound 2 and `ps_skip_ws`'s. -/
theorem pgInd_meets_code {kk : Nat} (hk : XInfixAt code kk)
    (hobj : (objC 2).Meets (dObj 2) (Kraken.Labels.label! "pi_obj"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) :
    pgIndC.Meets 288 (Kraken.Labels.label! "pg_ind") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hobj hws x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`pg_ind` meets its contract**: the code the reader reads from the pinned text of `pg_ind`, placed anywhere in any host program, given `pi_obj`'s contract at rank bound 2 and
`ps_skip_ws`'s. -/
theorem pg_ind_meets {kk : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pg_ind kk)
    (hobj : (objC 2).Meets (dObj 2) (Kraken.Labels.label! "pi_obj"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) :
    pgIndC.Meets 288 (Kraken.Labels.label! "pg_ind") :=
  pgInd_meets_code (code_eq_text ▸ hk) hobj hws

end ConLecheX86.Prove.F1.PgInd
