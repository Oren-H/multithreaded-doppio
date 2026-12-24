import ConLecheX86.F2.Prove.F1.Gap.Obj.Mem
import ConLecheX86.Prove.F1.PiObjlist
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedList

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.ObjList
open ConLecheX86.Prove.F1.Obj hiding objC objlistC ObjRes ListRes dObj dList
open ConLecheX86.Prove.F1.Desc hiding DescImg descWords descWords_length descWords_get0 descWords_get1 descWords_get2 descAcc_of rowWords
open ConLecheX86.Prove.F1.PlacedObj (objC objlistC ObjRes ListRes dObj dList ObjV desc_in DescImg descWords descWords_length descWords_get0 descWords_get1 descWords_get2 descAcc_of rowWords)
open X86WP.Heap.SepProp
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

/-! ## The array read, by places -/

def ContJ (q : Rd) (k : Nat) (L : List (BitVec 8)) (ws : List Json) (c : Nat) : Prop := ∃ vs, ObjList.ContJ L vs c ∧ Pairs (ObjV q k) vs ws

structure Inv (Q : Rd) (x : LArgs) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) : Prop where
  c_le : c ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c
  cont : ContJ Q x.k x.L vs c
  blk : Blk x vs os cc

/-- The facts at `pi_objlist__close`: the cursor `c` at the closing `]`, the array `vs` read up to it. -/
structure CInv (Q : Rd) (x : LArgs) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) : Prop where
  c_lt : c < x.L.length
  nolf : 0x0A#8 ∉ x.L.take (c + 1)
  val : ∃ vs0, parseValue (line x.L) = some (.arr vs0, (line x.L).drop (c + 1)) ∧ Pairs (ObjV Q x.k) vs0 vs
  blk : Blk x vs os cc

variable [XHost]

/-- The entry's facts that the loop keeps. -/
structure Fix (r : Nat) (x : LArgs) (Q : Rd) (t : MachineData) : Prop where
  li : LineInv x.L
  k1 : 1 ≤ x.k
  k4 : x.k ≤ 4
  rk : rank x.k ≤ r
  ok : x.c.OK
  od : x.od + 2 ≤ x.c.IA.n
  rdL : X86WP.RdOK x.p x.L.length
  acc : ObjAcc x.S x.c
  stk : StackAt (dList r) t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  qok : Q.ok
  spans : Spans Q.cs x.p x.L
  qacc : Q.acc x.S

/-- The registers inside the function's frame, at the cursor `c` with `|os|` blocks read. -/
def ERegs (x : LArgs) (t s : MachineData) (c : Nat) (os : List ObjRec) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
  s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.c.IA.b + BitVec.ofNat 64 (8 * x.od) ∧
  s.regs.r12.toBitVec = BitVec.ofNat 64 x.k ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 os.length ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S

/-- The memory inside the function's frame: the return cell, the four saved registers, the slot with the block's
size in bytes, a callee's return cell and `pi_obj`'s grant, the line, the descriptors and the cells `cc`. -/
def FMem (r : Nat) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : BitVec 64) (cc : Cells) : SepProp :=
  ((q + 40#64) ↦₆₄ ra.toBitVec) ∗ ((q + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((q + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((q + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((q + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (q ↦₆₄ BitVec.ofNat 64 (8 * blockWords x.k)) ∗
    memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (dObj r)) (dObj r) ∗
    (((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S cc) ∗ R)

/-- The registers at `pi_objlist__start`: the frame built, `rax` the head word's value. -/
def SRegs (x : LArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rax.toBitVec = hdr x ∧
  s.regs.rbx.toBitVec = x.p ∧ s.regs.rbp.toBitVec = x.c.IA.b + BitVec.ofNat 64 (8 * x.od) ∧
  s.regs.r12.toBitVec = BitVec.ofNat 64 x.k ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S

inductive Cut
  | entry
  /-- the frame built, the area's top in `rax` -/
  | start
  /-- the element loop: cursor `c`, the values read `vs`, their objects `os`, the cells `cc` -/
  | elem (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells)
  /-- the block allocated: the element at `c` is read into the old top of the kind's area of `cc` -/
  | read (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells)
  /-- the closing bracket at `c` -/
  | close (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells)

def cuts (r : Nat) (x : LArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_objlist" | .start => "pi_objlist__start" | .elem _ _ _ _ => "pi_objlist__elem"
    | .read _ _ _ _ => "pi_objlist__read" | .close _ _ _ _ => "pi_objlist__close"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (objlistC r).args (x, Q) s ∧ (objlistC r).acc (x, Q) s ∧
        StackAt (dList r) s.regs.rsp.toBitVec
    | .start => fun s => SRegs x t s ∧ Fix r x Q t
    | .elem c vs os cc => fun s => ERegs x t s c os ∧ Fix r x Q t ∧ Inv Q x c vs os cc
    | .read c vs os cc => fun s => ERegs x t s c os ∧ Fix r x Q t ∧ Inv Q x c vs os cc ∧
        s.regs.rdx.toBitVec = (areaOf x.k cc).b + BitVec.ofNat 64 (8 * (areaOf x.k cc).n) ∧
        (areaOf x.k cc).n + blockWords x.k ≤ (areaOf x.k cc).W.length
    | .close c vs os cc => fun s => ERegs x t s c os ∧ Fix r x Q t ∧ CInv Q x c vs os cc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dList r)) (dList r) ∗ ((objlistC r).pre (x, Q) t.noMem ∗ R))
    | .start => fun s => SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec x.c)
    | .elem _ _ _ cc => fun s => SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec cc)
    | .read _ _ _ cc => fun s => SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (bump x.k cc))
    | .close _ _ _ cc => fun s => SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec cc)
  meas
    | .entry => fun _ => 2 ^ 65
    | .start => fun _ => x.L.length + 1
    | .elem c _ _ _ => fun _ => x.L.length + 1 - c
    | .read c _ _ _ => fun _ => x.L.length - c
    | .close _ _ _ _ => fun _ => 0

omit [XHost] in
/-- The grant of `pi_objlist` below the entry `rsp`: six words (four pushes, the slot, a callee's return cell)
and `pi_obj`'s grant. -/
theorem grantL {r : Nat} (hr : r ≤ 2) (q : BitVec 64) :
    memRegion (q - BitVec.ofNat 64 (dList r)) (dList r) =
      memRegion (q - BitVec.ofNat 64 8) 8 ∗ (memRegion (q - BitVec.ofNat 64 16) 8 ∗
        (memRegion (q - BitVec.ofNat 64 24) 8 ∗ (memRegion (q - BitVec.ofNat 64 32) 8 ∗
        (memRegion (q - BitVec.ofNat 64 40) 8 ∗ (memRegion (q - BitVec.ofNat 64 48) 8 ∗
        memRegion (q - BitVec.ofNat 64 48 - BitVec.ofNat 64 (dObj r)) (dObj r)))))) := by
  have hdl : dList r = 184 + 96 * r := rfl
  have hdo : dObj r = 136 + 96 * r := rfl
  have step : ∀ (q : BitVec 64) (d : Nat), 8 ≤ d → d < 2 ^ 64 →
      memRegion (q - BitVec.ofNat 64 d) d =
        memRegion (q - 8#64) 8 ∗ memRegion ((q - 8#64) - BitVec.ofNat 64 (d - 8)) (d - 8) :=
    fun q d h1 h2 => X86WP.region_top_split (n := 8) h1 h2
  rw [step q (dList r) (by lia) (by lia), step (q - 8#64) (dList r - 8) (by lia) (by lia),
    step (q - 8#64 - 8#64) (dList r - 8 - 8) (by lia) (by lia),
    step (q - 8#64 - 8#64 - 8#64) (dList r - 8 - 8 - 8) (by lia) (by lia),
    step (q - 8#64 - 8#64 - 8#64 - 8#64) (dList r - 8 - 8 - 8 - 8) (by lia) (by lia),
    step (q - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) (dList r - 8 - 8 - 8 - 8 - 8) (by lia) (by lia)]
  have e16 : q - 8#64 - 8#64 = q - 16#64 := by rw [BitVec.sub_sub]; rfl
  have e24 : q - 16#64 - 8#64 = q - 24#64 := by rw [BitVec.sub_sub]; rfl
  have e32 : q - 24#64 - 8#64 = q - 32#64 := by rw [BitVec.sub_sub]; rfl
  have e40 : q - 32#64 - 8#64 = q - 40#64 := by rw [BitVec.sub_sub]; rfl
  have e48 : q - 40#64 - 8#64 = q - 48#64 := by rw [BitVec.sub_sub]; rfl
  have en : dList r - 8 - 8 - 8 - 8 - 8 - 8 = dObj r := by rw [hdl, hdo]; lia
  rw [e16, e24, e32, e40, e48, en]

/-- The descriptor of kind `k` out of a memory that holds `DescImg`. -/
theorem desc_pick {P F : SepProp} {k : Nat} (hk : 1 ≤ k ∧ k ≤ 5) (h : P ⊢ DescImg ∗ F) :
    ∃ G, P ⊢ (descAddr k ↦₆₄ᵣ* descWords k) ∗ G :=
  desc_in hk.1 hk.2 h

/-- A jump to one of the three exits: the contract's end, the caller's frame unchanged. -/
theorem ol_rej {r : Nat} {x : LArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    (objlistC r).Outcome (dList r) (x, Q) R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

theorem pre_eq (r : Nat) (x : LArgs) (Q : Rd) (t : MachineData) :
    (objlistC r).pre (x, Q) t = ((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S x.c) ∗ Q.cells x.S := rfl

/-- A return of `pi_objlist`: what the contract's outcome asks, from the result and the memory. -/
theorem ol_ret {r : Nat} {x : LArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} (cf : Cells)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : ListRes Q x st.regs.rdx.toBitVec cf)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dList r)) (dList r) ∗
      (((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S cf) ∗ (Q.cells x.S ∗ R))) (hd : dList r ≤ 2 ^ 64) :
    (objlistC r).Outcome (dList r) (x, Q) R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hd
  rw [← SepProp.sepConj_assoc (_ ∗ DescImg ∗ _)] at hm
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
  simp only [objlistC]
  exact X86WP.Heap.Entails.sepExists_right cf (SepProp.pure_intro hres)

/-- The stack cells inside the frame, from the entry's stack fact. -/
theorem stk_frame {r : Nat} (hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dList r) tr) (hq : tr = q + 40#64) :
    X86WP.RdOK (q - 8#64) 56 ∧ X86WP.WrOK (q - 8#64) 56 := by
  have hdl : dList r = 184 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- `pi_obj`'s stack at the call inside the frame: its grant and its return cell lie in `pi_objlist`'s grant. -/
theorem stk_obj {r : Nat} (hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dList r) tr) (hq : tr = q + 40#64) :
    StackAt (dObj r) (q - 8#64) := by
  have hdl : dList r = 184 + 96 * r := rfl
  have hdo : dObj r = 136 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- `ps_skip_ws`'s stack at a call inside the frame: its return cell lies in `pi_objlist`'s grant. -/
theorem stk_skip {r : Nat} (hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dList r) tr) (hq : tr = q + 40#64) :
    StackAt 0 (q - 8#64) := by
  have hdl : dList r = 184 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- A give-up of a callee: the contract's end, the caller's frame unchanged. -/
theorem ol_end {r : Nat} {x : LArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (objlistC r).Outcome (dList r) (x, Q) R ra t ⟨st, a⟩ :=
  Or.inr ⟨hg, hm⟩

theorem r_close {kk : Nat} (hk : XInfixAt ObjList.code kk) (r : Nat) (hr : r ≤ 2) (x : LArgs) (Q : Rd) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) :
    (cuts r x Q R ra t).Region ((objlistC r).Outcome (dList r) (x, Q) R ra t) (.close c vs os cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hci⟩ := hpre
  obtain ⟨c_lt, nolf, ⟨vs0, val, hvw⟩, blk⟩ := hci
  have keep := blk.keep
  have hb : cc.IA.b = x.c.IA.b := keep.2.2.1.1
  have hlen : cc.IA.W.length = x.c.IA.W.length := keep.2.2.1.2.1
  obtain ⟨_, ⟨hIAn, hIA64⟩, _⟩ := hfix.ok
  have hod := hfix.od
  have hod1 : x.od + 1 < cc.IA.W.length := by lia
  have hwIA := hfix.acc.2.2.2.1.1
  have hw : WrOK (s.regs.rbp.toBitVec + 8#64) 8 := by
    rw [hbp]; exact hwIA.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have ea : cc.IA.b + BitVec.ofNat 64 (8 * (x.od + 1)) = s.regs.rbp.toBitVec + 8#64 := by
    rw [hbp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def,
    ConLecheX86.WordArrays.words_split cc.IA.b cc.IA.W (x.od + 1) hod1, ConLecheX86.WordArrays.ofNat_mul8, ea]
  obtain ⟨hsr, hsw⟩ := stk_frame hr hfix.stk hsp
  xrun hk
  xend
  have hbc := blk_close hfix.k4 hod blk (BitVec.ofNat 64 os.length)
  refine ol_ret (setCnt cc x.od (BitVec.ofNat 64 os.length)) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ ?_
    (by rw [show dList r = 184 + 96 * r from rfl]; lia)
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · refine ⟨c + 1, vs0, vs, os, ?_, by lia, nolf, val, hvw, blk.dec, hbc.1, ?_, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1,
      hbc.2.2.2.2.1, hbc.2.2.2.2.2.1, hbc.2.2.2.2.2.2⟩
    · show s.regs.rbx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (c + 1)
      rw [hbx, BitVec.ofNat_add, BitVec.add_assoc]
    · simp only [setCnt]; exact getD_set_eq' (by lia)
  · show m ⊨ _
    rw [hsp, grantL hr, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def]
    simp only [setCnt]
    rw [← ConLecheX86.WordArrays.words_set cc.IA.b cc.IA.W (x.od + 1) hod1, ConLecheX86.WordArrays.ofNat_mul8, ea,
      ← h13]
    xnormt
    xsep hm

theorem r_entry {kk : Nat} (hk : XInfixAt ObjList.code kk) (r : Nat)
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hr : r ≤ 2) (x : LArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts r x Q R ra t).Region ((objlistC r).Outcome (dList r) (x, Q) R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hdi, hLI, hsi, hdx, hk1, hk4, hrk, hS, hok, hod⟩, hqok, hqs⟩, ⟨⟨hrL, hacc⟩, hqa⟩, hstk⟩ := hpre
  replace hdi : s.regs.rdi.toBitVec = x.p := hdi
  replace hLI : LineInv x.L := hLI
  replace hsi : s.regs.rsi.toBitVec = x.c.IA.b + BitVec.ofNat 64 (8 * x.od) := hsi
  replace hdx : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.k := hdx
  replace hk1 : 1 ≤ x.k := hk1
  replace hk4 : x.k ≤ 4 := hk4
  replace hrk : rank x.k ≤ r := hrk
  replace hS : s.regs.r14.toBitVec = x.S := hS
  replace hok : x.c.OK := hok
  replace hod : x.od + 2 ≤ x.c.IA.n := hod
  replace hrL : RdOK x.p x.L.length := hrL
  replace hacc : ObjAcc x.S x.c := hacc
  have hacc0 := hacc
  obtain ⟨hr56, hw64, ⟨hwLA, hwL760⟩, ⟨hwIA, hwI784⟩, ⟨hwRA, hwR808⟩, hdacc⟩ := hacc0
  rw [← hS] at hr56 hw64 hwL760 hwI784 hwR808
  obtain ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩ := hok
  have hodW : x.od < x.c.IA.W.length := by lia
  have hwod : WrOK s.regs.rsi.toBitVec 16 := by
    rw [hsi]; exact hwIA.within (by rw [off_toNat (by lia)]; lia)
  have hrd := descAcc_of ⟨hk1, by lia⟩ hdacc
  rw [descWords_length] at hrd
  rw [pre_eq, SepProp.sepConj_assoc (_ ∗ DescImg ∗ _), grantL hr, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; lia
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL' : RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hrL
  have hdl : dList r = 184 + 96 * r := rfl
  have hdo : dObj r = 136 + 96 * r := rfl
  have hsr : RdOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hsw : WrOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  xrun hk
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept
  xcallHe hdesc with x.k (frame := F1)
  case hd => lia
  case hmem =>
    simp only [descC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, memRegion_zero]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat % 2 ^ 32 = x.k
    simp only [BitVec.toNat_setWidth]; lia
  case hacc => trivial
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8#64)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    simp only [descC, X86WP.afterCall] at hres
    simp only [descC, SepProp.emp_sepConj]
    rw [← hres] at hrd
    simp only [X86WP.afterCall, Reg64s.get64]
    xnormt
    refine wpS_rdw (a := descAddr x.k) (W := descWords x.k) 2 (addr := s'.regs.rax.toBitVec + 16#64)
      (desc_pick ⟨hk1, by lia⟩ (by xent)) (by rw [descWords_length]; lia) (by rw [hres]) (fun r16 => ?_)
    rw [descWords_get2] at r16
    xrun hk
    · have hkb : ¬ x.k = 4 := k_ne4 hdx (by assumption)
      xcut .start
      · refine ⟨⟨by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by simp only [hdr, areaOf_def, hkb, ↓reduceIte], hdi, hsi, r12_eq hdx,
          hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, hS⟩,
          ⟨hLI, hk1, hk4, hrk, ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩, hod, hrL, hacc,
            by rw [← hsp]; exact hstk, by rw [← hsp]; exact hal, hqok, hqs, hqa⟩⟩
      · rw [slot_eq] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xnormt
        xsep hm
      · lia
    · have hkb : x.k = 4 := k_eq4 hdx (by assumption)
      xcut .start
      · refine ⟨⟨by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by simp only [hdr, areaOf_def, hkb, ↓reduceIte], hdi, hsi, r12_eq hdx,
          hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, hS⟩,
          ⟨hLI, hk1, hk4, hrk, ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩, hod, hrL, hacc,
            by rw [← hsp]; exact hstk, by rw [← hsp]; exact hal, hqok, hqs, hqa⟩⟩
      · rw [slot_eq] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xnormt
        xsep hm
      · lia

theorem r_start {kk : Nat} (hk : XInfixAt ObjList.code kk) (r : Nat) (hr : r ≤ 2)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : LArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts r x Q R ra t).Region ((objlistC r).Outcome (dList r) (x, Q) R ra t) .start := by
  xenter hk
  obtain ⟨⟨hsp, hax, hbx, hbp, h12, h14, h15, hdf, hkept, hS⟩, hfix⟩ := hpre
  have hfix' := hfix
  obtain ⟨hLI, hk1, hk4, hrk, hok, hod, hrL, hacc, hstk, hal, -, -, -⟩ := hfix'
  have hok' := hok
  obtain ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩ := hok'
  obtain ⟨hsr, hsw⟩ := stk_frame hr hstk hsp
  have hodW : x.od < x.c.IA.W.length := by lia
  have hwIA := hacc.2.2.2.1.1
  have hwod : WrOK s.regs.rbp.toBitVec 16 := by
    rw [hbp]; exact hwIA.within (by rw [off_toNat (by lia)]; lia)
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; lia
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL' : RdOK s.regs.rbx.toBitVec x.L.length := hbx ▸ hrL
  rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def,
    ConLecheX86.WordArrays.words_split x.c.IA.b x.c.IA.W x.od hodW, ConLecheX86.WordArrays.ofNat_mul8, ← hbp,
    ← hbx, ← hS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have h := hal; rw [hsp] at h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; lia
  xstep 3
  refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L) 0 (addr := s.regs.rbx.toBitVec) (by xent) (by lia)
    (by simp) (fun r0 => ?_)
  generalize hb0 : x.L.getD 0 0#8 = b0 at r0
  xrun hk
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  rename_i h91
  have hnolf1 : 0x0A#8 ∉ x.L.take 1 := nolf_one hL1 (by rw [hb0, h91]; decide)
  have h0 : line x.L = 0x5B :: line (x.L.drop 1) := line_open (by lia) (by rw [hb0, h91])
  rw [ro_split s.regs.rbx.toBitVec x.L (c := 1) (by lia)]
  xcallHe hws with (⟨s.regs.rbx.toBitVec + 1#64, x.L.drop 1⟩ : LineArgs) (frame := f1)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, memRegion_zero]
    xnormt
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs => exact ⟨rfl, lineInv_drop hLI hnolf1⟩
  case hacc =>
    show X86WP.RdOK (s.regs.rbx.toBitVec + 1#64) (x.L.drop 1).length
    rw [List.length_drop]
    exact rd_from hrL' rfl hL1 (by decide)
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨j, hj, hrdx, hrax, hnolf, hwsd⟩ := hres
    simp only [X86WP.afterCall] at hrdx hrax hj hnolf hwsd
    simp only [List.length_drop] at hj
    have hrd1 : RdOK s'.regs.rdx.toBitVec (x.L.length - (1 + j)) :=
      rd_from hrL' (by rw [hrdx, BitVec.ofNat_add, BitVec.add_assoc]) (by lia) (by lia)
    clear r0
    xstep 1
    refine wpS_rd (a := s.regs.rbx.toBitVec + 1#64) (L := x.L.drop 1) j (addr := s'.regs.rdx.toBitVec)
      (by simp only [SkipWs.skipWsC]; xent) (by simp only [List.length_drop]; lia) hrdx (fun r1 => ?_)
    generalize hb1 : (x.L.drop 1).getD j 0#8 = b1 at r1
    have hj1 : 1 + j < x.L.length := by lia
    have hb1' : x.L[1 + j] = b1 := by rw [← getD_drop hj1]; exact hb1
    have hnolfj : 0x0A#8 ∉ x.L.take (1 + j) := NatList.nolf_add hnolf1 hnolf
    have hws' : ConLeche.Json.skipWs (line (x.L.drop 1)) = line (x.L.drop (1 + j)) := by
      rw [← hwsd, NatList.line_drop_eq (by simp only [List.length_drop]; lia) hnolf, NatList.drop_drop']
    xrun hk
    ·
      rename_i h93
      have h93' : b1 = 93#8 := by simpa using h93
      have hnolf2 : 0x0A#8 ∉ x.L.take (1 + j + 1) := NatList.nolf_succ hnolfj hj1 (by rw [hb1', h93']; decide)
      xcut (.close (1 + j) [] [] (setHd x.c x.od (hdr x)))
      · refine ⟨⟨hsp, by rw [hrdx, hbx, BitVec.ofNat_add, BitVec.add_assoc], hbp, h12, rfl, h14, h15, rfl, hkept,
          hS⟩, hfix, ⟨hj1, hnolf2, ?_, blk_start hok hod⟩⟩
        refine ⟨[], ?_, .nil⟩
        rw [NatList.line_drop_eq (by lia) hnolf2]
        exact valueJ_empty h0 hws' (by rw [line_cons_of hj1 hb1' (by rw [h93']; decide), h93']; rfl)
      · simp only [SkipWs.skipWsC] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def]
        simp only [setHd]
        rw [← ConLecheX86.WordArrays.words_set x.c.IA.b x.c.IA.W x.od hodW, ConLecheX86.WordArrays.ofNat_mul8,
          ← hbp, ← hbx, ← hS, ← hax, ro_split s.regs.rbx.toBitVec x.L (c := 1) (by lia)]
        xnormt
        xsep hm
      · lia

    ·
      rename_i h93
      xcut (.elem (1 + j) [] [] (setHd x.c x.od (hdr x)))
      · refine ⟨⟨hsp, by rw [hrdx, hbx, BitVec.ofNat_add, BitVec.add_assoc], hbp, h12, rfl, h14, h15, rfl, hkept,
          hS⟩, hfix, ⟨by lia, hnolfj,
          ⟨[], contJ_open h0 hws' (line_ne_cons (c := 93#8) hj1 hb1' (by simpa using h93)), .nil⟩, blk_start hok hod⟩⟩
      · simp only [SkipWs.skipWsC] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def]
        simp only [setHd]
        rw [← ConLecheX86.WordArrays.words_set x.c.IA.b x.c.IA.W x.od hodW, ConLecheX86.WordArrays.ofNat_mul8,
          ← hbp, ← hbx, ← hS, ← hax, ro_split s.regs.rbx.toBitVec x.L (c := 1) (by lia)]
        xnormt
        xsep hm
      · lia

theorem r_elem {kk : Nat} (hk : XInfixAt ObjList.code kk) (r : Nat) (hr : r ≤ 2) (x : LArgs) (Q : Rd) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) :
    (cuts r x Q R ra t).Region ((objlistC r).Outcome (dList r) (x, Q) R ra t) (.elem c vs os cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv⟩ := hpre
  have blk := hinv.blk
  obtain ⟨hr56, hw64, ⟨hwLA, hwL760⟩, ⟨hwIA, hwI784⟩, ⟨hwRA, hwR808⟩, hdacc⟩ := hfix.acc
  rw [← hS] at hwI784 hwR808
  obtain ⟨hsr, hsw⟩ := stk_frame hr hfix.stk hsp
  have hd12 : s.regs.r12.toBitVec.toNat % 2 ^ 32 = x.k := by
    rw [h12, BitVec.toNat_ofNat]; have := hfix.k4; lia
  rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
  xrun hk
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  · rename_i h4 hroom
    have hkb : ¬ x.k = 4 := k_ne4 hd12 h4
    have hIok := blk.ok.2.1
    have hn : (areaOf x.k cc).n + blockWords x.k ≤ (areaOf x.k cc).W.length := by
      simp only [areaOf_def, hkb, ↓reduceIte]
      exact room_ok hIok.1 (by have := hIok.2; lia) (by have := bw_le x.k; lia) hroom
    xcut (.read c vs os cc)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv,
        by simp only [areaOf_def, hkb, ↓reduceIte], hn⟩
    · rw [top_bump] at hm
      rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
      simp only [bump, hkb, ↓reduceIte]
      xnormt
      xsep hm
    · have := hinv.c_le; lia
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  · rename_i h4 hroom
    have hkb : x.k = 4 := k_eq4 hd12 h4
    have hRok := blk.ok.2.2
    have hn : (areaOf x.k cc).n + blockWords x.k ≤ (areaOf x.k cc).W.length := by
      simp only [areaOf_def, hkb, ↓reduceIte]
      exact room_ok hRok.1 (by have := hRok.2; lia) (by have := bw_le 4; lia) (hkb ▸ hroom)
    xcut (.read c vs os cc)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv,
        by simp only [areaOf_def, hkb, ↓reduceIte], hn⟩
    · rw [top_bump] at hm
      rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
      simp only [bump, if_pos hkb]
      xnormt
      xsep hm
    · have := hinv.c_le; lia

theorem r_read {kk : Nat} (hk : XInfixAt ObjList.code kk) (r : Nat) (hr : r ≤ 2)
    (hobj : (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : LArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (vs : List Json) (os : List ObjRec)
    (cc : Cells) :
    (cuts r x Q R ra t).Region ((objlistC r).Outcome (dList r) (x, Q) R ra t) (.read c vs os cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv, hrdx, hn⟩ := hpre
  have blk := hinv.blk
  have hc := hinv.c_le
  obtain ⟨vs0, hcont, hpr⟩ := hinv.cont
  have hLI := hfix.li
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL' : RdOK s.regs.rbx.toBitVec (x.L.drop c).length := by
    rw [List.length_drop]; exact rd_from hfix.rdL hbx hc (by lia)
  have hd12 : s.regs.r12.toBitVec.toNat % 2 ^ 32 = x.k := by
    rw [h12, BitVec.toNat_ofNat]; have := hfix.k4; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have h := hfix.al; rw [hsp] at h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; lia
  have hacc' : ObjAcc x.S (bump x.k cc) :=
    objAcc_keep (objAcc_keep hfix.acc blk.keep) (bump_keep _ _ (fun _ => False) (fun _ => False))
  have hokb : (bump x.k cc).OK := bump_ok blk.ok hn
  obtain ⟨hba, -, hna⟩ := bump_area x.k cc
  rw [FMem, ro_split x.p x.L (c := c) hc, ← hbx]
  xrun hk
  xcallHe hobj with ((⟨s.regs.rbx.toBitVec, x.L.drop c, x.k, x.S, bump x.k cc, (areaOf x.k cc).n⟩, Q) : OArgs × Rd)
    (frame := f1)
  case hd => have : dObj r = 136 + 96 * r := rfl; lia
  case hmem =>
    simp only [objC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨rfl, lineInv_drop hLI hinv.nolf, ?_, hfix.k1, by dsimp only; have := hfix.k4; lia, hfix.rk, ?_, hS,
      hokb, by dsimp only; lia⟩, hfix.qok, by show Spans Q.cs s.regs.rbx.toBitVec (x.L.drop c); rw [hbx]; exact hfix.spans.drop hc⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat % 2 ^ 32 = x.k
      simp only [BitVec.toNat_setWidth]; lia
    · show s.regs.rdx.toBitVec = _
      rw [hba]; exact hrdx
  case hacc => exact ⟨⟨hrL', hacc'⟩, hfix.qacc⟩
  case hstk => exact stk_obj hr hfix.stk hsp
  case hend =>
    intro ra' a' s' hends hm'
    refine X86WP.Runs.done (Or.inl (ol_end (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept) ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorbL hm')
  case hret =>
    intro s' _
    simp only [objC]
    refine wpS_open1 (fun c' hres' => ?_)
    obtain ⟨q, v0, v, o, hrdq, hq, hnolfq, hval, hvw, hdec, hblk', hkeep', hok', htop', h4', hfr'⟩ := hres'
    simp only [X86WP.afterCall, MachineData.noMem] at hrdq
    simp only [List.length_drop] at hq
    simp only [X86WP.afterCall, Reg64s.get64, MachineData.noMem]
    rw [ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := q) (by simp only [List.length_drop]; lia), ← hrdq]
    xnormt
    xrun hk
    have hLc : LineInv (x.L.drop c) := lineInv_drop hLI hinv.nolf
    have hLq : LineInv ((x.L.drop c).drop q) := lineInv_drop hLc hnolfq
    have hrq : RdOK s'.regs.rdx.toBitVec ((x.L.drop c).drop q).length := by
      simp only [List.length_drop]
      have := rd_from hrL' hrdq (by simp only [List.length_drop]; lia) (by lia)
      simp only [List.length_drop] at this; exact this
    xcallHe hws with (⟨s'.regs.rdx.toBitVec, (x.L.drop c).drop q⟩ : LineArgs) (frame := f2)
    case hd => lia
    case hmem =>
      simp only [SkipWs.skipWsC, memRegion_zero]
      xnormt
      xent
    case hal => exact hal0
    case hdf => rfl
    case hargs => exact ⟨rfl, hLq⟩
    case hacc => exact hrq
    case hstk => exact stk_skip hr hfix.stk hsp
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres2
      obtain ⟨j1, hj1, hrd2, hrax2, hnolf2, hwsd2⟩ := hres2
      simp only [X86WP.afterCall] at hrd2 hrax2 hj1 hnolf2 hwsd2
      simp only [List.length_drop] at hj1
      have hrd1 : RdOK s2.regs.rdx.toBitVec (((x.L.drop c).drop q).length - j1) := by
        have := rd_from hrq hrd2 (by simp only [List.length_drop]; lia) (by lia)
        exact this
      xrun hk
      refine wpS_rd (a := s'.regs.rdx.toBitVec) (L := (x.L.drop c).drop q) j1 (addr := s2.regs.rdx.toBitVec)
        (by simp only [SkipWs.skipWsC]; xent) (by simp only [List.length_drop]; lia) hrd2 (fun r1 => ?_)
      generalize hb1 : ((x.L.drop c).drop q).getD j1 0#8 = b1 at r1
      have hc2 : c + q + j1 < x.L.length := by lia
      have hb1' : x.L[c + q + j1] = b1 := by
        rw [← hb1, NatList.drop_drop', getD_drop (by lia)]
      have hq1 : 1 ≤ q := by
        have := parseValue_shorter hval; simp only [List.length_drop] at this; lia
      have hv : parseValue (line (x.L.drop c)) = some (v0, line (x.L.drop (c + q))) := by
        rw [hval, NatList.line_drop_eq (by simp only [List.length_drop]; lia) hnolfq, NatList.drop_drop']
      have hws1 : ConLeche.Json.skipWs (line (x.L.drop (c + q))) = line (x.L.drop (c + q + j1)) := by
        rw [← NatList.drop_drop', ← hwsd2, NatList.line_drop_eq (by simp only [List.length_drop]; lia) hnolf2,
          NatList.drop_drop', NatList.drop_drop', Nat.add_assoc]
      have hnolf2' := hnolf2
      have hn3 : 0x0A#8 ∉ x.L.take (c + q + j1) := by
        rw [NatList.drop_drop'] at hnolf2
        exact NatList.nolf_add (NatList.nolf_add hinv.nolf hnolfq) hnolf2
      have hblk : Blk x (vs ++ [v]) (os ++ [o]) c' := blk_step hfix.k4 hfix.od blk hdec hblk' hkeep' hok' htop' h4' hfr'
      have hrx2 : s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + q + j1) := by
        rw [hrd2, hrdq, hbx, addr3]
      xrun hk
      ·
        rename_i hcomma
        have hcm : line (x.L.drop (c + q + j1)) = 0x2C :: line (x.L.drop (c + q + j1 + 1)) := by
          rw [line_cons_of hc2 hb1' (by rw [hcomma]; decide), hcomma]; rfl
        have hn4 : 0x0A#8 ∉ x.L.take (c + q + j1 + 1) := NatList.nolf_succ hn3 hc2 (by rw [hb1', hcomma]; decide)
        have hjl : j1 < ((x.L.drop c).drop q).length := by simp only [List.length_drop]; lia
        have hnj : 0x0A#8 ∉ ((x.L.drop c).drop q).take (j1 + 1) :=
          NatList.nolf_succ hnolf2' hjl (by rw [← getD_get hjl, hb1, hcomma]; decide)
        have ea2 : s'.regs.rdx.toBitVec + BitVec.ofNat 64 (j1 + 1) = s2.regs.rdx.toBitVec + 1#64 := by
          rw [hrd2, BitVec.ofNat_add, BitVec.add_assoc]
        simp only [SkipWs.skipWsC]
        rw [ro_split s'.regs.rdx.toBitVec ((x.L.drop c).drop q) (c := j1 + 1) (by lia), ea2]
        xnormt
        xcallHe hws with (⟨s2.regs.rdx.toBitVec + 1#64, ((x.L.drop c).drop q).drop (j1 + 1)⟩ : LineArgs)
          (frame := f3)
        case hd => lia
        case hmem =>
          simp only [SkipWs.skipWsC, memRegion_zero]
          xnormt
          xent
        case hal => exact hal0
        case hdf => rfl
        case hargs => exact ⟨rfl, lineInv_drop hLq hnj⟩
        case hacc =>
          show RdOK (s2.regs.rdx.toBitVec + 1#64) (((x.L.drop c).drop q).drop (j1 + 1)).length
          have := rd_from hrd1 (j := 1) rfl (by lia) (by decide)
          rw [List.length_drop]
          rw [show ((x.L.drop c).drop q).length - j1 - 1 = ((x.L.drop c).drop q).length - (j1 + 1) by lia] at this
          exact this
        case hstk => exact stk_skip hr hfix.stk hsp
        case hend => intro _ _ _ h; exact h.elim
        case hret =>
          intro s3 hres3
          obtain ⟨j2, hj2, hrd3, hrax3, hnolf3, hwsd3⟩ := hres3
          simp only [X86WP.afterCall] at hrd3 hrax3 hj2 hnolf3 hwsd3
          have hL3 : ((x.L.drop c).drop q).drop (j1 + 1) = x.L.drop (c + q + j1 + 1) := by
            rw [NatList.drop_drop', NatList.drop_drop', show c + (q + (j1 + 1)) = c + q + j1 + 1 by lia]
          rw [hL3] at hwsd3 hnolf3 hj2
          simp only [List.length_drop] at hj2
          have hws2 : ConLeche.Json.skipWs (line (x.L.drop (c + q + j1 + 1))) =
              line (x.L.drop (c + q + j1 + 1 + j2)) := by
            rw [← hwsd3, NatList.line_drop_eq (by simp only [List.length_drop]; lia) hnolf3, NatList.drop_drop']
          have hw64 : WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [hS]; exact hfix.acc.2.1
          simp only [X86WP.afterCall, Reg64s.get64]
          rw [ObjCells_def, ← hS]
          xnormt
          xrun hk
          · xend
            exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
          · xcut (.elem (c + q + j1 + 1 + j2) (vs ++ [v]) (os ++ [o]) { c' with fuel := c'.fuel - 1#64 })
            · refine ⟨⟨hsp, ?_, hbp, h12, ?_, h14, h15, rfl, hkept, hS⟩, hfix, ⟨by lia,
                NatList.nolf_add hn4 hnolf3, ⟨_, contJ_step hcont hv hws1 hcm hws2, hpr.snoc hvw⟩, blk_fuel hblk _ (sub_one_le_of_ult (by assumption) (Cells.Keep.fuel_le hblk.keep))⟩⟩
              · show s3.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + q + j1 + 1 + j2)
                rw [hrd3, hrd2, hrdq, hbx, addr5]
              · show s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (os ++ [o]).length
                rw [h13, r13_succ, List.length_append, List.length_singleton]
            · simp only [SkipWs.skipWsC] at hm
              rw [FMem, ObjCells_def, ro_split x.p x.L (c := c) hc, ← hbx,
                ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := q) (by simp only [List.length_drop]; lia), ← hrdq,
                ro_split s'.regs.rdx.toBitVec ((x.L.drop c).drop q) (c := j1 + 1) (by lia), ea2, ← hS]
              xnormt
              xsep hm
            · lia
      ·
        xend
        exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
      ·
        rename_i hcomma hcl
        have hn4 : 0x0A#8 ∉ x.L.take (c + q + j1 + 1) := NatList.nolf_succ hn3 hc2 (by rw [hb1', hcl]; decide)
        have hclose : line (x.L.drop (c + q + j1)) = 0x5D :: line (x.L.drop (c + q + j1 + 1)) := by
          rw [line_cons_of hc2 hb1' (by rw [hcl]; decide), hcl]; rfl
        xcut (.close (c + q + j1) (vs ++ [v]) (os ++ [o]) c')
        · refine ⟨⟨hsp, hrx2, hbp, h12, ?_, h14, h15, rfl, hkept, hS⟩, hfix, ⟨hc2, hn4, ?_, hblk⟩⟩
          · show s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (os ++ [o]).length
            rw [h13, r13_succ, List.length_append, List.length_singleton]
          · refine ⟨_, ?_, hpr.snoc hvw⟩
            rw [NatList.line_drop_eq (by lia) hn4]
            exact valueJ_end hcont hv hws1 hclose
        · simp only [SkipWs.skipWsC] at hm
          rw [FMem, ro_split x.p x.L (c := c) hc, ← hbx,
            ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := q) (by simp only [List.length_drop]; lia), ← hrdq]
          xnormt
          xsep hm
        · lia

/-- **`pi_objlist` meets its contract at rank bound `r ≤ 2`**, given `pi_obj`'s contract at the same bound and the
contracts of `pi_desc` and `ps_skip_ws`, on every host that holds its code, at every placement `kk`. -/
theorem piObjlist_meets_code {kk : Nat} (hk : XInfixAt ObjList.code kk) {r : Nat} (hr : r ≤ 2)
    (hobj : (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj"))
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) :
    (objlistC r).Meets (dList r) (Kraken.Labels.label! "pi_objlist") := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨x, Q⟩ := y
  have hdl : dList r = 184 + 96 * r := rfl
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts r x Q R ra t).runs_label (fun
    | .entry => r_entry hk r hdesc hws hr x Q R ra t
    | .start => r_start hk r hr hws x Q R ra t
    | .elem c vs os cc => r_elem hk r hr x Q R ra t c vs os cc
    | .read c vs os cc => r_read hk r hr hobj hws x Q R ra t c vs os cc
    | .close c vs os cc => r_close hk r hr x Q R ra t c vs os cc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F1.PlacedList
