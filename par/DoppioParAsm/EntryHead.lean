import DoppioParAsm.EntryText
import DoppioParAsm.EntryCounts

/-!
# `rg_cl_fold`, up to the call of the loop

The walk from the entry to `cap_tiers`, after the release's `fr_entry` (`ConLecheX86/F2/Again/FoldHead.lean`). A guard that fails
returns 3. Otherwise the registers are saved in the state block, `lo` (`%rdx`) goes to 2560, the number of records at 1200
becomes the smaller of itself and `hi` (`%rcx`), and `cl_mark` copies the block, with both numbers in it, and goes on into
`cap_tiers`.
-/

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs bytesOf textImage SliceOk)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK boot_of_ult wr_from wr_at wbase_aligned addr_zero)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Walk.Fold (region56 wpS_pureL)
open ConLecheX86.F2.Again (Flag codeMark mark_runs MarkArgs wpS_call_at GoRegsAt)
open ConLecheX86.Isa

namespace Doppio.Par.EntryR

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}

/-- The number that `cmpq %rcx, %rax; cmovaq %rcx, %rax` leaves: the smaller of the two. -/
theorem min_word (m : Nat) (hm : m < 2 ^ 32) (hi : BitVec 64) :
    (if hi.ult (BitVec.ofNat 64 m) then hi else BitVec.ofNat 64 m) = BitVec.ofNat 64 (min hi.toNat m) := by
  have e : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  by_cases h : hi.ult (BitVec.ofNat 64 m) = true
  · rw [if_pos h]
    rw [BitVec.ult, decide_eq_true_eq, e] at h
    rw [Nat.min_eq_left (Nat.le_of_lt h), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [if_neg h]
    rw [BitVec.ult, decide_eq_true_eq, e] at h
    rw [Nat.min_eq_right (by lia)]

/-- **What stands behind the copy.** `hT` is the heap with the lowered view, `hE` that of the named words, `ws` are the block's words
as the two hold them. -/
structure Marked (P : PartsF2 code ro k0 k1) (x : CallArgs) (lo hi : BitVec 64) (w : Saved) (hT hE : Heap) (ws : List (BitVec 64)) : Prop where
  low : Lowered P x lo hi.toNat hT
  boot : BootOK x
  words : (BlockWords x w (P.top x) (P.B x)).holds hE
  disj : hT.Disjoint hE
  len : ws.length = 512
  block : exactly (hT.union hE) ⊢ (Wof x ↦₆₄* ws) ∗ anyHeap
  flag : WrOK (Wof x + 57741312#64) 8

/-- What the fold leaves alone: the named words, the copy of the block, the flag, the read-only parts, the return cell, the caller's frame. -/
def FirstFrame (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra v : BitVec 64) (hE : Heap) (ws : List (BitVec 64)) (R : SepProp) : SepProp :=
  exactly hE ∗ ((Wof x + 57737216#64) ↦₆₄* ws) ∗ Flag (Wof x) v ∗ RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ R)

/-- **The state at the entry of `cap_tiers`**; `k`: the place of what stands behind the call of `cl_mark`. -/
def AtFirst (P : PartsF2 code ro k0 k1) (x : CallArgs) (lo hi : BitVec 64) (w : Saved) (ra : BitVec 64) (R : SepProp) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cap_tiers" ∧ GoRegsAt P x st.data ∧ ∃ k, XInfixAt rest k ∧ ∃ (hT hE : Heap) (ws : List (BitVec 64)), Marked P x lo hi w hT hE ws ∧
    st.data.dmem ⊨ (exactly hT ∗ ((P.top x - 8#64) ↦₆₄ (Host.addrOf k).toBitVec) ∗ NatOpTblCells) ∗ FirstFrame code ro k0 k1 x w ra (ws.getD 273 0#64) hE ws R

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
set_option maxRecDepth 100000 in
/-- The words as the walk leaves them, put together. -/
theorem words_regroup (x : CallArgs) (w : Saved) (top B c l : BitVec 64) (r M C F T O R X : SepProp) :
    ((Wof x + 1200#64) ↦₆₄ c) ∗ ((Wof x + 2560#64) ↦₆₄ l) ∗ ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 48#64) ↦₆₄ w.r15) ∗ ((Wof x + 40#64) ↦₆₄ w.r14) ∗ ((Wof x + 32#64) ↦₆₄ w.r13) ∗ ((Wof x + 24#64) ↦₆₄ w.r12) ∗ ((Wof x + 16#64) ↦₆₄ w.rbp) ∗
      ((Wof x + 8#64) ↦₆₄ w.rbx) ∗ (Wof x ↦₆₄ w.ersp) ∗ r ∗ (((Wof x + 512#64) ↦₆₄ Wof x) ∗ ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗
        ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗ ((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗ M ∗ (C ∗ F) ∗ X ∗ T ∗ O) ∗ R =
      M ∗ (((Two (Wof x) c l ∗ X) ∗ BlockWords x w top B) ∗ (C ∗ F) ∗ (T ∗ O ∗ r ∗ R)) := by
  unfold BlockWords ExitCells Two
  ac_rfl

/-- The word at 2560 lies in the work region, and none of the named places covers it. -/
theorem lo_inside (P : PartsF2 code ro k0 k1) {x : CallArgs} (hb : BootOK x) (hel : P.ElOK x) (hs : SliceOk x.work x.wlen) :
    ∀ y, InRegion (Wof x + 2560#64) 8 y → InRegion x.work x.wlen y ∧ ¬ Named (Wof x) (P.top x) y := by
  intro y hy
  have hb' : (padOf x.work).toNat + 2097152 ≤ x.wlen := hb
  have hs' : x.work.toNat + x.wlen ≤ 2 ^ 64 := hs
  have hL : Lof x = x.wlen - (padOf x.work).toNat := rfl
  have hWn : (Wof x).toNat = x.work.toNat + (padOf x.work).toNat := by show (x.work + padOf x.work).toNat = _; rw [BitVec.toNat_add]; lia
  have hy' : (y - (Wof x + 2560#64)).toNat < 8 := hy
  have hd : (y - Wof x).toNat = 2560 + (y - (Wof x + 2560#64)).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hyn : y.toNat = (Wof x).toNat + (y - Wof x).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨by unfold InRegion; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), fun hn => ?_⟩
  unfold Named at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h | h
  case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    have := top_behind P hb hel (by lia) h
    unfold InRegion at this
    have h3 : (y - (Wof x + 2097152#64)).toNat = 2 ^ 64 + (y - Wof x).toNat - 2097152 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    lia
  all_goals
    unfold InRegion at h
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The walk -/

/-- **What `rg_cl_fold` is given**: what the release's `cl_fold` is given, `lo` in `%rdx` and `hi` in `%rcx`. -/
structure GivenAt (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (lo hi : BitVec 64) (s : MachineData) : Prop where
  call : ConLecheX86.Hand.Own.PinCells.CallInE x s
  apart : ConLecheX86.Check.V2.CodeApart code k0 x s
  lo : s.regs.rdx.toBitVec = lo
  hi : s.regs.rcx.toBitVec = hi
  acc : CallAccFold code ro k0 k1 x s

inductive ECut | entry

def ecuts (code ro : Program) (k0 k1 : Nat) (Inv : CallArgs → List (BitVec 8) → Prop) (x : CallArgs) (lo hi : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ECut where
  lab | .entry => "rg_cl_fold"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ GivenAt code ro k0 k1 x lo hi s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (callPreFold code ro k0 k1 Inv x ∗ R))
  meas
    | .entry => fun _ => 0

/-- **The return with `v`** to the caller, no claim made. -/
def Returned (v : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧ Kraken.X64.SysV.Ret 0 (Satisfies (anyHeap ∗ R)) ra t st.data ∧ Kept t st.data ∧ st.data.regs.rax.toBitVec = v

/-- Where the runs from `rg_cl_fold` come: back to the caller with 3 at a guard, or to `cap_tiers`. -/
def HeadPost (P : PartsF2 code ro k0 k1) (x : CallArgs) (lo hi : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  Returned 3#64 R ra t st ∨ AtFirst P x lo hi (savedOf t) ra.toBitVec R st

set_option maxHeartbeats 4000000 in
/-- **The walk from the entry to `cap_tiers`.** -/
theorem er_entry {k : Nat} (hk : XInfixAt EntryR.code k) (P : PartsF2 code ro k0 k1) (Inv : CallArgs → List (BitVec 8) → Prop)
    (hI : ∀ x w s, CallAccFold code ro k0 k1 x s → Inv x w → pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ JAgain P x ∗ anyHeap)
    (htbl : ∀ a, RO2 code ro k0 k1 a ⊢ NatOpTblCells ∗ RO2 code ro k0 k1 a)
    {km : Nat} (hmark : XInfixAt codeMark km) (x : CallArgs) (hfree : LoFree P x) (lo hi : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ecuts code ro k0 k1 Inv x lo hi R ra t).Region (HeadPost P x lo hi R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hcin, hapart, hrdx, hrcx, hacc⟩, hal⟩ := hpre
  obtain ⟨hrP, hrW, hwW, hrR, hwR, hrImg⟩ := hacc
  xrun hk
  · rename_i hge
    obtain ⟨hdi, hsi, -, -, hw8, hr9, hsI, hsP, hsW, -⟩ := hcin
    have hboot8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat + 2097152 ≤ s.regs.r9.toBitVec.toNat := boot_of_ult _ _ hge
    have hboot : (padOf x.work).toNat + 2097152 ≤ x.wlen := by
      rw [← hw8, ← hr9]; exact hboot8
    have hsav : savedOf s = savedOf t := by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsaved
      unfold savedOf
      rw [hsp, b1, b2, b3, b4, b5, b6]
    have hbootR : (padOf s.regs.r8.toBitVec).toNat + 2097152 ≤ x.wlen := by rw [hw8]; exact hboot
    have hwF := wr_from s.regs.r8.toBitVec (hw8 ▸ hwW : WrOK s.regs.r8.toBitVec x.wlen) (by rw [hw8]; lia)
    have hWofP : Wof x = s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec := by show x.work + padOf x.work = _; rw [← hw8]
    have hent : (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ callPreFold code ro k0 k1 Inv x ∗ R ⊢
        ∃∗ y : Heap × Nat × BitVec 64 × BitVec 64 × List (BitVec 64), ⌜P.ElOK x ∧ (∀ z, Named (Wof x) (P.top x) z → InRegion x.work x.wlen z) ∧ (∃ hT, Counts P x hT y.1 y.2.1 y.2.2.1) ∧ y.2.2.2.2.length = 512⌝ ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1200#64) ↦₆₄ BitVec.ofNat 64 y.2.1) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2560#64) ↦₆₄ y.2.2.1) ∗
        memRegion (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 8#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 16#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 24#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 32#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 40#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 48#64) 8 ∗
        memRegion (P.top x - 8#64) 8 ∗ AgainAt (Wof x) y.2.2.2.1 y.2.2.2.2 ∗
        exactly y.1 ∗ NatOpTblCells ∗ RO2 code ro k0 k1 x) ∗ R)) := by
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (open_fold P x Inv (fun w hw => hI x w s ⟨hrP, hrW, hwW, hrR, hwR, hrImg⟩ hw) (htbl x)))) ?_
      rw [sepExists_sepConj, sepConj_sepExists]
      refine sepExists_elim fun hT => ?_
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (again_open (Wof x)))))))) ?_
      simp only [sepExists_sepConj, sepConj_sepExists]
      refine sepExists_elim fun y => ?_
      refine entails_trans (pull _ _ _ _ _ _ _ _ _) (pure_elim fun ⟨hW, hy⟩ => ?_)
      obtain ⟨hR, m, v, hC⟩ := counts_open hW hfree (lo_inside P hboot hW.el hsW)
      refine entails_trans ?_ (sepExists_intro (hR, m, v, y))
      refine entails_trans ?_ (pure_intro ⟨hW.el, hW.inside, ⟨hT, hC⟩, hy⟩)
      refine sepConj_mono_right (sepConj_mono_left ?_)
      rw [hC.split]
      unfold ExtraCells Two
      rw [hWofP]
      dsimp only
      refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (region56 (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)))))) ?_
      exact Entails.of_eq (by ac_rfl)
    refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => Satisfies.mono hent hm) ?_
    refine wpS_openEx (fun y hy => ?_)
    obtain ⟨hR, cnt, was, fl, old⟩ := y
    obtain ⟨hel, hin, ⟨hT0, hC⟩, hold⟩ := hy
    dsimp only at hin hC hold ⊢
    unfold AgainAt Flag
    generalize hCe : Wof x + 57737216#64 = C
    generalize hFl : Wof x + 57741312#64 = Fl
    xrun hk
    · -- behind the guards
      have h14e : s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) = Wof x := hWofP.symm
      simp only [h14e, hrdx, hrcx, min_word cnt hC.small hi]
      refine wpS_conseq (M' := Satisfies (∃∗ y : Heap × Heap, ⌜Lowered P x lo hi.toNat y.1 ∧ (BlockWords x (savedOf s) (P.top x) (P.B x)).holds y.2 ∧ y.1.Disjoint y.2⌝ ∗ (memRegion (P.top x - 8#64) 8 ∗ ((exactly y.1 ∗ exactly y.2) ∗
        ((C ↦₆₄* old) ∗ (Fl ↦₆₄ fl)) ∗ (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))))) (fun m hm => Satisfies.mono ?_ hm) ?_
      · refine entails_trans (Entails.of_eq (words_regroup x (savedOf s) (P.top x) (P.B x) _ _ _ _ _ _ _ _ _ _)) ?_
        refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (hC.low lo hi)))) ?_
        simp only [sepExists_sepConj, sepConj_sepExists]
        refine sepExists_elim fun hT => ?_
        refine entails_trans (Entails.of_eq (by ac_rfl : _ = ⌜Lowered P x lo hi.toNat hT⌝ ∗ (memRegion (P.top x - 8#64) 8 ∗ ((exactly hT ∗ BlockWords x (savedOf s) (P.top x) (P.B x)) ∗
          ((C ↦₆₄* old) ∗ (Fl ↦₆₄ fl)) ∗ (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))))) (pure_elim fun hL => ?_)
        refine entails_trans (sepConj_mono_right (sepConj_mono_left (exact_beside _ hT))) ?_
        simp only [sepExists_sepConj, sepConj_sepExists]
        refine sepExists_elim fun hE => entails_trans ?_ (sepExists_intro (hT, hE))
        refine entails_trans (Entails.of_eq (by ac_rfl : _ = ⌜(BlockWords x (savedOf s) (P.top x) (P.B x)).holds hE ∧ hT.Disjoint hE⌝ ∗ (memRegion (P.top x - 8#64) 8 ∗ ((exactly hT ∗ exactly hE) ∗
          ((C ↦₆₄* old) ∗ (Fl ↦₆₄ fl)) ∗ (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))))) (pure_elim fun h2 => ?_)
        exact pure_intro ⟨hL, h2⟩
      refine wpS_openEx (fun y hy => ?_)
      obtain ⟨hT, hE⟩ := y
      obtain ⟨hL, hw, hd⟩ := hy
      dsimp only at hL hw hd ⊢
      obtain ⟨ws, hl, he⟩ := block_words hel hL.own hboot hsW hw hd
      rw [← exactly_union hd, he]
      have hb' : (padOf x.work).toNat + 2097152 ≤ x.wlen := hboot
      have hS : WrOK (Wof x) 4096 := by rw [hWofP]; exact hwF.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hw8]; lia)
      have hstk := P.stk x hboot hel hsW hwW
      refine wpS_call_at (F := MarkArgs.pre ⟨Wof x, ws, old, fl⟩ ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗ (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) ?_ hstk.2.2.2 hstk.2.2.1 hdf ?_
      · show _ ⊢ memRegion (P.top x - 8#64) 8 ∗ (((Wof x ↦₆₄* ws) ∗ ((Wof x + 57737216#64) ↦₆₄* old) ∗ ((Wof x + 57741312#64) ↦₆₄ fl)) ∗ _)
        rw [hCe, hFl]
        exact Entails.of_eq (by ac_rfl)
      · intro j hj m hm
        have hm' : m ⊨ MarkArgs.pre ⟨Wof x, ws, old, fl⟩ ∗ (((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
            (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) :=
          Satisfies.mono (Entails.of_eq (by ac_rfl)) (show m ⊨ ((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (MarkArgs.pre ⟨Wof x, ws, old, fl⟩ ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
            (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) from hm)
        refine Runs.mono (mark_runs (x := ⟨Wof x, ws, old, fl⟩) (R := ((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
          (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) hmark ?_ ?_ ?_) ?_
        · exact ⟨hl, hold, rfl, RdOK.of_wr hS, wrOK_inside hwW (fun y hy => hin y (by unfold Named; simp only [hy, true_or, or_true])) (by lia),
            wrOK_inside hwW (fun y hy => hin y (by unfold Named; simp only [hy, or_true])) (by lia)⟩
        · exact hdf
        · exact hm'
        rintro ⟨s3, pc⟩ ⟨hpc, hsp3, ⟨-, -, -, -, g14, g15⟩, hdf3, hm3⟩
        dsimp only at hpc hsp3 g14 g15 hdf3 hm3
        refine Or.inl (Or.inr ⟨hpc, ⟨congrArg (·.toBitVec) g14, congrArg (·.toBitVec) g15, congrArg (·.toBitVec) hsp3, hdf3⟩, j, hj, hT, hE, ws, ⟨hL, hboot, ?_, hd, hl, ?_,
          wrOK_inside hwW (fun y hy => hin y (by unfold Named; simp only [hy, or_true])) (by lia)⟩, Satisfies.mono ?_ hm3⟩)
        · rw [← hsav]; exact hw
        · rw [he]; exact sepConj_mono_right (entails_anyHeap _)
        · unfold MarkArgs.post FirstFrame Flag
          rw [← hsav]
          show ((Wof x ↦₆₄* ws) ∗ ((Wof x + 57737216#64) ↦₆₄* ws) ∗ ((Wof x + 57741312#64) ↦₆₄ ws.getD 273 0#64)) ∗ _ ⊢
            (exactly hT ∗ ((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ NatOpTblCells) ∗ (exactly hE ∗ ((Wof x + 57737216#64) ↦₆₄* ws) ∗
              ((Wof x + 57741312#64) ↦₆₄ ws.getD 273 0#64) ∗ RO2 code ro k0 k1 x ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))
          rw [hCe, hFl]
          show ((Wof x ↦₆₄* ws) ∗ (C ↦₆₄* ws) ∗ (Fl ↦₆₄ ws.getD 273 0#64)) ∗ (((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
            (NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) ⊢ _
          refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((Wof x ↦₆₄* ws) ∗ exactly (without (hT.union hE) (Wof x) 4096)) ∗ (((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (C ↦₆₄* ws) ∗
            (Fl ↦₆₄ ws.getD 273 0#64) ∗ NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) ?_
          rw [← he, exactly_union hd]
          exact Entails.of_eq (by ac_rfl)
    all_goals
      xend
      refine Or.inl ⟨rfl, ⟨congrArg (fun r => r.toBitVec + 8#64) hsp, hdf, hsaved, ?_⟩, hkept, rfl⟩
      apply sysv_ret_mem (by lia)
      rw [memRegion_zero, emp_sepConj, ← hsp]
      refine Satisfies.mono ?_ hm
      exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_anyHeap _) (entails_refl _))
  ·
    xend
    refine Or.inl ⟨rfl, ⟨congrArg (fun r => r.toBitVec + 8#64) hsp, hdf, hsaved, ?_⟩, hkept, rfl⟩
    apply sysv_ret_mem (by lia)
    rw [memRegion_zero, emp_sepConj, ← hsp]
    refine Satisfies.mono ?_ hm
    exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_anyHeap _) (entails_refl _))

end Doppio.Par.EntryR

#print axioms Doppio.Par.EntryR.er_entry
