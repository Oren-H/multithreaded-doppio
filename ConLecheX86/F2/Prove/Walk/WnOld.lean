import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.F2.Prove.Walk.WnCode
import ConLecheX86.F2.Prove.Walk.PinCall
import ConLecheX86.F2.Prove.Walk.GoMBase
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- The counter's cells with the word `o` where the last generation's walk is named. -/
def NumCellsW (S : BitVec 64) (c : NumSt) (o : BitVec 32) : SepProp :=
  ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ o) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* c.wn) ∗
    ConLecheX86.Hand.Kept.WkTab.WkCells S c.wk

/-- `OldMem` with any word where the last generation's walk is named. -/
def OldMemW (S : BitVec 64) (x : OArgs) (o : BitVec 32) : SepProp :=
  (((S + 532#64) ↦₃₂ x.gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws) ∗ ((S + 3840#64) ↦₆₄ x.c48)) ∗ NumCellsW S x.nst o

/-- **The contract of `inst_rev_n_old` at any word**: only where it is the running number's the older table's live slots have to be this walk's. -/
def oldW : Contract (OArgs × BitVec 32) where
  pre x t := OldMemW t.regs.r14.toBitVec x.1 x.2
  args x t := x.1.ws.length = aWords ∧ x.1.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.1.gen x.1.ws ∧
    (x.2 = numW x.1.nst.num → MemoInv Rest.none x.1.args x.1.n x.1.st x.1.gen x.1.ws) ∧ t.regs.rbp.toBitVec.toNat < 2 ^ 16
  post x := oldC.post x.1
  ends x := oldC.ends x.1
  acc x := oldC.acc x.1

/-- The word 1 is no number's. -/
theorem one_ne_numW {N : Nat} (h : N < 2 ^ 16) : (1#32 : BitVec 32) ≠ numW N := by
  intro e
  have := congrArg BitVec.toNat e
  rw [numW_toNat h, BitVec.toNat_ofNat] at this
  lia

def oldP (Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop) : Contract (OArgs × BitVec 32) where
  pre x t := OldMemW t.regs.r14.toBitVec x.1 x.2
  args x _ := x.1.ws.length = aWords ∧ x.1.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.1.gen x.1.ws ∧ (x.2 = numW x.1.nst.num → Ok x.1 x.1.gen x.1.ws)
  post x t s := ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ⌜s.regs.r13.toBitVec = BitVec.setWidth 64 gen' ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧ Ok x.1 gen' ws'⌝ ∗
    OldMem t.regs.r14.toBitVec x.1 gen' ws' (kd48 t.regs.rcx.toBitVec.toNat t.regs.rbp.toBitVec.toNat) { x.1.nst with old := x.1.nst.num }
  ends x := oldC.ends x.1
  acc x := oldC.acc x.1

def OkDead (Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop) : Prop :=
  ∀ (x : OArgs) (gen : BitVec 32) (ws : List (BitVec 64)), (∀ (P : BitVec 64 → BitVec 32 → Prop) (k : Nat), k < 16 → MemoOK P k gen ws) → Ok x gen ws

inductive OCut where
  | entry
  | key
  | wrap
  | have' (gen : BitVec 32) (ws : List (BitVec 64))

def kOf (t : MachineData) : BitVec 64 := kd48 t.regs.rcx.toBitVec.toNat t.regs.rbp.toBitVec.toNat

/-- What stands at the two inner labels. -/
def OIn (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ (s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15) ∧
    s.df = false ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi

def ocuts (Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop) (x : OArgs) (o : BitVec 32) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts OCut where
  lab
    | .entry => "inst_rev_n_old" | .key => "inst_rev_n_old__key" | .wrap => "inst_rev_n_old__wrap" | .have' .. => "inst_rev_n_old__have"
  pre
    | .entry => fun s => s = t
    | .key => fun s => OIn t s ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (kF t.regs.rcx.toBitVec.toNat)
    | .wrap => OIn t
    | .have' gen ws => fun s => OIn t s ∧ ws.length = aWords ∧ StampsLe gen ws ∧ Ok x gen ws
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
        (OldMemW t.regs.r14.toBitVec x o ∗ R))
    | .key => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
        (OldMemW t.regs.r14.toBitVec x o ∗ R))
    | .wrap => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
        (OldMem t.regs.r14.toBitVec x (x.gen + 1#32) x.ws (kOf t) { x.nst with old := x.nst.num } ∗ R))
    | .have' gen ws => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
        (OldMem t.regs.r14.toBitVec x gen ws (kOf t) { x.nst with old := x.nst.num } ∗ R))
  meas | .entry => fun _ => 3 | .key => fun _ => 2 | .wrap => fun _ => 1 | .have' .. => fun _ => 0

theorem o_entry {Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop} {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_old k) (x : OArgs) (o : BitVec 32) (R : SepProp) (ra : Int64) (t : MachineData) (hdf : t.df = false) :
    (ocuts Ok x o R ra t).Region (Pin.OutcomePin (oldP Ok) 16 (x, o) R ra t) .entry := by
  xenter hk
  subst hpre
  xrun hk stops ["inst_rev_n_old__key"]
  · rename_i h
    xcut .key
    · refine ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, hdf, rfl, rfl⟩, ?_⟩
      have h' : s.regs.rcx.toBitVec.toNat < 65536 := by simpa [BitVec.ult] using h
      show s.regs.rcx.toBitVec = _
      rw [kF_of_lt h', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact hm
  · rename_i h _
    xcut .key
    · refine ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, hdf, rfl, rfl⟩, ?_⟩
      have h' : ¬ s.regs.rcx.toBitVec.toNat < 65536 := by simpa [BitVec.ult] using h
      show (0#64 : BitVec 64) = _
      unfold kF; rw [ite_eq_right h']
    · exact hm

set_option maxHeartbeats 4000000 in
theorem o_key {Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop} (hd : OkDead Ok) {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_old k) (x : OArgs) (o : BitVec 32) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (oldP Ok).args (x, o) t.noMem) (hacc : oldC.acc x t.noMem) :
    (ocuts Ok x o R ra t).Region (Pin.OutcomePin (oldP Ok) 16 (x, o) R ra t) .key := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h14, h15⟩, hdf, hdi, hsi⟩, hcx⟩ := hpre
  obtain ⟨hlen, hwb, hsl, hold⟩ := id hargs
  obtain ⟨hwS, hwT⟩ := id hacc
  replace hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwS
  simp only [OldMemW, NumCellsW]
  rw [← h14, ← hsp]
  xstep 5
  have hk48 : s.regs.rcx.toBitVec <<< 48 ||| s.regs.rbp.toBitVec <<< 32 = kOf t := by
    rw [hcx, hbp, kOf, kd48, k48, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hk48]
  have hin : ∀ r8 r9 rcx, OIn t { s with regs := { s.regs with r8 := r8, r9 := r9, rcx := rcx } } :=
    fun _ _ _ => ⟨hsp, ⟨hbx, hbp, h12, h14, h15⟩, hdf, hdi, hsi⟩
  xstep 1
  xstep 1
  xstep 1
  xstep 1
  ·
    rename_i h
    have he : numW x.nst.num = o := by simpa using h
    xcut (.have' x.gen x.ws)
    · exact ⟨hin _ _ _, hlen, hsl, hold he.symm⟩
    · simp only [OldMem, NumCells]
      rw [← h14, ← hsp]
      rw [← he] at hm
      xsep hm
  · rename_i h
    xrun hk stops ["inst_rev_n_old__have", "inst_rev_n_old__wrap"]
    ·
      rename_i hc
      have hg : x.gen.toNat + 1 = 2 ^ 32 := by have := x.gen.isLt; have := of_decide_eq_true hc; lia
      xcut .wrap
      · exact hin _ _ _
      · simp only [OldMem, NumCells]
        rw [← h14, ← hsp]
        xsep hm
    ·
      rename_i hc
      have hg : x.gen.toNat + 1 < 2 ^ 32 := by have := of_decide_eq_false hc; lia
      obtain ⟨hmo, hsl', -⟩ := memo_bump hsl hg
      xcut (.have' (x.gen + 1#32) x.ws)
      · exact ⟨hin _ _ _, hlen, hsl', hd _ _ _ hmo⟩
      · simp only [OldMem, NumCells]
        rw [← h14, ← hsp]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem o_wrap {Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop} (hd : OkDead Ok) {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_old k) (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (x : OArgs) (o : BitVec 32) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : (oldP Ok).args (x, o) t.noMem) (hacc : oldC.acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 16 t) :
    (ocuts Ok x o R ra t).Region (Pin.OutcomePin (oldP Ok) 16 (x, o) R ra t) .wrap := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h14, h15⟩, hdf, hdi, hsi⟩ := hpre
  obtain ⟨hlen, hwb, hsl, hold⟩ := id hargs
  obtain ⟨hwS, hwT⟩ := id hacc
  replace hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwS
  have hwr := memo_wrap hlen
  obtain ⟨hsr, hsw⟩ := id hstk
  simp only [OldMem, NumCells]
  rw [← h14, ← hsp]
  rw [← hsp] at hal hsr hsw
  have h16 : memRegion (s.regs.rsp.toBitVec - 16#64) 16 = memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := memRegion_split (s.regs.rsp.toBitVec - 16#64) 8 8 (by decide)
    rw [show s.regs.rsp.toBitVec - 16#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    exact h
  xrun hk
  rw [h16]
  xcallHe hw with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
  case Fw =>
    exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ kOf t) ∗
      ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.nst.num) ∗ ((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.nst.num) ∗
      ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((s.regs.r14.toBitVec + oWn) ↦₆₄* x.nst.wn) ∗
      ConLecheX86.Hand.Kept.WkTab.WkCells s.regs.r14.toBitVec x.nst.wk ∗ R
  case hd => decide
  case hmem =>
    simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact Entails.of_eq (by ac_rfl)
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hlen, hwb⟩
  case hacc => exact ⟨hwT, hwS.sub 532 4 (by lia), RdOK.of_wr (hwS.sub 928 8 (by lia))⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres
    obtain ⟨-, hdi', hsi', -, -, -, -⟩ := hres
    simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
    xrun hk stops ["inst_rev_n_old__have"]
    xcut (.have' 1#32 (clearStamps x.ws))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h14, h15⟩, rfl, hdi'.trans hdi, hsi'.trans hsi⟩, (length_clearStamps _).trans hlen, hwr.2.1, hd _ _ _ hwr.1⟩
    · simp only [OldMem, NumCells]
      rw [← h14, ← hsp, h16]
      refine Satisfies.mono (Entails.of_eq ?_) hm
      ac_rfl

set_option maxHeartbeats 4000000 in
theorem o_have {Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop} {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_old k) (x : OArgs) (o : BitVec 32) (R : SepProp) (ra : Int64) (t : MachineData)
    (hacc : oldC.acc x t.noMem) (hstk : StackOK 16 t) (gen : BitVec 32) (ws : List (BitVec 64)) :
    (ocuts Ok x o R ra t).Region (Pin.OutcomePin (oldP Ok) 16 (x, o) R ra t) (.have' gen ws) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h14, h15⟩, hdf, hdi, hsi⟩, hl, hsl, hmo⟩ := hpre
  obtain ⟨hwS, -⟩ := id hacc
  obtain ⟨hsr, -⟩ := id hstk
  rw [← hsp] at hsr
  replace hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwS
  simp only [OldMem, NumCells]
  rw [← h14, ← hsp]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨by rw [← hsp]; rfl, hdf, ⟨hbx, hbp, h12, h14, h15⟩, ?_⟩⟩
  refine Pin.sysv_pin_mem (by decide) (Satisfies.mono ?_ hm)
  show _ ⊢ _ ∗ _ ∗ ((∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), _) ∗ R)
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_right gen (Entails.sepExists_right ws ?_)
  rw [pure_sepConj_of_true ⟨rfl, hdi, hsi, hl, hsl, hmo⟩]
  simp only [OldMem, NumCells, MachineData.noMem]
  rw [← h14, ← hsp, show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 16#64 from rfl]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (pointsTo64_memRegion s.regs.rsp.toBitVec ra.toBitVec))
  ac_rfl

theorem oldP_meets {Ok : OArgs → BitVec 32 → List (BitVec 64) → Prop} (hd : OkDead Ok) {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_old k)
    (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) : Pin.MeetsPin (oldP Ok) 16 (Kraken.Labels.label! "inst_rev_n_old") := by
  rintro ⟨x, o⟩ R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ocuts Ok x o R ra t).runs_label (fun
    | .entry => o_entry hk x o R ra t hdf
    | .key => o_key hd hk x o R ra t hargs hacc
    | .wrap => o_wrap hd hk hw x o R ra t hargs hacc hal hstk
    | .have' g ws => o_have hk x o R ra t hacc hstk g ws) .entry rfl rfl hmem

/-- **`inst_rev_n_old` meets its contract** at any word, when `walk_wrap` meets its own. -/
theorem oldW_meets {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_old k) (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    Pin.MeetsPin oldW 16 (Kraken.Labels.label! "inst_rev_n_old") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hlen, hwb, hsl, hold, -⟩ := id hargs
  exact oldP_meets (Ok := fun x gen ws => MemoInv Rest.none x.args x.n x.st gen ws) (fun _ _ _ h => h _ 0 (by decide)) hk hw x R ra t hcall ⟨hlen, hwb, hsl, hold⟩ hacc hstk

/-- **`inst_rev_n_old` meets its contract**, when `walk_wrap` meets its own. -/
theorem old_meets {k : Nat} (hk : XInfixAt WnCode.code_inst_rev_n_old k) (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    Pin.MeetsPin oldC 16 (Kraken.Labels.label! "inst_rev_n_old") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hlen, hwb, hsl, hN, -, hold, hbpL⟩ := id hargs
  have hnum := hN.num
  have hole := hN.old
  exact oldW_meets hk hw (x, numW x.nst.old) R ra t hcall ⟨hlen, hwb, hsl, fun h => hold (numW_inj (by lia) hnum h), hbpL⟩ hacc hstk

end ConLecheX86.F2.Prove.Walk.Wn
