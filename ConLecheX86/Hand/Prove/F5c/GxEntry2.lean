import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.Hand.Lx.Image
import ConLecheX86.F2.Prove.F5c.ILPGoEntry
import ConLecheX86.F2.Prove.F5c.ILPTopIdl
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc StackCells StackFit WalkCells u32Of)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 any_frame)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Probe

open ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx
open ConLecheX86.Hand.Prove.F5c.GxFacts

variable [XHost]

/-! ## Loads of a 16-byte slot -/

omit [XHost] in
/-- The 8-byte load of TAG of slot `j` of the table. -/
theorem rdTag {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W64 (lxTag ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W64) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show 16 * j / 8 = 2 * j + 0 by omega, show 8 * (16 * j % 8) = 0 by omega, BitVec.ushiftRight_zero] at hr
  exact hr

omit [XHost] in
/-- The 4-byte load of KS of slot `j` of the table. -/
theorem rdKS {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j + 8) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (lxKS ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W32) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show (16 * j + 8) / 8 = 2 * j + 1 by omega, show 8 * ((16 * j + 8) % 8) = 0 by omega,
    BitVec.ushiftRight_zero] at hr
  exact hr

omit [XHost] in
/-- The 4-byte load of R of slot `j` of the table. -/
theorem rdR {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j + 12) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (lxR ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W32) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show (16 * j + 12) / 8 = 2 * j + 1 by omega, show 8 * ((16 * j + 12) % 8) = 32 by omega] at hr
  exact hr

/-! ## The slot of the walk's key -/

omit [XHost] in
theorem ofNat_rdi (t : MachineData) : BitVec.ofNat 64 (hOf t) = t.regs.rdi.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (BitVec.isLt _)

omit [XHost] in
/-- The probe's key word is the model's (`keyW us n XOR h`). -/
theorem keyOf_eq {V : Tables2} (x : GXArgs V) (t : MachineData) (h12 : t.regs.r12.toBitVec = keyW x.us x.n) :
    keyOf t = keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t) := by
  rw [ofNat_rdi, keyOf, h12]

omit [XHost] in
/-- The probe's slot is the model's (`slOf`). -/
theorem slot_key {V : Tables2} (x : GXArgs V) (t : MachineData) (h12 : t.regs.r12.toBitVec = keyW x.us x.n) :
    slotX (keyOf t) = slOf x.key (hOf t) := by
  rw [keyOf_eq x t h12]; rfl

omit [XHost] in
theorem lxOff_eq {V : Tables2} (x : GXArgs V) (key : BitVec 64) :
    lxOff x key = BitVec.ofNat 64 (16 * slotX key) := rfl

omit [XHost] in
theorem lpMem_eqX {V : Tables2} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (gen : BitVec 32) (ws : List (BitVec 64)) :
    LPMem x B S r img vi gen ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗
      WalkCells S gen x.wbase ws ∗ StackCells x.lo r) := rfl

omit [XHost] in
/-- A probe hit is the walk's answer, the state unchanged. -/
theorem gxGo_hit {sl : Handle → Nat} {k : LxKey} {ks us : List Handle} {h r : Handle} {s : ILPX}
    (hh : lxHit sl k s.lx h = some r) : gxGo sl k ks us h s = some (r, s) := by
  rw [gxGo, hh]

end ConLecheX86.Hand.Prove.F5c.ILPX.Probe

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx ConLecheX86.Hand.Prove.F5c.GxFacts
open ConLecheX86.Hand.Prove.F5c.ILPX.Probe

variable [XHost]

/-- The one cut of `inst_lparams_ask`. -/
def askCuts (V : Tables2) (N : Nat) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "inst_lparams_ask"
  pre _ := fun s => s = t ∧ Facts V N x t
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((askCbX V N).pre x t.noMem ∗ R))
  meas _ := fun _ => 0

/-- An outcome of the walk from the state at the tail jump is an outcome of the question. (Over the two words as variables: so the two states are never compared by their values.) -/
theorem out_ask {V : Tables2} {N : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {s : MachineData} {C D : BitVec 64} {f : StatusFlags} {dm : DataMem} {st : MachineState} (h : (goCbX V N).Outcome 0 x R ra { regs := { s.regs with rcx := ⟨C⟩, rdx := ⟨D⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } st) : (askCbX V N).Outcome 0 x R ra s st := h

theorem acc_gx {V : Tables2} {N : Nat} {x : GXArgs V} {s : MachineData} {C D : BitVec 64} {f : StatusFlags} {dm : DataMem} (h : (askCbX V N).acc x s) : (goCbX V N).acc x ({ regs := { s.regs with rcx := ⟨C⟩, rdx := ⟨D⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } : MachineData).noMem := h

theorem args_gx {V : Tables2} {N : Nat} {x : GXArgs V} {s : MachineData} {C D : BitVec 64} {f : StatusFlags} {dm : DataMem} (h : (ilpAskC V).args x s ∧ s.regs.rsp.toBitVec.toNat < x.lo.toNat + N) (hD : D = keyW x.us x.n ^^^ s.regs.rdi.toBitVec)
    (hC : C = BitVec.ofNat 64 (16 * slOf x.key s.regs.rdi.toBitVec.toNat)) (hmiss : hitX x s = none) :
    (goCbX V N).args x ({ regs := { s.regs with rcx := ⟨C⟩, rdx := ⟨D⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } : MachineData).noMem := ⟨⟨h.1, hD, hC, hmiss⟩, h.2⟩

theorem call_gx {V : Tables2} {N : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {s : MachineData} {C D : BitVec 64} {f : StatusFlags} {dm : DataMem} (hal : Kraken.X64.Stack.EntryAligned s) (hdf : s.df = false)
    (hm : dm ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((LxTCells s.regs.r14.toBitVec x.lxb x.tws ∗
      LPMem x.toLPArgs s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec x.img x.vi x.gen x.ws) ∗ R)) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies ((goCbX V N).pre x ({ regs := { s.regs with rcx := ⟨C⟩, rdx := ⟨D⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } : MachineData).noMem ∗ R)) ra { regs := { s.regs with rcx := ⟨C⟩, rdx := ⟨D⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := by
  refine ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf (by decide) ?_
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  exact hm

/-- **Behind a miss: the walk.** The state at the tail jump has `rdx` = the key word and `rcx` = the slot's offset, and else what the entry had. -/
theorem ask_tail {V : Tables2} {N : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {s : MachineData} {C D : BitVec 64} {f : StatusFlags} {dm : DataMem} {T : MachineState → Prop} (hgo : (goCbX V N).Meets 0 (Kraken.Labels.label! "inst_lparams_gx"))
    (hF : Facts V N x s) (hD : D = keyOf s) (hC : C = lxOff x (keyOf s)) (hmiss : hitX x s = none)
    (hm : dm ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((LxTCells s.regs.r14.toBitVec x.lxb x.tws ∗
      LPMem x.toLPArgs s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec x.img x.vi x.gen x.ws) ∗ R)) :
    Runs (Kraken.Labels.label! "inst_lparams_gx") { regs := { s.regs with rcx := ⟨C⟩, rdx := ⟨D⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } (fun st => (askCbX V N).Outcome 0 x R ra s st ∨ T st) := by
  obtain ⟨hdf0, hargs, hacc, hal⟩ := hF
  have hr12 : s.regs.r12.toBitVec = keyW x.us x.n := hargs.1.2.2.2.2.2.2.2.1
  have hstk0 : StackOK 0 s := StackArea.guard hacc.1.2.2.2.2 (slack := 0) (by have := hacc.1.2.2.2.2.1; omega)
  exact hgo.use (call_gx (C := C) (D := D) (f := f) hal hdf0 hm) (args_gx (C := C) (D := D) (f := f) (dm := dm) hargs (by rw [hD, keyOf, hr12]) (by rw [hC, lxOff_eq, slot_key x s hr12]) hmiss) (acc_gx (C := C) (D := D) (f := f) (dm := dm) hacc) hstk0
    (fun st hst => Eventually.done _ (Or.inl (out_ask hst)))

set_option maxHeartbeats 4000000 in
/-- **The question**: the probe's slot, its two tests; each outcome is the model's (`lxHit`); behind a miss the walk
answers, at the same stack pointer. -/
theorem r_ask {V : Tables2} {N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hgo : (goCbX V N).Meets 0 (Kraken.Labels.label! "inst_lparams_gx")) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (askCuts V N x R ra t).Region ((askCbX V N).Outcome 0 x R ra t) () := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf0, ⟨⟨hpre, hpairs, hsh, hdec, hlxb, hrbx, hrbp, hr12, hrdi, hE, hlp, hfit⟩, hNb⟩,
    ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hlen, hwb, hsl⟩ := id hpre
  obtain ⟨hxb, hksq, hvsq, hvl, hpok, hpa1, hrec, hrecN, hus0, hus, hn1, hn32⟩ := id hpairs
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hstk0 : StackOK 0 s := StackArea.guard harea (slack := 0) (by have := harea.1; omega)
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard harea (slack := 0) (by have := harea.1; omega)).1
    rwa [BitVec.sub_zero] at this
  rw [askCbX_pre, lpMem_eqX]
  simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
    LimitCell, oLxBase]
  have hlxb' : x.lxb.toNat + 8 * 4194304 ≤ 2 ^ 64 := hlxb
  have hlxl : x.tws.length = 2097152 := hsh.1
  have hrbxA : s.regs.rbx.toBitVec = poolBase x.lxb + BitVec.ofNat 64 (4 * x.pa) := by
    rw [hrbx, hksq, hxb]; rfl
  have hpa32 : 4 * x.pa < 2 ^ 32 := by
    obtain ⟨h0, -, hb, -⟩ := hrec
    rcases hpok.2.1 with hz | ⟨-, hle, -⟩
    · rw [hz] at hb; simp only [poolRec0] at h0; omega
    · simp only [poolLimit] at hle; omega
  have hh32 : hOf s < 2 ^ 32 := hrdi
  have hoff : BitVec.setWidth 64 (BitVec.setWidth 32 (((s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec) * LHK) >>> 20) &&&
      16777200#32) = BitVec.ofNat 64 (16 * slotX (keyOf s)) := lx_off _
  have hj20 : slotX (keyOf s) < 2 ^ 20 := lxSlot_lt _
  have hslot : slotX (keyOf s) = slOf x.key (hOf s) := slot_key x s hr12
  have hkey : keyOf s = keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf s) := keyOf_eq x s hr12
  have hAx : BitVec.ofNat 64 (16 * slotX (keyOf s)) = lxOff x (keyOf s) := rfl
  xstep 6
  rw [hoff]
  obtain ⟨j, hj⟩ : ∃ j, slotX (keyOf s) = j := ⟨_, rfl⟩
  rw [hj] at hAx hj20 hslot ⊢
  have hea0 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989888#64 - x.lxb).toNat = 16 * j := lx_ea0 hlxacc.2.2 hj20
  have hea8 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989896#64 - x.lxb).toNat = 16 * j + 8 := lx_ea8 hlxacc.2.2 hj20
  have hea12 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989900#64 - x.lxb).toNat = 16 * j + 12 := lx_ea12 hlxacc.2.2 hj20
  obtain ⟨o, ho⟩ : ∃ o, BitVec.ofNat 64 (16 * j) = o := ⟨_, rfl⟩
  rw [ho] at hAx hea0 hea8 hea12 ⊢
  have hok0 : RdOK (s.regs.r14.toBitVec + o + 301989888#64) 8 := RdOK.within_wr hlxacc.1 (by rw [hea0]; simp only [lxWordsN]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989888#64) (w := .W64) (v := lxTag x.tws j)
    (rdTag (F := ?_) (by xent) hea0 (by omega)) (fun hrdT => ?_)
  xstep 2
  all_goals clear hrdT hok0 hea0
  ·
    have hb := ‹(lxTag x.tws j == s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec) = false›
    have hne : lxTag x.tws j ≠ keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf s) := by
      rw [← hkey]; exact beq_eq_false_iff_ne.mp hb
    have hmiss : hitX x s = none :=
      lxHit_none_of_ne (k := x.key) hslot.symm hh32 hus hn32 hsh hj20 (Or.inl hne)
    refine exit_runs (fun m hm2 => ask_tail hgo hF rfl (hAx ▸ rfl) hmiss ?_)
    rw [lpMem_eqX]
    simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
      LimitCell, oLxBase]
    xsep hm2
  · have hok8 : RdOK (s.regs.r14.toBitVec + o + 301989896#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea8]; simp only [lxWordsN]; omega)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989896#64) (w := .W32) (v := lxKS x.tws j)
      (rdKS (F := ?_) (by xent) hea8 (by omega)) (fun hrdK => ?_)
    xstep 2
    all_goals clear hrdK hok8 hea8
    ·
      have hT : lxTag x.tws j = s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec := by assumption
      have hb := ‹(lxKS x.tws j == BitVec.setWidth 32 s.regs.rbx.toBitVec) = false›
      have hne : lxKS x.tws j ≠ (poolBase x.lxb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 := by
        rw [← hrbxA]; exact beq_eq_false_iff_ne.mp hb
      have hmiss : hitX x s = none :=
        lxHit_none_of_ne (k := x.key) hslot.symm hh32 hus hn32 hsh hj20 (Or.inr (by rw [hxb]; exact hne))
      refine exit_runs (fun m hm2 => ask_tail hgo hF rfl (hAx ▸ rfl) hmiss ?_)
      rw [lpMem_eqX]
      simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
        LimitCell, oLxBase]
      xsep hm2
    · have hok12 : RdOK (s.regs.r14.toBitVec + o + 301989900#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea12]; simp only [lxWordsN]; omega)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989900#64) (w := .W32) (v := lxR x.tws j)
        (rdR (F := ?_) (by xent) hea12 (by omega)) (fun hrdR => ?_)
      xstep 1
      clear hrdR hok12 hea12
      xrun hk
      have hT : lxTag x.tws j = s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec := by assumption
      have hKS : lxKS x.tws j = BitVec.setWidth 32 s.regs.rbx.toBitVec := by assumption
      have hT' : lxTag x.tws j = keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf s) := hT.trans hkey
      have hKS' : lxKS x.tws j = (poolBase x.lxb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 := by
        rw [hKS, hrbxA]
      have hrec1 : u32Of x.L.xws (x.pa - 1) = x.n := by
        have e := hrecN
        simp only [recN] at e
        rwa [show 4 * (x.pa - 1) / 4 = x.pa - 1 by omega] at e
      have hnz : lxKS x.tws j ≠ 0#32 := by
        have e := hrec.2.2.2
        rw [hxb, show 4 * (x.pa - 1) + 4 = 4 * x.pa by omega] at e
        rw [hKS']; exact e
      have hh : lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) (hOf s) = some (lxR x.tws j).toNat :=
        lxHit_of_match (k := x.key) hslot.symm hh32 hus hn32 hpa32 rfl hrec1 hT' (by rw [hxb]; exact hKS') hnz
      xend
      refine go_ret (N := N) x.st x.img x.vi x.tws rfl hdf0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Kept.intro
        ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hsh, hdec⟩ ?_
      · rw [ConLecheX86.F2.Prove.F5c.ILPGo.Entry.toNat_setWidth32]; exact gxGo_hit hh
      · rw [lpMem_eqX]
        simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
          LimitCell, oLxBase]
        xsep hm

/-- **The question at every bound**, when the walk meets its contract at that bound. -/
theorem askCbX_meets {V : Tables2} {N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hgo : (goCbX V N).Meets 0 (Kraken.Labels.label! "inst_lparams_gx")) : (askCbX V N).Meets 0 (Kraken.Labels.label! "inst_lparams_ask") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (askCuts V N x R ra t).runs_label (post := (askCbX V N).Outcome 0 x R ra t) (fun _ => r_ask hk hgo x R ra t) () rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

/-- What the walk's entry knows, from its contract's arguments. -/
theorem entry_facts {V : Tables2} {N : Nat} {x : GXArgs V} {t : MachineData} (hdf : t.df = false) (hargs : (goCbX V N).args x t) (hacc : (goCbX V N).acc x t)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    Facts V N x t ∧ t.regs.rdx.toBitVec = keyOf t ∧ t.regs.rcx.toBitVec = lxOff x (keyOf t) ∧ hitX x t = none := by
  obtain ⟨⟨ha, hdx, hcx, hh⟩, hb⟩ := hargs
  have hr12 : t.regs.r12.toBitVec = keyW x.us x.n := ha.2.2.2.2.2.2.2.1
  exact ⟨⟨hdf, ⟨ha, hb⟩, hacc, hal⟩, by rw [hdx, keyOf, hr12], by rw [hcx, lxOff_eq, slot_key x t hr12], hh⟩

end ConLecheX86.Hand.Prove.F5c.ILPX
