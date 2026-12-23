import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.Hand.Lx.Image
import ConLecheX86.F2.Prove.F5c.ILPGoEntry
import ConLecheX86.F2.Prove.F5c.ILPTopIdl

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
/-- The 8-byte load of TAG (`0(%rcx)`) of slot `j` of the table. -/
theorem rdTag {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W64 (lxTag ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W64) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show 16 * j / 8 = 2 * j + 0 by omega, show 8 * (16 * j % 8) = 0 by omega, BitVec.ushiftRight_zero] at hr
  exact hr

omit [XHost] in
/-- The 4-byte load of KS (`8(%rcx)`) of slot `j` of the table. -/
theorem rdKS {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : (ea - a).toNat = 16 * j + 8) (hj : 2 * j + 1 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (lxKS ws j) := by
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W32) h hea (by simp only [Width.bytes]; omega) (by omega)
  rw [show (16 * j + 8) / 8 = 2 * j + 1 by omega, show 8 * ((16 * j + 8) % 8) = 0 by omega,
    BitVec.ushiftRight_zero] at hr
  exact hr

omit [XHost] in
/-- The 4-byte load of R (`12(%rcx)`) of slot `j` of the table. -/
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
theorem lxAddr_eq {V : Tables2} (x : GXArgs V) (key : BitVec 64) :
    lxAddr x key = x.lxb + BitVec.ofNat 64 (16 * slotX key) := rfl

omit [XHost] in
theorem lscells_ofArgsX {V : Tables2} (x : GXArgs V) (t : MachineData) :
    LSCells x t (LS.ofArgs x) = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
      WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb x.tws) := rfl

omit [XHost] in
theorem lpMem_eqX {V : Tables2} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (gen : BitVec 32) (ws : List (BitVec 64)) :
    LPMem x B S r img vi gen ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗
      WalkCells S gen x.wbase ws ∗ StackCells x.lo r) := rfl

omit [XHost] in
/-- **The memory of the cut `miss`** from the entry's memory (the table's cells beside the walk's): the 56 bytes
below the return cell opened as seven words. -/
theorem open_frame7X {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {m : Mem 64}
    (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LxTCells t.regs.r14.toBitVec x.lxb x.tws ∗
        LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws) ∗ R)) :
    ∃ a1 a2 a3 w3 w2 w1 w0, m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Frame7 t a1 a2 a3 w3 w2 w1 w0 ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗ (LSCells x t (LS.ofArgs x) ∗ R) := by
  have e1 : t.regs.rsp.toBitVec - 56#64 + 8#64 = t.regs.rsp.toBitVec - 48#64 := by bv_omega
  have e2 : t.regs.rsp.toBitVec - 48#64 + 8#64 = t.regs.rsp.toBitVec - 40#64 := by bv_omega
  have e3 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by bv_omega
  have e4 : t.regs.rsp.toBitVec - 32#64 + 8#64 = t.regs.rsp.toBitVec - 24#64 := by bv_omega
  have e5 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have e6 : t.regs.rsp.toBitVec - 16#64 + 8#64 = t.regs.rsp.toBitVec - 8#64 := by bv_omega
  rw [lpMem_eqX, ConLecheX86.Prove.F5c.ILPGo.stackCells_below (n := 56) h56,
    ConLecheX86.F2.Prove.F5c.ILPGo.Entry.split8 e1 (k := 48) rfl (by decide),
    ConLecheX86.F2.Prove.F5c.ILPGo.Entry.split8 e2 (k := 40) rfl (by decide),
    ConLecheX86.F2.Prove.F5c.ILPGo.Entry.split8 e3 (k := 32) rfl (by decide),
    ConLecheX86.F2.Prove.F5c.ILPGo.Entry.split8 e4 (k := 24) rfl (by decide),
    ConLecheX86.F2.Prove.F5c.ILPGo.Entry.split8 e5 (k := 16) rfl (by decide),
    ConLecheX86.F2.Prove.F5c.ILPGo.Entry.split8 e6 (k := 8) rfl (by decide)] at hm
  simp only [memRegion_eight, sepConj_sepExists, sepExists_sepConj] at hm
  obtain ⟨a1, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨a2, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨a3, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨w3, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨w2, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨w1, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨w0, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  refine ⟨a1, a2, a3, w3, w2, w1, w0, ?_⟩
  rw [ConLecheX86.F2.Prove.F5c.ILPGo.Entry.frame7_eq, lscells_ofArgsX]
  xsep hm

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

set_option maxHeartbeats 4000000 in
/-- **The region of the entry**: the guard, the probe's slot, its two tests; each outcome is the model's
(`lxHit`). -/
theorem r_entry {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (_H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf0, ⟨⟨hpre, hpairs, hsh, hdec, hlxb, hrbx, hrbp, hr12, hrdi, hE, hlp, hfit⟩, hNb⟩,
    ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hlen, hwb, hsl⟩ := id hpre
  obtain ⟨hxb, hksq, hvsq, hvl, hpok, hpa1, hrec, hrecN, hus0, hus, hn1, hn32⟩ := id hpairs
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard harea (slack := 0) (by have := harea.1; omega)).1
    rwa [BitVec.sub_zero] at this
  rw [goCbX_pre, lpMem_eqX]
  simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
    LimitCell, oLxBase]
  xrun hk
  ·
    xend
    rw [← sepConj_assoc] at hm
    exact go_exh GiveUp.exhausted rfl rfl hdf0 Kept.intro (any_frame hm)
  · have hg := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.ult_eq (by assumption : s.regs.rsp.toBitVec.ult x.lim = false)
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hg
    have h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by
      have := hfit.1; rw [ConLecheX86.F2.Prove.F5c.ILPGo.Entry.cStackSlack_def] at this; omega
    have hlxb' : x.lxb.toNat + 8 * 4194304 ≤ 2 ^ 64 := hlxb
    have hlxl : x.tws.length = 2097152 := hsh.1
    have hA : x.lxb + ((11400714819323198485#64 * (s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec)) >>> 32 &&&
        16777200#64) = x.lxb + BitVec.ofNat 64 (16 * slotX (keyOf s)) := by
      rw [BitVec.add_comm]; exact lx_addr x.lxb _
    have hj20 : slotX (keyOf s) < 2 ^ 20 := lxSlot_lt _
    have hslot : slotX (keyOf s) = slOf x.key (hOf s) := slot_key x s hr12
    have hkey : keyOf s = keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf s) := keyOf_eq x s hr12
    generalize hAg : x.lxb + ((11400714819323198485#64 * (s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec)) >>> 32 &&&
        16777200#64) = Ag at hA ⊢
    have hAx : Ag = lxAddr x (keyOf s) := by rw [lxAddr_eq]; exact hA
    generalize hj : slotX (keyOf s) = j at hA hj20 hslot
    have hea0 : (Ag - x.lxb).toNat = 16 * j := by
      rw [hA]; have := x.lxb.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hok0 : RdOK Ag 8 := RdOK.within_wr hlxacc.1 (by rw [hea0]; simp only [lxWordsN]; omega)
    have hea8 : (Ag + 8#64 - x.lxb).toNat = 16 * j + 8 := by
      rw [hA]; have := x.lxb.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hok8 : RdOK (Ag + 8#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea8]; simp only [lxWordsN]; omega)
    have hea12 : (Ag + 12#64 - x.lxb).toNat = 16 * j + 12 := by
      rw [hA]; have := x.lxb.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hok12 : RdOK (Ag + 12#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea12]; simp only [lxWordsN]; omega)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := Ag) (w := .W64) (v := lxTag x.tws j)
      (rdTag (F := ?_) (by xent) hea0 (by omega)) (fun hrdT => ?_)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := Ag + 8#64) (w := .W32) (v := lxKS x.tws j)
      (rdKS (F := ?_) (by xent) hea8 (by omega)) (fun hrdK => ?_)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := Ag + 12#64) (w := .W32) (v := lxR x.tws j)
      (rdR (F := ?_) (by xent) hea12 (by omega)) (fun hrdR => ?_)
    have hrbxA : s.regs.rbx.toBitVec = poolBase x.lxb + BitVec.ofNat 64 (4 * x.pa) := by
      rw [hrbx, hksq, hxb]; rfl
    have hpa32 : 4 * x.pa < 2 ^ 32 := by
      obtain ⟨h0, -, hb, -⟩ := hrec
      rcases hpok.2.1 with hz | ⟨-, hle, -⟩
      · rw [hz] at hb; simp only [poolRec0] at h0; omega
      · simp only [poolBytes] at hle; omega
    have hh32 : hOf s < 2 ^ 32 := hrdi
    xrun hk
    ·
      have hb := ‹(lxTag x.tws j == s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec) = false›
      have hne : lxTag x.tws j ≠ keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf s) := by
        rw [← hkey]; exact beq_eq_false_iff_ne.mp hb
      have hmiss : hitX x s = none :=
        lxHit_none_of_ne (k := x.key) hslot.symm hh32 hus hn32 hsh hj20 (Or.inl hne)
      refine ConLecheX86.F2.Prove.F5c.ILPGo.Entry.exitS_pick (fun m1 hm1' => ?_)
      have hm2 : m1 ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((LxTCells s.regs.r14.toBitVec x.lxb x.tws ∗
          LPMem x.toLPArgs s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec x.img x.vi x.gen x.ws) ∗
          R) := by
        rw [lpMem_eqX]
        simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
          LimitCell, oLxBase]
        xsep hm1'
      obtain ⟨a1, a2, a3, w3, w2, w1, w0, hm3⟩ := open_frame7X (ra := ra) (R := R) h56 hm2
      xcutK (.miss a1 a2 a3 w3 w2 w1 w0)
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Kept.intro, hF, hg⟩, ?_, ?_, ?_, ?_, hmiss⟩
        all_goals (try xnormt)
        all_goals first | exact hAx | exact hdf0 | exact (BitVec.sub_zero _).symm | rfl
      · subst hm; exact hm3
      · decide
    ·
      have hT : lxTag x.tws j = s.regs.r12.toBitVec ^^^ s.regs.rdi.toBitVec := by assumption
      have hb := ‹(lxKS x.tws j == BitVec.setWidth 32 s.regs.rbx.toBitVec) = false›
      have hne : lxKS x.tws j ≠ (poolBase x.lxb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 := by
        rw [← hrbxA]; exact beq_eq_false_iff_ne.mp hb
      have hmiss : hitX x s = none :=
        lxHit_none_of_ne (k := x.key) hslot.symm hh32 hus hn32 hsh hj20 (Or.inr (by rw [hxb]; exact hne))
      refine ConLecheX86.F2.Prove.F5c.ILPGo.Entry.exitS_pick (fun m1 hm1' => ?_)
      have hm2 : m1 ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((LxTCells s.regs.r14.toBitVec x.lxb x.tws ∗
          LPMem x.toLPArgs s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec x.img x.vi x.gen x.ws) ∗
          R) := by
        rw [lpMem_eqX]
        simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
          LimitCell, oLxBase]
        xsep hm1'
      obtain ⟨a1, a2, a3, w3, w2, w1, w0, hm3⟩ := open_frame7X (ra := ra) (R := R) h56 hm2
      xcutK (.miss a1 a2 a3 w3 w2 w1 w0)
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Kept.intro, hF, hg⟩, ?_, ?_, ?_, ?_, hmiss⟩
        all_goals (try xnormt)
        all_goals first | exact hAx | exact hdf0 | exact (BitVec.sub_zero _).symm | rfl
      · subst hm; exact hm3
      · decide
    ·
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
      refine go_ret x.st x.img x.vi x.tws rfl hdf0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Kept.intro
        ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hsh, hdec⟩ ?_
      · rw [ConLecheX86.F2.Prove.F5c.ILPGo.Entry.toNat_setWidth32]; exact gxGo_hit hh
      · rw [lpMem_eqX]
        simp only [LxTCells, TblCells, LPLists.cells, hksq, hvsq, ConLecheX86.Prove.F5c.ULoc.cells, sepConj_emp,
          LimitCell, oLxBase]
        xsep hm

end ConLecheX86.Hand.Prove.F5c.ILPX
