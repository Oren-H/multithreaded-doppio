import ConLecheX86.F2.Prove.Walk.LrLcFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.Prove.F5c (LvOK u32Of StackCells StackFit)
open ConLecheX86.Hand.Lx
open ConLecheX86.Hand.Prove.F5c.GxFacts
open ConLecheX86.Hand.Prove.F5c.ILPX.Probe (rdTag rdKS rdR gxGo_hit)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost] {V : Tables2} {p : PinP}

set_option maxHeartbeats 4000000 in
theorem r_lc_entry {dm dd k : Nat} (hk : XInfixAt LrCode.code_inst_lr_lc k) {x : LrArgs V (lvSide p)} (R : SepProp) (ra : Int64) (t : MachineData)
    (G : LcG dm dd x t) {pb : BitVec 64} {tws pws : List (BitVec 64)} (hpb : poolBase p.lxb = pb) (htws : tblWs (LSt.init x).lxw = tws)
    (hpws : poolWs (LSt.init x).lxw = pws) :
    (lcCuts dm dd x R ra t pb tws pws).Region (PostLc V p dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hrsp, hrdi, hrbx, hrbp, hr12, hr13, hr14, hr15, hdf⟩ := hpre
  have hside := G.side
  obtain ⟨hP, hh32, hE, hlp, -, -, -⟩ := id G.args
  obtain ⟨hsa, hva, -, -, hlxa, hpin, henv⟩ := id G.acc
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hr14]; exact hsa.1
  have h12 : s.regs.r12.toBitVec = p.pin := by rw [hr12]; exact hP.r12
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hrsp]
    have := (StackArea.guard G.area (slack := 0) (by have := G.area.1; omega)).1
    rwa [BitVec.sub_zero] at this
  have hp0 : RdOK s.regs.r12.toBitVec 8 := by rw [h12]; exact hpin.within (by simp)
  have hp16 : RdOK (s.regs.r12.toBitVec + 16#64) 8 := by rw [h12]; exact hpin.within (by bv_omega)
  simp only [lcAt, lcMem]
  rw [← hr14, ← hr15, ← h12, ← hrsp]
  xrun hk
  ·
    have hw0 : p.w0 = 0#64 := by assumption
    xcut .new
    · refine ⟨⟨hrsp, hrdi, hrbx, hrbp, hr12, hr13, hr14, hr15, hdf⟩, ?_⟩
      cases hp : p.pooled with
      | false => rfl
      | true => exact absurd hw0 (w0_zero_iff hside.pin hp)
    · simp only [lcAt, lcMem]
      rw [← hr14, ← hr15, ← h12, ← hrsp]
      xsep hm
  · have hw0 : p.w0 ≠ 0#64 := by
      have h := ‹(p.w0 == 0#64) = false›
      exact beq_eq_false_iff_ne.mp h
    have hp : p.pooled = true := by
      cases hp : p.pooled with
      | true => rfl
      | false => exact absurd (by unfold PinP.w0; rw [hp]; rfl) hw0
    have hInC : InC t s := ⟨hrsp, hrdi, hrbx, hrbp, hr12, hr13, hr14, hr15, hdf⟩
    obtain ⟨-, hpairs, hsh, hent, hkey, hpl, hpool, hfit⟩ := gxA_ok G hp hpb htws hpws
    obtain ⟨-, -, -, -, -, -, hrec, hrecN, -, hus, -, hn32⟩ := id hpairs
    obtain ⟨-, -, hpa32⟩ := hside.pa hp
    have hlxl : tws.length = 2097152 := hsh.1
    have hlxb' : p.lxb.toNat + 8 * 4194304 ≤ 2 ^ 64 := hside.fix.lxb
    have hrdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 t.regs.rdi.toBitVec.toNat := by rw [hrdi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hA : p.lxb + ((11400714819323198485#64 * (keyW p.usn p.ks.length ^^^ s.regs.rdi.toBitVec)) >>> 32 &&& 16777200#64) =
        p.lxb + BitVec.ofNat 64 (16 * slOf (keyAt pws p.usn p.ks.length p.pa) t.regs.rdi.toBitVec.toNat) := by
      rw [BitVec.add_comm, hrdi']; exact lx_addr p.lxb _
    have hj20 : slOf (keyAt pws p.usn p.ks.length p.pa) t.regs.rdi.toBitVec.toNat < 2 ^ 20 := lxSlot_lt _
    have hw : p.w0 = pb + BitVec.ofNat 64 (4 * p.pa) := by unfold PinP.w0; rw [ite_eq_left hp, hpb]
    generalize hAg : p.lxb + ((11400714819323198485#64 * (keyW p.usn p.ks.length ^^^ s.regs.rdi.toBitVec)) >>> 32 &&& 16777200#64) = Ag at hA ⊢
    generalize hj : slOf (keyAt pws p.usn p.ks.length p.pa) t.regs.rdi.toBitVec.toNat = j at hA hj20
    have hea0 : (Ag - p.lxb).toNat = 16 * j := by
      rw [hA]; have := p.lxb.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hok0 : RdOK Ag 8 := RdOK.within_wr hlxa.1 (by rw [hea0]; simp only [lxWordsN]; omega)
    have hea8 : (Ag + 8#64 - p.lxb).toNat = 16 * j + 8 := by
      rw [hA]; have := p.lxb.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hok8 : RdOK (Ag + 8#64) 4 := RdOK.within_wr hlxa.1 (by rw [hea8]; simp only [lxWordsN]; omega)
    have hea12 : (Ag + 12#64 - p.lxb).toNat = 16 * j + 12 := by
      rw [hA]; have := p.lxb.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hok12 : RdOK (Ag + 12#64) 4 := RdOK.within_wr hlxa.1 (by rw [hea12]; simp only [lxWordsN]; omega)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := Ag) (w := .W64) (v := lxTag tws j)
      (rdTag (F := ?_) (by xent) hea0 (by omega)) (fun hrdT => ?_)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := Ag + 8#64) (w := .W32) (v := lxKS tws j)
      (rdKS (F := ?_) (by xent) hea8 (by omega)) (fun hrdK => ?_)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := Ag + 12#64) (w := .W32) (v := lxR tws j)
      (rdR (F := ?_) (by xent) hea12 (by omega)) (fun hrdR => ?_)
    xrun hk
    ·
      xcut .gx
      · exact ⟨hInC, hp⟩
      · simp only [lcAt, lcMem]
        rw [← hr14, ← hr15, ← h12, ← hrsp]
        xsep hm
    ·
      xcut .gx
      · exact ⟨hInC, hp⟩
      · simp only [lcAt, lcMem]
        rw [← hr14, ← hr15, ← h12, ← hrsp]
        xsep hm
    ·
      have hT : lxTag tws j = keyW p.usn p.ks.length ^^^ s.regs.rdi.toBitVec := by assumption
      have hKS : lxKS tws j = BitVec.setWidth 32 p.w0 := by assumption
      rw [hrdi'] at hT
      rw [hw] at hKS
      have hrec1 : u32Of pws (p.pa - 1) = p.ks.length := by
        have e : recN pws (4 * (p.pa - 1)) = p.ks.length := hrecN
        simp only [recN] at e
        rwa [show 4 * (p.pa - 1) / 4 = p.pa - 1 by omega] at e
      have hnz : lxKS tws j ≠ 0#32 := by
        have h1 : 1 ≤ p.pa := (hside.pa hp).1
        have e := hrec.2.2.2
        change (pb + BitVec.ofNat 64 (4 * (p.pa - 1) + 4)).setWidth 32 ≠ 0#32 at e
        rw [show 4 * (p.pa - 1) + 4 = 4 * p.pa by omega] at e
        rw [hKS]; exact e
      have hh : lxHit (slOf (keyAt pws p.usn p.ks.length p.pa)) (keyAt pws p.usn p.ks.length p.pa) (lxImg pb tws pws) t.regs.rdi.toBitVec.toNat =
          some (lxR tws j).toNat :=
        lxHit_of_match (k := keyAt pws p.usn p.ks.length p.pa) hj hh32 hus hn32 hpa32 rfl hrec1 hT hKS hnz
      have hd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome := Option.isSome_of_eq_some hE
      obtain ⟨hrun, hfix, -, -⟩ := lp_of_gx (s := { st := x.st, lx := lxImg pb tws pws }) (s' := { st := x.st, lx := lxImg pb tws pws }) hP.ok.wf2 hside.lv
        hd hlp hkey hent (gxGo_hit hh)
      have hrax : (BitVec.setWidth 64 (lxR tws j)).toNat = (lxR tws j).toNat := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.toNat_setWidth32 _
      xend
      refine lc_ret G (LSt.init x) hpb htws hpws ?_ (by first | rfl | exact hdf) ⟨hrbx, hrbp, hr12, hr14, hr15⟩ ?_ ?_ ?_ G.init ?_ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _
        rw [hrsp]
      · exact (congrArg (fun n => lpGo p.ks p.us t.regs.rdi.toBitVec.toNat x.st = some (n, x.st)) hrax).mpr hrun
      · exact (congrArg (fun n => Fix (lpGo p.ks p.us t.regs.rdi.toBitVec.toNat) x.st n) hrax).mpr hfix
      · exact (congrArg (fun n => ((x.st.decodeE n).isSome : Prop)) hrax).mpr (lpGo_dec hP.ok.wf2 hside.lv hd hrun)
      · show s.regs.r13.toBitVec = _
        rw [hr13]; exact hP.r13
      · simp only [lcAt, lcMem, LSt.init]
        rw [← hr14, ← hr15, ← h12, ← hrsp]
        xsep hm

end ConLecheX86.F2.Prove.Walk.Lr
