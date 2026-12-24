import ConLecheX86.F2.Prove.Walk.LrLcFacts
import ConLecheX86.F2.Prove.Walk.WmLv

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.Prove.F5c (LvOK ULoc u32Of StackCells StackFit)
open ConLecheX86.Hand.Lx
open ConLecheX86.F2.Prove.Walk.WmLv (wmLvC)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- A stage behind `wm_lv`: the store, the memo at another generation, other words of LX, the names not in the pool. -/
theorem LOK.wm [XHost] {V : Tables2} {p : PinP} {x : LrArgs V (lvSide p)} {B S : BitVec 64} {c : LSt V (lvSide p)} (h : LOK x B S c) (hp : p.pooled = false)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {gen' : BitVec 32} {ws' lxws' : List (BitVec 64)} (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi')
    (hva : V.acc S vi') (hg : Grow2 c.img img') (hx : Ext c.st st') (hwl : ws'.length = aWords) (hsl : StampsLe gen' ws') (hlx : LxOK st' p.lxb lxws') (hna : NaOK p.nmOf p.lxb lxws') :
    LOK x B S ⟨st', img', vi', ⟨gen', ws', c.ws.c48, { c.ws.nst with old := 0 }⟩, lxws'⟩ := by
  have h1 := h.step hok hvok hva hg hx
  have hs : SideOK p st' img' c.lxw := h1.lok
  obtain ⟨n1, n2, n3, n4, -, n6⟩ := h1.memo
  refine ⟨hok, hvok, hva, h1.grow, hwl, ⟨⟨n1.num, Nat.zero_le _, n1.len, n1.fresh, n1.wk⟩, n2, n3, n4, fun e => ?_, n6⟩, hsl, h1.ext, h1.args, ?_, h.lacc⟩
  · have e' : 0 = c.ws.nst.num := e
    rw [n2] at e'; lia
  exact (⟨hs.fix, hs.lv, hs.view, hs.link, hs.lvls, hlx, fun h0 => absurd (hp.symm.trans h0) (by decide), hs.nid, hna⟩ : SideOK p st' img' lxws')

variable [XHost] {V : Tables2} {p : PinP}

/-- What `wm_lv` is given. -/
def wmA (x : LrArgs V (lvSide p)) (dm : Nat) : WmLv.Args V :=
  ⟨x.st, x.img, x.vi, p.L, p.cn, p.usn, p.e, p.o, p.c, p.us, x.ws.ws, x.wbase, x.ws.gen, x.lim, lowB dm x, p.lxb, x.li, p.nmOf⟩

theorem wmA_pre {dm dd : Nat} {x : LrArgs V (lvSide p)} {t : MachineData} (G : LcG dm dd x t) : WmLv.Pre (wmA x dm) := by
  have hs := G.side
  have hP := G.args.1
  exact ⟨hP.ok, hP.vok, hs.view, hs.link, hs.fix.rec_, hs.fix.et, hs.fix.eb.2, hs.lvls, Nat.le_of_eq hs.fix.len.symm, hP.wlen, hP.wbase, hP.stamps, hs.lx,
    hs.fix.lxb, hs.na, by show p.e.n < 2 ^ 64; rw [hs.fix.ovl]; decide, fun _ => hs.fix.name⟩

set_option maxHeartbeats 4000000 in
theorem r_lc_new {dm dd k : Nat} (hk : XInfixAt LrCode.code_inst_lr_lc k) (hlv : (wmLvC V).Meets 0 (Kraken.Labels.label! "wm_lv"))
    {x : LrArgs V (lvSide p)} (R : SepProp) (ra : Int64) (t : MachineData)
    (G : LcG dm dd x t) {pb : BitVec 64} {tws pws : List (BitVec 64)} (hpb : poolBase p.lxb = pb) (htws : tblWs (LSt.init x).lxw = tws)
    (hpws : poolWs (LSt.init x).lxw = pws) :
    (lcCuts dm dd x R ra t pb tws pws).Region (PostLc V p dm dd x R ra t) .new := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrbx, hrbp, hr12, hr13, hr14, hr15, hdf⟩, hp⟩ := hpre
  have hside := G.side
  obtain ⟨hP, hh32, hE, hlp, -, -, -⟩ := id G.args
  obtain ⟨hsa, hva, hwa, -, -, hlxa, hpin, henv⟩ := id G.acc
  obtain ⟨-, hlo1, hlo2, -⟩ := G.low
  have harea := G.area
  have hal := G.al
  have h12 : s.regs.r12.toBitVec = p.pin := by rw [hr12]; exact hP.r12
  have hp24 : RdOK (s.regs.r12.toBitVec + 24#64) 8 := by rw [h12]; exact hpin.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hr14]; exact hsa.1
  have h16 : (lowB dm x).toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) (by lia)
  rw [← hrsp] at hsr hsw
  have hrsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := congrArg _ hrsp
  have hll : (LSt.init x).lxw.length = 4194304 := hside.lx.1
  have hjoin : (p.lxb ↦₆₄* x.li) = (p.lxb ↦₆₄* tws) ∗ (pb ↦₆₄* pws) := by
    rw [← hpb, ← htws, ← hpws]; exact lxCells_split p.lxb hll
  have hd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome := Option.isSome_of_eq_some hE
  have e16 : s.regs.rsp.toBitVec - 8#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16' : s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [lcAt, lcMem]
  rw [ConLecheX86.Hand.Prove.F5c.ILPXTop2.stack2 h16, ← hr14, ← hr15, ← h12, ← hrsp]
  xrun hk
  xcallRe hlv with (wmA x dm)
  case room => exact 8
  case frame =>
    exact memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (underB dm dd x t ∗
        (((s.regs.r12.toBitVec ↦₆₄ p.w0) ∗ (((s.regs.r12.toBitVec + 8#64) ↦₆₄ (s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (p.usn + 4)))) ∗
          (((s.regs.r12.toBitVec + 16#64) ↦₆₄ keyW p.usn p.ks.length) ∗ ((s.regs.r12.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 p.L)))) ∗
          (restMem x s.regs.r14.toBitVec x.ws ∗ R))))
  case hroom => lia
  case hD => decide
  case hdf => exact hdf
  case hmem =>
    show _ ⊢ _ ∗ (WmLv.Mem _ _ _ _ _ _ _ _ _ ∗ _)
    simp only [WmLv.Mem, wmA, LxCells, LimitCell, ConLecheX86.Prove.F5c.WalkCells, oLxBase, callEntry, Reg64s.get64, Reg64s.set64, e16, e16', hjoin]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    rw [hrsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hargs =>
    refine ⟨wmA_pre G, ?_, ?_, ?_, hlo1, ?_⟩
    · show (BitVec.ofNat 64 p.L).toNat = p.L
      obtain ⟨-, -, -, -, -, -, -, hL⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hP.ok hside.view
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hL (by decide))
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hrdi]; exact hh32
    · show ∃ E, x.st.decodeE s.regs.rdi.toBitVec.toNat = some E
      rw [hrdi]; exact ⟨_, hE⟩
    · show (lowB dm x).toNat + 48 ≤ (s.regs.rsp.toBitVec - 8#64 - 8#64).toNat
      rw [e16', hrsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    refine ⟨?_, ?_, henv, hwa, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [hr14, hr15]; exact hsa
    · show V.acc s.regs.r14.toBitVec x.vi
      rw [hr14]; exact hva
    · show StackArea (lowB dm x) (s.regs.rsp.toBitVec - 8#64 - 8#64)
      rw [e16', hrsp']; exact harea.below (n := 16) (by lia)
    · show LxAcc s.regs.r14.toBitVec p.lxb
      rw [hr14]; exact hlxa
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', -⟩ := hends
    refine Runs.done (Or.inl (lc_exh hg (h14'.trans hr14) (h15'.trans hr15) hdf' ?_))
    exact WmLv.any_absorb (WmLv.any_absorb (WmLv.any_absorb (WmLv.any_absorb (WmLv.any_absorb hm'))))
  case hret =>
    intro s' _
    show wpS _ _ _ _ (Satisfies (_ ∗ ((∃∗ _, _) ∗ _)))
    refine ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun st' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun img' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun vi' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun gen' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun ws' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun lxws' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hφ => ?_
    obtain ⟨hgo, hok', hvok', hvacc', hstep, hwl, hsl, hlx', hna', -⟩ := hφ
    have hvacc : V.acc t.regs.r14.toBitVec vi' := by rw [← hr14]; exact hvacc'
    have hgo1 : instLPWTF2 memoAlways x.st p.ks p.us t.regs.rdi.toBitVec.toNat = some (s'.regs.rax.toBitVec.toNat, st') := by rw [← hrdi]; exact hgo
    have hrun := lp_of_wt hlp hside.nid hgo1
    obtain ⟨-, hx, hdr⟩ := ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hP.ok.wf2 hside.lv hd hgo1
    have hfix := lpGo_fix hP.ok.wf2 hside.lv hx hrun
    have hok2 := (G.init).wm hp hok' hvok' hvacc hstep.1 hx hwl hsl hlx' hna'
    have hll' : lxws'.length = 4194304 := hlx'.1
    have hjoin' : (p.lxb ↦₆₄* lxws') = (p.lxb ↦₆₄* tblWs lxws') ∗ (pb ↦₆₄* poolWs lxws') := by
      rw [← hpb]; exact lxCells_split p.lxb hll'
    have hq0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    simp only [WmLv.Mem, wmA, LxCells, LimitCell, ConLecheX86.Prove.F5c.WalkCells, oLxBase, callEntry, Reg64s.get64, Reg64s.set64, e16, e16', hjoin']
    simp only [restMem, Wn.NumCells]
    xrun hk
    xend
    refine lc_ret G ⟨st', img', vi', ⟨gen', ws', x.ws.c48, { x.ws.nst with old := 0 }⟩, lxws'⟩ hpb rfl rfl ?_ (by first | rfl | exact hdf) ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩ hrun hfix hdr hok2 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hrsp]
    · simp only [lcAt, lcMem, restMem, Wn.NumCells, Wn.numW_zero]
      rw [ConLecheX86.Hand.Prove.F5c.ILPXTop2.stack2 h16, ← hr14, ← hr15, ← h12, ← hrsp]
      simp only [GoN.MarkLaw] at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.Walk.Lr
