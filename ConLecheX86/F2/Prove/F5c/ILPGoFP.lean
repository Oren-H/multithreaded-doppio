import ConLecheX86.F2.Prove.F5c.ILPGoLetMk
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)

namespace ConLecheX86.F2.Prove.F5c.ILPGo.FP

/-- The units of a `proj` node. -/
theorem proj_units (sn i e : Nat) : (Node.e (NodeE.proj sn i e)).units = 8 := rfl

/-- The units of an `fvar` node. -/
theorem fvar_units (idx ty : Nat) : (Node.e (NodeE.fvar idx ty)).units = 6 := rfl

end ConLecheX86.F2.Prove.F5c.ILPGo.FP

namespace ConLecheX86.F2.Prove.F5c.ILPGo

open ConLecheX86.F2.Prove.F5c

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_fvar {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (H : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (idx ty : Nat)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.fvar idx ty w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hty⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, htab, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP⟩, hvacc, hlacc, hwW, harea⟩ := id hacc
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7, LS.ofArgs]
  obtain ⟨⟨res, hhdr⟩, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpre0.1 hv
  have hfv : u64At x.img.us (hOf t + 2) = pack idx ty := hfld
  rw [FP.fvar_units] at hspan
  have hidx : idx < 2 ^ 32 := ConLecheX86.Prove.F5c.ILPGo.Let.fvar_idx_lt hpre0.1.wf hv
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hh32' : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by rw [h13']; exact hh32
  have hspan' : s.regs.r13.toBitVec.toNat + 6 ≤ x.img.us.length := by rw [h13']; exact hspan
  have hty' : ty < s.regs.r13.toBitVec.toNat := by rw [h13']; exact hty
  have hty32 : ty < 2 ^ 32 := by lia
  have hu := u64At_pack hfv hidx hty32
  have hrd : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat = ty := by
    rw [h13']; exact unit_val hu.2 hty32
  have hdty : (x.st.decodeE ty).isSome := ConLecheX86.Prove.F5c.ILPGo.Let.kids_fvar hpre0.1.wf hv
  have htyl : ty + 3 ≤ x.img.us.length := (kid_facts2 hpre0.1 hdty).2.1
  have hls0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpre0 htab hvacc
  xrun hk
  ·
    rename_i hz
    rw [hrd] at hz
    have hlp0 : x.st.hasLP ty = false := Let.lp_false hpre0.1 hdty hz
    xcut (.fvarT idx ty (LS.ofArgs x) w0 w1 w2 w3)
    · refine ⟨⟨hA, h13, hmiss⟩, hv, hty, ?_⟩
      rw [hrd]; exact Let.child_cut hls0 hty32 hdty hlp0
    · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm
  ·
    rename_i hz
    refine Let.go_call H (by xtgt) ?hA ?hB ?hS ?hr hls0 ?_ ?_ ?_ Let.giveup_E ?_
    case hA => exact hA
    case hB => rfl
    case hS => rfl
    case hr => rfl
    · dsimp only; rw [hrd]; exact hty32
    · dsimp only; rw [hrd]; exact hdty
    · dsimp only; rw [hrd] at hz ⊢; exact Let.lp_true hpre0.1 hdty hz
    · intro s' ls' hch hext
      dsimp only at hch
      rw [hrd] at hch
      xrun hk
      xcut (.fvarT idx ty ls' w0 w1 w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, h13, hmiss⟩, hv, hty, hch⟩
      · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

set_option maxHeartbeats 4000000 in
theorem r_fvarT {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (H : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (idx ty : Nat) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.fvarT idx ty ls w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hty, hch⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, htab, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨hsacc, hvacc, hlacc, hwW, harea⟩ := id hacc
  obtain ⟨hen, hr32, hls, hdr⟩ := id hch
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc.of_grow hls.step.1
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7]
  have hv' := hls.ext.viewE? hv
  obtain ⟨-, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hls.img hv'
  have hfv : u64At ls.img.us (hOf t + 2) = pack idx ty := hfld
  rw [FP.fvar_units] at hspan
  have hidx : idx < 2 ^ 32 := ConLecheX86.Prove.F5c.ILPGo.Let.fvar_idx_lt hpre0.1.wf hv
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hh32' : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by rw [h13']; exact hh32
  have hspan' : s.regs.r13.toBitVec.toNat + 6 ≤ ls.img.us.length := by rw [h13']; exact hspan
  have hty' : ty < s.regs.r13.toBitVec.toNat := by rw [h13']; exact hty
  have hty32 : ty < 2 ^ 32 := by lia
  have hu := u64At_pack hfv hidx hty32
  have hidr : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = idx := by
    rw [h13']; exact unit_val hu.1 hidx
  have hrax : s.regs.rax.toBitVec.toNat < 2 ^ 32 := hr32
  xrun hk
  refine Let.mk_call H H.callees.fvar (by xtgt) ?hA ?hB ?hS ?hr hls ?_ Let.giveup_E ?_
  case hA => exact hA
  case hB => rfl
  case hS => rfl
  case hr => rfl
  · simp only [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsi]
    rw [ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax]; exact hdr
  · intro s' st' img' vi' hmod hok' hvok' hvacc' hg' hfw'
    simp only [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsi, ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdi] at hmod
    rw [hidr, ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax] at hmod
    obtain ⟨h29, hmod⟩ := ConLecheX86.Link.mkFVar2_ok hmod
    have hrun := go_fvar_run (ks := x.L.ksL) (us := x.L.vsL) hmiss hv hty h29 hen (internF2_of hmod)
    have hls' := LS.OK.ofMk (v := .fvar idx s.regs.rax.toBitVec.toNat) hls hdr hmod hok' hvok' hvacc' hg' hfw'
    have hr2 := Let.internE_lt32 hls.img.wf hok'.wf hmod
    xrun hk
    have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by
      have := hfit.1; have hcs : cStackSlack = 331776 := rfl; lia
    xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.ws⟩)
    · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, hrun, rfl, hr2, hls'⟩
    · exact SepProp.Satisfies.mono (mem7_mem3 hlo56) (Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm)

set_option maxHeartbeats 4000000 in
theorem r_proj {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (H : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (sn i e : Nat)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.proj sn i e w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, he⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, htab, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP⟩, hvacc, hlacc, hwW, harea⟩ := id hacc
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7, LS.ofArgs]
  obtain ⟨-, ⟨hf1, -⟩, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpre0.1 hv
  rw [FP.proj_units] at hspan
  obtain ⟨hdsn, hde⟩ := ConLecheX86.Prove.Walk.kids_proj hpre0.1.wf hv
  have hsn32 : sn < 2 ^ 32 := by
    obtain ⟨_, hvn⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeN hdsn
    exact (handle_bounds hpre0.1.wf hvn).2
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hh32' : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by rw [h13']; exact hh32
  have hspan' : s.regs.r13.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [h13']; exact hspan
  have he' : e < s.regs.r13.toBitVec.toNat := by rw [h13']; exact he
  have he32 : e < 2 ^ 32 := by lia
  have hu := u64At_pack hf1 hsn32 he32
  have hrd : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat = e := by
    rw [h13']; exact unit_val hu.2 he32
  have hel : e + 3 ≤ x.img.us.length := (kid_facts2 hpre0.1 hde).2.1
  have hls0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpre0 htab hvacc
  xrun hk
  ·
    rename_i hz
    rw [hrd] at hz
    have hlp0 := Let.lp_false hpre0.1 hde hz
    xcut (.projE sn i e (LS.ofArgs x) w0 w1 w2 w3)
    · refine ⟨⟨hA, h13, hmiss⟩, hv, he, ?_⟩
      rw [hrd]; exact Let.child_cut hls0 he32 hde hlp0
    · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm
  ·
    rename_i hz
    refine Let.go_call H (by xtgt) ?hA ?hB ?hS ?hr hls0 ?_ ?_ ?_ Let.giveup_E ?_
    case hA => exact hA
    case hB => rfl
    case hS => rfl
    case hr => rfl
    · dsimp only; rw [hrd]; exact he32
    · dsimp only; rw [hrd]; exact hde
    · dsimp only; rw [hrd] at hz ⊢; exact Let.lp_true hpre0.1 hde hz
    · intro s' ls' hch hext
      dsimp only at hch
      rw [hrd] at hch
      xrun hk
      xcut (.projE sn i e ls' w0 w1 w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, h13, hmiss⟩, hv, he, hch⟩
      · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

set_option maxHeartbeats 4000000 in
theorem r_projE {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (H : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (sn i e : Nat) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.projE sn i e ls w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, he, hch⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, htab, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨hsacc, hvacc, hlacc, hwW, harea⟩ := id hacc
  obtain ⟨hen, hr32, hls, hdr⟩ := id hch
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc.of_grow hls.step.1
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7]
  have hv' := hls.ext.viewE? hv
  obtain ⟨-, ⟨hf1, hf3⟩, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hls.img hv'
  rw [FP.proj_units] at hspan
  obtain ⟨hdsn, hde⟩ := ConLecheX86.Prove.Walk.kids_proj hpre0.1.wf hv
  have hsn32 : sn < 2 ^ 32 := by
    obtain ⟨_, hvn⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeN hdsn
    exact (handle_bounds hpre0.1.wf hvn).2
  have hi64 : i < 2 ^ 64 := ConLecheX86.Prove.F5c.ILPGo.Let.proj_i_lt hpre0.1.wf hv
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hh32' : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by rw [h13']; exact hh32
  have hspan' : s.regs.r13.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [h13']; exact hspan
  have he' : e < s.regs.r13.toBitVec.toNat := by rw [h13']; exact he
  have he32 : e < 2 ^ 32 := by lia
  have hu := u64At_pack hf1 hsn32 he32
  have hsnr : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = sn := by
    rw [h13']; exact unit_val hu.1 hsn32
  have hin : (u64At ls.img.us (s.regs.r13.toBitVec.toNat + 6)).toNat = i := by
    rw [h13', hf3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hrax : s.regs.rax.toBitVec.toNat < 2 ^ 32 := hr32
  have hdsn' : (ls.st.decodeN sn).isSome := ConLecheX86.Prove.Walk.isSomeN_ext hls.ext hdsn
  have hdecl := H.callees.decl ls.st ls.img ls.vi hls.vok
  xrun hk
  refine Let.mk_call H H.callees.proj (by xtgt) ?hA ?hB ?hS ?hr hls ?_ Let.giveup_E ?_
  case hA => exact hA
  case hB => rfl
  case hS => rfl
  case hr => rfl
  · simp only [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdi, ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdx]
    rw [hsnr, ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax]
    exact ⟨hdecl, hdsn', hdr⟩
  · intro s' st' img' vi' hmod hok' hvok' hvacc' hg' hfw'
    simp only [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdi, ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsi,
      ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdx] at hmod
    rw [hsnr, hin, ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax] at hmod
    have hrun := go_proj_run (ks := x.L.ksL) (us := x.L.vsL) hmiss hv he hen (internF2_of hmod)
    have hls' := LS.OK.ofMk (v := .proj sn i s.regs.rax.toBitVec.toNat) hls ⟨hdsn', hdr⟩ hmod hok' hvok' hvacc' hg' hfw'
    have hr2 := Let.internE_lt32 hls.img.wf hok'.wf hmod
    xrun hk
    have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by
      have := hfit.1; have hcs : cStackSlack = 331776 := rfl; lia
    xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.ws⟩)
    · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, hrun, rfl, hr2, hls'⟩
    · exact SepProp.Satisfies.mono (mem7_mem3 hlo56) (Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm)

end ConLecheX86.F2.Prove.F5c.ILPGo
