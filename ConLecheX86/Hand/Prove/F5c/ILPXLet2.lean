import ConLecheX86.Hand.Prove.F5c.ILPXLetH2
import ConLecheX86.Hand.Prove.F5c.ILPXLetMk2
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.Prove.F5c.ILPGoLet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split stackCells_room)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Let

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx

/-- The three children of a viewed letE node as the text reads them (`movl 8/12/24(%r15,%r13,4)`: units `h + 2`,
`h + 3`, `h + 6`), the node's eight units inside the arena, the children below `2^32`. -/
theorem let_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img)
    {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < h) (hx : v < h) (hb : b < h) :
    img.us.getD (h + 2) 0 = BitVec.ofNat 32 ty ∧ img.us.getD (h + 3) 0 = BitVec.ofNat 32 v ∧
      img.us.getD (h + 6) 0 = BitVec.ofNat 32 b ∧ h + 8 ≤ img.us.length ∧
      ty < 2 ^ 32 ∧ v < 2 ^ 32 ∧ b < 2 ^ 32 := by
  obtain ⟨-, hf, hlen, h32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  simp only [Node.units, Node.small, Node.words, Handle, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul] at hlen h32
  obtain ⟨f1, f3⟩ := hf
  have ht32 : ty < 2 ^ 32 := Nat.lt_trans ht h32
  have hv32 : v < 2 ^ 32 := Nat.lt_trans hx h32
  have hb32 : b < 2 ^ 32 := Nat.lt_trans hb h32
  obtain ⟨u2, u3⟩ := u64At_pack f1 ht32 hv32
  obtain ⟨u6, -⟩ := u64At_pack f3 hb32 (by decide)
  exact ⟨u2, u3, u6, hlen, ht32, hv32, hb32⟩

end ConLecheX86.Hand.Prove.F5c.ILPX.Let

/-! ## The regions of the let arm -/

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_lett {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.lett ty v b w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hty, hvv, hb⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨⟨hwS, hwB, hwA, hwL, hwP⟩, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := id hacc
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7, LS.ofArgs]
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  obtain ⟨u2, -, -, hlen8, hty32, -, -⟩ := Let.let_units hpre0.1 hv hty hvv hb
  have hrd : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = ty := by
    rw [h13']; exact unit_val u2 hty32
  obtain ⟨hdty, -, -⟩ := kids_letE hpre0.1.wf hv
  have hls0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpre0 hsh htab hvacc
  xrun hk
  ·
    rename_i hz
    rw [hrd] at hz
    have hlp0 := Let.lp_false hpre0.1 hdty hz
    xcut (.letT ty v b (LS.ofArgs x) w0 w1 w2 w3)
    · refine ⟨⟨hA, h13, hmiss⟩, hv, hty, hvv, hb, ?_⟩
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
      xcut (.letT ty v b ls' w0 w1 w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, h13, hmiss⟩, hv, hty, hvv, hb, hch⟩
      · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

set_option maxHeartbeats 4000000 in
theorem r_letT {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.letT ty v b ls w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hty, hvv, hb, hch⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := id hacc
  obtain ⟨hen, hr32, hls, hdr⟩ := id hch
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc.of_grow hls.step.1
  have hcs : cStackSlack = 1048576 := rfl
  have hfit1 := hfit.1
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hrs, hws⟩ := StackArea.guard harea (slack := 56) hlo56
  rw [← hsp] at hrs hws
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7]
  have hv' := hls.ext.viewE? hv
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  obtain ⟨-, u3, -, hlen8, hty32, hv32, -⟩ := Let.let_units hls.img hv' hty hvv hb
  have hrd : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat = v := by
    rw [h13']; exact unit_val u3 hv32
  obtain ⟨-, hdv, -⟩ := kids_letE hpre0.1.wf hv
  have hdv' : (ls.st.decodeE v).isSome := isSome_ext hls.ext hdv
  have hrax : s.regs.rax.toBitVec.toNat < 2 ^ 32 := hr32
  have hgr : GrowsTo x.st s.regs.rax.toBitVec.toNat ls.st := ⟨hls.img.wf, hls.ext, hdr⟩
  have e0 := ConLecheX86.Prove.F5c.ILPGo.Let.ofNat_toNat64 s.regs.rax.toBitVec
  xrun hk
  ·
    rename_i hz
    rw [hrd] at hz
    have hlp0 := Let.lp_false hls.img hdv' hz
    xcut (.letV ty v b s.regs.rax.toBitVec.toNat (LS.msX x ls) ls w1 w2 w3)
    · refine ⟨⟨hA, h13, hmiss⟩, hv, hty, hvv, hb, hen, hrax, hgr, ?_, Ext.refl _⟩
      rw [hrd]; exact Let.child_cut hls hv32 hdv' hlp0
    · rw [e0]
      refine Let.mem7_of (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) hr (by rw [h15]) (by rw [h14]) ?_
      simp only [Let.M7]; xsep hm
  ·
    rename_i hz
    refine ConLecheX86.Prove.F5c.ILPGo.Let.wpS_ent (P' := Let.M7 x R ra t s.regs.r15.toBitVec
      s.regs.r14.toBitVec s.regs.rsp.toBitVec ls s.regs.rax.toBitVec w1 w2 w3) (by simp only [Let.M7]; xent) ?_
    refine Let.go_call H (by xtgt) ?hA ?hB ?hS ?hr hls ?_ ?_ ?_ Let.giveup_E ?_
    case hA => exact hA
    case hB => rfl
    case hS => rfl
    case hr => rfl
    · dsimp only; rw [hrd]; exact hv32
    · dsimp only; rw [hrd]; exact hdv'
    · dsimp only; rw [hrd] at hz ⊢; exact Let.lp_true hls.img hdv' hz
    · intro s' ls' hch' hext'
      dsimp only at hch'
      rw [hrd] at hch'
      xrun hk
      xcut (.letV ty v b s.regs.rax.toBitVec.toNat (LS.msX x ls) ls' w1 w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, h13, hmiss⟩, hv, hty, hvv, hb, hen, hrax,
          hgr, hch', hext'⟩
      · rw [e0]; exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

set_option maxHeartbeats 4000000 in
theorem r_letV {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' : Nat) (s1 : ILPX)
    (ls : LS V) (w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.letV ty v b ty' s1 ls w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hty, hvv, hb, hen1, hty'32, hgr1, hch, hx1⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := id hacc
  obtain ⟨hen, hr32, hls, hdr⟩ := id hch
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc.of_grow hls.step.1
  have hcs : cStackSlack = 1048576 := rfl
  have hfit1 := hfit.1
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hrs, hws⟩ := StackArea.guard harea (slack := 56) hlo56
  rw [← hsp] at hrs hws
  rw [Let.mem7_eq x R ra t _ _ w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7]
  have hv' := hls.ext.viewE? hv
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  obtain ⟨-, -, u6, hlen8, -, -, hb32⟩ := Let.let_units hls.img hv' hty hvv hb
  have hrd : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.r13.toBitVec.toNat + 6) 0#32)).toNat = b := by
    rw [h13']; exact unit_val u6 hb32
  obtain ⟨-, -, hdb⟩ := kids_letE hpre0.1.wf hv
  have hdb' : (ls.st.decodeE b).isSome := isSome_ext hls.ext hdb
  have hrax : s.regs.rax.toBitVec.toNat < 2 ^ 32 := hr32
  have hgr2 : GrowsTo s1.st s.regs.rax.toBitVec.toNat ls.st := ⟨hls.img.wf, hx1, hdr⟩
  have e1 := ConLecheX86.Prove.F5c.ILPGo.Let.ofNat_toNat64 s.regs.rax.toBitVec
  xrun hk
  ·
    rename_i hz
    rw [hrd] at hz
    have hlp0 := Let.lp_false hls.img hdb' hz
    xcut (.letB ty v b ty' s.regs.rax.toBitVec.toNat s1 (LS.msX x ls) ls w2 w3)
    · refine ⟨⟨hA, h13, hmiss⟩, hv, hty, hvv, hb, hen1, hen, hty'32, hrax, hgr1, hgr2, ?_, hx1, Ext.refl _⟩
      rw [hrd]; exact Let.child_cut hls hb32 hdb' hlp0
    · rw [e1]
      refine Let.mem7_of (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) hr (by rw [h15]) (by rw [h14]) ?_
      simp only [Let.M7]; xsep hm
  ·
    rename_i hz
    refine ConLecheX86.Prove.F5c.ILPGo.Let.wpS_ent (P' := Let.M7 x R ra t s.regs.r15.toBitVec
      s.regs.r14.toBitVec s.regs.rsp.toBitVec ls (BitVec.ofNat 64 ty') s.regs.rax.toBitVec w2 w3)
      (by simp only [Let.M7]; xent) ?_
    refine Let.go_call H (by xtgt) ?hA ?hB ?hS ?hr hls ?_ ?_ ?_ Let.giveup_E ?_
    case hA => exact hA
    case hB => rfl
    case hS => rfl
    case hr => rfl
    · dsimp only; rw [hrd]; exact hb32
    · dsimp only; rw [hrd]; exact hdb'
    · dsimp only; rw [hrd] at hz ⊢; exact Let.lp_true hls.img hdb' hz
    · intro s' ls' hch' hext'
      dsimp only at hch'
      rw [hrd] at hch'
      xrun hk
      xcut (.letB ty v b ty' s.regs.rax.toBitVec.toNat s1 (LS.msX x ls) ls' w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, h13, hmiss⟩, hv, hty, hvv, hb, hen1, hen,
          hty'32, hrax, hgr1, hgr2, hch', hx1.trans hext', hext'⟩
      · rw [e1]; exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

set_option maxHeartbeats 4000000 in
theorem r_letB {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat)
    (s1 s2 : ILPX) (ls : LS V) (w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.letB ty v b ty' v' s1 s2 ls w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hty, hvv, hb, hen1, hen2, hty'32, hv'32, hgr1, hgr2, hch, hx1, hx2⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := id hacc
  obtain ⟨hen, hr32, hls, hdr⟩ := id hch
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hcs : cStackSlack = 1048576 := rfl
  have hfit1 := hfit.1
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hrs, hws⟩ := StackArea.guard harea (slack := 56) hlo56
  rw [← hsp] at hrs hws
  rw [Let.mem7_eq x R ra t _ _ _ w2 w3 hr]
  rw [← h15, ← h14]
  simp only [Let.M7]
  have hrax : s.regs.rax.toBitVec.toNat < 2 ^ 32 := hr32
  have hty'n := ConLecheX86.Prove.F5c.ILPGo.Let.toNat_ofNat64 (n := ty') (by omega)
  have hv'n := ConLecheX86.Prove.F5c.ILPGo.Let.toNat_ofNat64 (n := v') (by omega)
  have hd1 : (ls.st.decodeE ty').isSome := isSome_ext hx1 hgr1.2.2
  have hd2 : (ls.st.decodeE v').isSome := isSome_ext hx2 hgr2.2.2
  xrun hk
  refine Let.mk_call H H.callees.letE (by xtgt) ?hA ?hB ?hS ?hr hls ?_ Let.giveup_E ?_
  case hA => exact hA
  case hB => rfl
  case hS => rfl
  case hr => rfl
  · simp only [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdi, ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsi,
      ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdx]
    rw [hty'n, hv'n, ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax]
    exact ⟨hd1, hd2, hdr⟩
  · intro s' st' img' vi' hmod hok' hvok' hvacc' hg' hfw'
    simp only [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdi, ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsi,
      ConLecheX86.Prove.F5c.ILPGo.Let.ce_rdx] at hmod
    rw [hty'n, hv'n, ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax] at hmod
    have hrun := gx_letE_run (ks := x.L.ksL) (us := x.L.vsL) hmiss hv hty hvv hb hen1 hen2 hen
      (internX_of (s := LS.msX x ls) hmod)
    obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 hd1
    obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hd2
    obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hdr
    obtain ⟨-, -, hdm⟩ := ConLecheX86.Link.mkLetE2_spec_WF2 hls.img.wf2 het hev heb hmod
    have hdm' := Option.isSome_iff_exists.2 ⟨_, hdm⟩
    have hr2 := (kid_facts2 hok' hdm').2.2
    have hls' := LS.OK.ofMk hls (v := .letE ty' v' s.regs.rax.toBitVec.toNat) ⟨hd1, hd2, hdr⟩ hmod hok' hvok'
      hvacc' hg' hfw'
    xrun hk
    xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.lxws⟩ (BitVec.ofNat 64 ty') (BitVec.ofNat 64 v') w2 w3)
    · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, hrun, rfl, hr2, hls'⟩
    · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

end ConLecheX86.Hand.Prove.F5c.ILPX
