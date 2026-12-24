import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.PaIndBuildFactsL
import ConLecheX86.Prove.F1.GivenStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

variable [XHost]

omit [XHost] in
/-- The rule counts grow with the prefix. -/
theorem rc_rb_mono (x : Args) (j : Nat) :
    ∀ d, j + d ≤ x.rcs.length → rulesBefore x j ≤ rulesBefore x (j + d)
  | 0, _ => Nat.le_refl _
  | d + 1, h => by
    have := rc_rb_mono x j d (by lia)
    rw [show j + (d + 1) = (j + d) + 1 by lia, rulesBefore_succ x (by lia)]
    lia

omit [XHost] in
/-- The rules of recursor `j` lie inside the block's rule words. -/
theorem rc_rb_le (x : Args) {j : Nat} (hj : j < x.rcs.length) :
    rulesBefore x j + x.rcs[j].rules.length ≤ rulesBefore x x.rcs.length := by
  have h1 := rulesBefore_succ x hj
  have h2 := rc_rb_mono x (j + 1) (x.rcs.length - (j + 1)) (by lia)
  rw [show j + 1 + (x.rcs.length - (j + 1)) = x.rcs.length by lia] at h2
  lia

omit [XHost] in
/-- BLOCK at a cut, after stores to the member window and a list above `top + W`: the same members. -/
theorem rc_blk_agree {x : Args} {ws ws2 : List (BitVec 64)} {tp tp2 : Nat} {done : List CInfoH}
    (hb : Blk x ws tp done) (hq : x.d.top + 1 + membersWords done ≤ tp)
    (hA : Agree ws ws2 tp (x.d.top + 1 + membersWords done) (x.d.top + nW x))
    (hlen : ws2.length = ws.length) (htp : tp ≤ tp2) (htp2 : tp2 ≤ x.d.bcap) : Blk x ws2 tp2 done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  have hn1 : 1 ≤ nW x := by simp only [nW]; lia
  obtain ⟨c, d⟩ := MembersAt.agree h6 h7 (Nat.le_refl _) hq hA htp
  exact ⟨hlen.trans h1, ⟨hlen.trans h2.1, fun j hj => (hA j (by lia) (Or.inl (by lia))).trans (h2.2 j hj)⟩,
    (hA x.d.top (by lia) (Or.inl (by lia))).trans h3, by lia, htp2, c, d⟩

/-- A box for facts the stepping does not need (its side goals run `omega` over the whole context). -/
structure rc_Box (p : Prop) : Prop where
  unbox : p

omit [XHost] in
/-- The three stores of a REC member after the call (words `q + 1`, `q + 2`, then `q`). -/
theorem rc_sets3 (ws : List (BitVec 64)) (q : Nat) (v0 v1 v2 : BitVec 64) (h : q + 3 < ws.length) :
    (((ws.set (q + 1) v1).set (q + 2) v2).set q v0).getD q 0#64 = v0 ∧
    (((ws.set (q + 1) v1).set (q + 2) v2).set q v0).getD (q + 1) 0#64 = v1 ∧
    (((ws.set (q + 1) v1).set (q + 2) v2).set q v0).getD (q + 2) 0#64 = v2 ∧
    (((ws.set (q + 1) v1).set (q + 2) v2).set q v0).getD (q + 3) 0#64 = ws.getD (q + 3) 0#64 ∧
    (((ws.set (q + 1) v1).set (q + 2) v2).set q v0).length = ws.length ∧
    ∀ tp lo, q + 4 ≤ lo → Agree ws (((ws.set (q + 1) v1).set (q + 2) v2).set q v0) tp q lo := by
  refine ⟨?_, ?_, ?_, ?_, by simp only [List.length_set], fun tp lo hlo j hj hc => ?_⟩
  all_goals simp (disch := ((try simp only [List.length_set]); lia)) only [getD_set_ne', getD_set_eq']

omit [XHost] in
/-- REC's `w0`: `k * 256 | 3`. -/
theorem rc_w0 {w : BitVec 64} {b : Bool} (h : w.toNat = b.toNat) :
    (w * 256#64 ||| 3#64).toNat = 3 + 256 * b.toNat := by
  have hw : w = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; cases b <;> rfl
  subst hw; cases b <;> rfl

omit [XHost] in
/-- A resolved id is a 32-bit handle (the map's cells are 32 bits). -/
theorem rc_lt32 {a : Array Handle} (h : ∀ (k h : Nat), a[k]? = some h → h < 2 ^ 32) {k w : Nat}
    (hk : a[k]? = some w) : @LT.lt Nat _ w (2 ^ 32) := h k w hk

omit [XHost] in
/-- BLOCK and the REC member's first four words after the three stores over `pa_lps`'s result `ws1` (word
`q0 + 3` stored before the call). -/
theorem rc_blk_hd {x : Args} {ws ws1 : List (BitVec 64)} {tp tp1 q0 : Nat} {done : List CInfoH} {cv : CValH}
    {r : IndRecRec} {w0 w1 w2 v3 : BitVec 64}
    (hb : Blk x ws tp done) (hq0 : x.d.top + 1 + membersWords done = q0) (hq4 : q0 + 4 ≤ x.d.top + nW x)
    (hkeep : BlkKeep (ws.set (q0 + 3) v3) ws1 tp) (htp : tp ≤ tp1) (htp1 : tp1 ≤ x.d.bcap)
    (hlps : LpsAt ws1 tp1 tp cv.lps)
    (hw0 : w0.toNat = 3 + 256 * r.k.toNat)
    (hw1 : w1.toNat = cv.name + 2 ^ 32 * tp) (hname : @LT.lt Nat _ cv.name (2 ^ 32))
    (hw2 : w2.toNat = cv.type + 2 ^ 32 * r.rules.length) (htype : @LT.lt Nat _ cv.type (2 ^ 32))
    (hv3 : v3.toNat = (r.numParams + r.numMotives + r.numMinors + r.numIndices) +
      2 ^ 32 * (r.numParams + r.numMotives + r.numMinors))
    (hm32 : r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 32) :
    Blk x (((ws1.set (q0 + 1) w1).set (q0 + 2) w2).set q0 w0) tp1 done ∧
      RecHd x (((ws1.set (q0 + 1) w1).set (q0 + 2) w2).set q0 w0) tp1 q0 r cv := by
  have hb0 := hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb0
  have hl0 : (ws.set (q0 + 3) v3).length = ws.length := List.length_set ..
  have hl1 : ws1.length = x.d.bcap := hkeep.1.trans (hl0.trans h1)
  obtain ⟨e0, e1, e2, e3, el, hA3⟩ := rc_sets3 ws1 q0 w0 w1 w2 (by lia)
  have hA : Agree ws (((ws1.set (q0 + 1) w1).set (q0 + 2) w2).set q0 w0) tp q0 (x.d.top + nW x) :=
    Agree.trans (Agree.trans (Agree.set (Nat.le_add_right q0 3) (by lia) v3) (Agree.of_keep hkeep)
      (Nat.le_refl _) (Nat.le_refl _)) (hA3 tp _ hq4) (Nat.le_refl _) (Nat.le_refl _)
  have hk3 : ws1.getD (q0 + 3) 0#64 = v3 := by
    rw [hkeep.2 (q0 + 3) (by lia)]; exact getD_set_eq' (by lia)
  refine ⟨rc_blk_agree hb (by lia) (by rw [hq0]; exact hA) (el.trans (hkeep.1.trans hl0)) htp htp1, ?_, ?_, ?_,
    ?_, hm32, ?_⟩
  · rw [e0, hw0]
  · rw [e1, e2]
    refine ⟨by rw [hw1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hname], ?_, by rw [hw2]; lia⟩
    rw [hw1, show (cv.name + 2 ^ 32 * tp) / 2 ^ 32 = tp by lia]
    exact LpsAt.agree hlps (Nat.le_refl _) (hA3 tp1 tp (by lia)) (Nat.le_refl _)
  · rw [e2, hw2]; lia
  · rw [e3, hk3, hv3]
  · rw [e1, hw1, show (cv.name + 2 ^ 32 * tp) / 2 ^ 32 = tp by lia]; exact h4

omit [XHost] in
theorem rc_sp8 {a b : BitVec 64} (h : a = b - 40#64) : a - 8#64 = b - 48#64 := by subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The write cursor behind the four words of the member at word `p`. -/
theorem rc_r12 {a bb : BitVec 64} {p tp cap : Nat} (h : a.toNat = bb.toNat + 8 * p) (hp : p + 4 ≤ tp)
    (htp : tp ≤ cap) (hbb : bb.toNat + 8 * cap < 2 ^ 64) : a + 32#64 = bb + BitVec.ofNat 64 (8 * (p + 4)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h]; lia

set_option maxHeartbeats 4000000 in
theorem rc_last {k : Nat} (hk : XInfixAt code k)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (ws : List (BitVec 64)) (tp : Nat)
    (hjl : ¬ j < x.rcs.length) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.rc j ws tp) := by
  xenter hk
  obtain ⟨hc, hrl, hj, hbp, hbx, h12, types, ctors, rs, htypes, hctors, hrs, hmw, hblk⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, -⟩ := hacc
  have hrc := hin.rcs.1
  have hib := hin.ib64
  have hbxn : s.regs.rbx.toBitVec.toNat = x.ib.toNat + 8 * (x.oR + 15 * j) := by
    rw [hbx, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
  rw [← h14, ← h13, ← hsp]
  have hjn : j = x.rcs.length := by lia
  subst hjn
  xnorm
  refine Given.wpS_frame (A := s.regs.r13.toBitVec ↦₆₄* x.LR) (by xent) (fun F0 hF0 => ?_)
  xstep 3
  all_goals subst hF0
  · xcut (.decl ws tp)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl, types, ctors, rs, htypes,
        hctors, by simpa using hrs, by simp only [nW]; lia, hblk⟩
    · simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
      rw [← h14, ← h13, ← hsp]
      xsep hm
    · show 2 < 2 ^ 56 + 2 ^ 34 * (x.rcs.length - x.rcs.length); lia
  · exfalso; rename_i hb
    have : s.regs.rbp.toBitVec = 0#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; lia
    simp [this] at hb

set_option maxHeartbeats 8000000 in
theorem rc_mem {k : Nat} (hk : XInfixAt code k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (ws : List (BitVec 64)) (tp : Nat)
    (hjl : j < x.rcs.length) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.rc j ws tp) := by
  xenter hk
  obtain ⟨hc, hrl, hj, hbp, hbx, h12, types, ctors, rs, htypes, hctors, hrs, hmw, hblk⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, hNA⟩ := hacc
  have hrc := hin.rcs.1
  have hib := hin.ib64
  have hbxn : s.regs.rbx.toBitVec.toNat = x.ib.toNat + 8 * (x.oR + 15 * j) := by
    rw [hbx, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hLR' : RdOK s.regs.r13.toBitVec (8 * x.LR.length) := by rw [h13]; exact hLR
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hDA.1
  simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
  rw [← h14, ← h13, ← hsp]
  have hbl := hblk.1
  have hbb := hin.bb64
  have hrb := rc_rb_le x hjl
  have hnW := hblk.2.2.2.1
  have htpc := hblk.2.2.2.2.1
  have hmp : mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 ≤ x.d.top + nW x := by
    simp only [mpos, nW]; lia
  have h12n : s.regs.r12.toBitVec.toNat = x.d.bb.toNat + 8 * mpos x (x.tys.length + x.cts.length + j)
      (rulesBefore x j) := by
    rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hBBw : WrOK x.d.bb (8 * ws.length) := by rw [hbl, ← hin.decls.blen]; exact hDA.2.2
  have eI : ∀ (c : Nat) (e : BitVec 64), c < 15 → e.toNat = 8 * c →
      (s.regs.rbx.toBitVec + e - x.ib).toNat = 8 * (x.oR + 15 * j + c) :=
    fun c e hc he => Given.off_at hbxn he (by lia) hib
  have aI : ∀ (c : Nat) (e : BitVec 64), c < 15 → e.toNat = 8 * c → RdOK (s.regs.rbx.toBitVec + e) 8 :=
    fun c e hc he => Given.acc_at e hIW (eI c e hc he) (by lia)
  have c4 := aI 4 32#64 (by decide) rfl
  have c5 := aI 5 40#64 (by decide) rfl
  have c6 := aI 6 48#64 (by decide) rfl
  have c7 := aI 7 56#64 (by decide) rfl
  have c8 := aI 8 64#64 (by decide) rfl
  have c9 := aI 9 72#64 (by decide) rfl
  have c10 := aI 10 80#64 (by decide) rfl
  have c11 := aI 11 88#64 (by decide) rfl
  have c12 := aI 12 96#64 (by decide) rfl
  have c13 := aI 13 104#64 (by decide) rfl
  have c14 := aI 14 112#64 (by decide) rfl
  xnorm
  refine Given.wpS_frame (A := (x.d.bb ↦₆₄* ws) ∗ (x.ib ↦₆₄* x.IW)) (by xent) (fun F0 hF0 => ?_)
  xstep 3
  · exfalso; rename_i hb; rw [hb] at hbp; simp at hbp; lia
  refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 88#64 (by xent)
    (eI 11 88#64 (by decide) rfl) (by lia)) (fun g11 => ?_)
  xstep 1
  refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 80#64 (by xent)
    (eI 10 80#64 (by decide) rfl) (by lia)) (fun g10 => ?_)
  xstep 1
  refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 72#64 (by xent)
    (eI 9 72#64 (by decide) rfl) (by lia)) (fun g9 => ?_)
  xstep 2
  refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 64#64 (by xent)
    (eI 8 64#64 (by decide) rfl) (by lia)) (fun g8 => ?_)
  xstep 1
  xrun hk
  all_goals subst hF0
  · xend
    exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩,
      give_mem (by simp only [← SepProp.sepConj_assoc] at hm; exact hm)⟩
  rename_i hsh _ _ _
  have hRc := hin.rcs.2 j hjl
  obtain ⟨hcnt, off, hptr, hoff, hvals⟩ := hRc.lps
  obtain ⟨hrn, q, hqp, hqU, hRuAt⟩ := hin.rules j hjl
  have hI : ∀ c : Nat, c < 15 → ∀ e : BitVec 64, e.toNat = 8 * c →
      (s.regs.rbx.toBitVec + e - x.ib).toNat / 8 = x.oR + 15 * j + c := by
    intro c hc e he
    simp only [BitVec.toNat_sub, BitVec.toNat_add, he]; lia
  have i5 := hI 5 (by lia) 40#64 rfl
  have i6 := hI 6 (by lia) 48#64 rfl
  have i8 := hI 8 (by lia) 64#64 rfl
  have i9 := hI 9 (by lia) 72#64 rfl
  have i10 := hI 10 (by lia) 80#64 rfl
  have i11 := hI 11 (by lia) 88#64 rfl
  have q3 : (s.regs.r12.toBitVec + 24#64 - x.d.bb).toNat / 8 =
      mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 3 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  simp only [i5, i6, i8, i9, i10, i11, q3] at hsh ⊢
  have hcb := hin.counts.2.2 x.rcs[j] (List.getElem_mem hjl)
  have hP := hRc.numParams
  have hMo := hRc.numMotives
  have hMi := hRc.numMinors
  have hIx := hRc.numIndices
  simp only [wn] at hP hMo hMi hIx
  have hpre : (x.IW.getD (x.oR + 15 * j + 9) 0#64 + (x.IW.getD (x.oR + 15 * j + 10) 0#64 +
      x.IW.getD (x.oR + 15 * j + 11) 0#64)).toNat = x.rcs[j].numMinors + x.rcs[j].numMotives + x.rcs[j].numParams := by
    simp only [BitVec.toNat_add]; lia
  have hmaj : (x.IW.getD (x.oR + 15 * j + 8) 0#64 + (x.IW.getD (x.oR + 15 * j + 9) 0#64 +
      (x.IW.getD (x.oR + 15 * j + 10) 0#64 + x.IW.getD (x.oR + 15 * j + 11) 0#64))).toNat =
      x.rcs[j].numIndices + x.rcs[j].numMinors + x.rcs[j].numMotives + x.rcs[j].numParams := by
    simp only [BitVec.toNat_add]; lia
  have hm32 : x.rcs[j].numIndices + x.rcs[j].numMinors + x.rcs[j].numMotives + x.rcs[j].numParams < 2 ^ 32 := by
    have := congrArg BitVec.toNat hsh
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hmaj] at this
    lia
  have hv3 := w1_toNat hpre (by lia) (by rw [hmaj]; exact hm32)
  rw [hmaj] at hv3
  generalize ((x.IW.getD (x.oR + 15 * j + 9) 0#64 + (x.IW.getD (x.oR + 15 * j + 10) 0#64 +
      x.IW.getD (x.oR + 15 * j + 11) 0#64)) <<< 32 ||| (x.IW.getD (x.oR + 15 * j + 8) 0#64 +
      (x.IW.getD (x.oR + 15 * j + 9) 0#64 + (x.IW.getD (x.oR + 15 * j + 10) 0#64 +
        x.IW.getD (x.oR + 15 * j + 11) 0#64)))) = v3 at hv3 ⊢
  have hptr' : x.IW.getD (x.oR + 15 * j + 5) 0#64 = x.lb + BitVec.ofNat 64 (8 * off) := hptr
  have hcnt' : (x.IW.getD (x.oR + 15 * j + 6) 0#64).toNat = x.rcs[j].cv.levelParams.length := hcnt
  have hidl := ids_length (LW := x.LW) (off := off) (n := x.rcs[j].cv.levelParams.length) (by lia)
  have hb32 := hin.decls.bcap32
  have hSW : WrOK (t.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  rw [PaLps.words_split3 x.lb x.LW off x.rcs[j].cv.levelParams.length (by lia), WordList.ofNat_mul8]
  xcallHe hlps with (⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 3) v3) tp,
      (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩ : PaLps.Args) (frame := F)
  case hd => lia
  case hmem =>
    simp only [PaLps.lpsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells, DeclCells, dImg,
      hptr']
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 from rc_sp8 hsp]
    simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, hin.names.len, by simp only [dImg, List.length_set]; exact hbl, htpc, hb32, hin.cap32, hin.tab⟩
    simp only [callEntry, Reg64s.get64, Reg64s.set64, hcnt', hidl]
  case hacc =>
    refine ⟨⟨hS, hDA.2.1, ?_⟩, hNM, ?_, by simp only [callEntry, h14]; exact hNA⟩
    · show WrOK x.d.bb (8 * (ws.set _ v3).length); rw [List.length_set]; exact hBBw
    · simp only [callEntry, Reg64s.get64, Reg64s.set64, hptr', hidl]
      exact hLW.within (by
        rw [show x.lb + BitVec.ofNat 64 (8 * off) - x.lb = BitVec.ofNat 64 (8 * off) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          BitVec.toNat_ofNat]
        have := hin.lb64; lia)
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 from rc_sp8 hsp]
    exact ib_stk48 hstk
  case hend =>
    intro ra' a' s' hends hm'
    simp only [← SepProp.sepConj_assoc] at hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
      ib_kept_trans hkept hends.2.2.2.2⟩, give_mem hm'⟩))
  case hret =>
    intro s' _
    simp only [PaLps.lpsC]
    refine ib_wpS_lps (fun own hφ => ?_)
    obtain ⟨-, hrax, hk32, hroom, hidsb⟩ := hφ
    simp only [afterCall, dImg] at hrax hroom
    simp only [callEntry, Reg64s.get64, Reg64s.set64, IdCells, DeclCells, PaLps.lpsD, dImg, hptr']
    have hkeep := PaLps.lpsOut_keep ⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j)
      (rulesBefore x j) + 3) v3) tp, (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩
      (by simp only [dImg, List.length_set]; lia)
    have hBB' : WrOK x.d.bb (8 * (PaLps.lpsOut ⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j)
        (rulesBefore x j) + 3) v3) tp, (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩).length) := by
      rw [hkeep.1]; simp only [dImg, List.length_set]; exact hBBw
    have hlen' := hkeep.1
    dsimp only [dImg] at hkeep hBB' hlen'
    rw [List.length_set] at hlen'
    have hat := PaLps.lpsOut_at ⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j)
      (rulesBefore x j) + 3) v3) tp, (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩
      (by simp only [dImg, List.length_set]; lia) hk32
    have hmapM := PaLps.lps_mapM ⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j)
      (rulesBefore x j) + 3) v3) tp, (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩
      hin.names hidsb
    dsimp only at hmapM
    rw [ids_map hoff hvals] at hmapM
    have hcv := cv_ok hRc.name hRc.type hmapM
    dsimp only [dImg] at hat
    generalize hW : PaLps.lpsOut ⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j)
      (rulesBefore x j) + 3) v3) tp, (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩ = W
      at hBB' hlen' hkeep hat ⊢
    generalize PaLps.wN ⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j)
      (rulesBefore x j) + 3) v3) tp, (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩ = wN0
      at hroom hat ⊢
    generalize x.IW.getD (x.oR + 15 * j + 8) 0#64 + (x.IW.getD (x.oR + 15 * j + 9) 0#64 +
      (x.IW.getD (x.oR + 15 * j + 10) 0#64 + x.IW.getD (x.oR + 15 * j + 11) 0#64)) = c0 at ⊢
    have hL := rc_Box.mk (And.intro hrl (And.intro hj (And.intro hbp (And.intro hbx (And.intro htypes (And.intro hctors (And.intro hrs (And.intro hmw (And.intro hblk (And.intro hsp (And.intro h13 (And.intro h14 (And.intro h15 (And.intro hdf (And.intro hkept (And.intro hal (And.intro hstk (And.intro hin (And.intro hacc0 (And.intro hDA (And.intro hNM (And.intro hLR (And.intro hOW (And.intro hLW (And.intro hUW (And.intro hLR' (And.intro hS (And.intro hrb (And.intro hsh (And.intro hRc (And.intro hcnt (And.intro hptr (And.intro hoff (And.intro hvals (And.intro hrn (And.intro hqp (And.intro hqU (And.intro hRuAt (And.intro hI (And.intro i5 (And.intro i6 (And.intro i8 (And.intro i9 (And.intro i10 (And.intro i11 (And.intro q3 (And.intro hcb (And.intro hP (And.intro hMo (And.intro hMi (And.intro hIx (And.intro hpre (And.intro hmaj (And.intro hm32 (And.intro hv3 (And.intro hptr' (And.intro hcnt' (And.intro hidl (And.intro hb32 (And.intro hSW (And.intro hrax (And.intro hk32 (And.intro hroom (And.intro hidsb (And.intro hkeep (And.intro hat (And.intro hmapM (And.intro hcv (And.intro hW hBBw)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    clear hBBw hW hcv hmapM hat hkeep hidsb hroom hk32 hrax hSW hb32 hidl hcnt' hptr' hv3 hm32 hmaj hpre hIx hMi hMo hP hcb q3 i11 i10 i9 i8 i6 i5 hI hRuAt hqU hqp hrn hvals hoff hptr hcnt hRc hsh hrb hS hLR' hUW hLW hOW hLR hNM hDA hacc0 hin hstk hal hkept hdf h15 h14 h13 hsp hblk hmw hrs hctors htypes hbx hbp hj hrl
    xnorm
    refine Given.wpS_frame (A := (x.d.bb ↦₆₄* _) ∗ (x.ib ↦₆₄* x.IW)) (by xent) (fun F0 hF0 => ?_)
    xstep 1
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 56#64 (by xent)
      (eI 7 56#64 (by decide) rfl) (by lia)) (fun _ => ?_)
    xstep 2
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 104#64 (by xent)
      (eI 13 104#64 (by decide) rfl) (by lia)) (fun _ => ?_)
    xstep 3
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 112#64 (by xent)
      (eI 14 112#64 (by decide) rfl) (by lia)) (fun _ => ?_)
    xstep 2
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 32#64 (by xent)
      (eI 4 32#64 (by decide) rfl) (by lia)) (fun _ => ?_)
    xstep 4
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 96#64 (by xent)
      (eI 12 96#64 (by decide) rfl) (by lia)) (fun _ => ?_)
    xrun hk
    subst hF0
    obtain ⟨hrl, hj, hbp, hbx, htypes, hctors, hrs, hmw, hblk, hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin,
      hacc0, hDA, hNM, hLR, hOW, hLW, hUW, hLR', hS, hrb, hsh, hRc, hcnt, hptr, hoff, hvals, hrn, hqp, hqU, hRuAt,
      hI, i5, i6, i8, i9, i10, i11, q3, hcb, hP, hMo, hMi, hIx, hpre, hmaj, hm32, hv3, hptr', hcnt', hidl, hb32,
      hSW, hrax, hk32, hroom, hidsb, hkeep, hat, hmapM, hcv, hW, hBBw⟩ := hL.unbox
    subst hW
    have i4 := hI 4 (by lia) 32#64 rfl
    have i7 := hI 7 (by lia) 56#64 rfl
    have i12 := hI 12 (by lia) 96#64 rfl
    have i13 := hI 13 (by lia) 104#64 rfl
    have i14 := hI 14 (by lia) 112#64 rfl
    have q1 : (s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8 =
        mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have q2 : (s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8 =
        mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 2 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have q0 : (s.regs.r12.toBitVec - x.d.bb).toNat / 8 = mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) := by
      simp only [BitVec.toNat_sub]; lia
    have hn32 : @LT.lt Nat _ (wn x.IW (x.oR + 15 * j + 7)) (2 ^ 32) := rc_lt32 hin.names32 hRc.name
    have ht32 : @LT.lt Nat _ (wn x.IW (x.oR + 15 * j + 14)) (2 ^ 32) := rc_lt32 hin.exprs32 hRc.type
    have htp32 : tp < 2 ^ 32 := by
      have := hat.1; simp only [lpsWords] at this; lia
    have hw0 := rc_w0 (w := x.IW.getD (x.oR + 15 * j + 4) 0#64) hRc.k
    have hw1 := w1_toNat (w := x.IW.getD (x.oR + 15 * j + 7) 0#64) hrax htp32 hn32
    have hw2 := w1_toNat (a := x.IW.getD (x.oR + 15 * j + 13) 0#64) (w := x.IW.getD (x.oR + 15 * j + 14) 0#64)
      hrn (hrl j hjl) ht32
    have hP0 : x.d.top + 1 + membersWords (types ++ ctors ++ rs) =
        mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) := by
      rw [hmw]; simp only [mpos]; lia
    have hB := rc_blk_hd (cv := ⟨wn x.IW (x.oR + 15 * j + 7), PaLps.hsOf ⟨x.m, dImg x (ws.set (mpos x
        (x.tys.length + x.cts.length + j) (rulesBefore x j) + 3) v3) tp,
        (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩, wn x.IW (x.oR + 15 * j + 14)⟩)
      (r := x.rcs[j])
      hblk hP0 hmp hkeep (Nat.le_add_right tp wN0) hroom hat hw0 hw1 hn32 hw2 ht32 (by rw [hv3]; lia) (by lia)
    xcut (.ru j 0 q ((((PaLps.lpsOut ⟨x.m, dImg x (ws.set (mpos x (x.tys.length + x.cts.length + j)
        (rulesBefore x j) + 3) v3) tp, (x.LW.drop off).take x.rcs[j].cv.levelParams.length, x.p.names⟩).set (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 1)
        (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.oR + 15 * j + 7) 0#64)).set
        (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 2)
        (x.IW.getD (x.oR + 15 * j + 13) 0#64 <<< 32 ||| x.IW.getD (x.oR + 15 * j + 14) 0#64)).set
        (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j))
        (x.IW.getD (x.oR + 15 * j + 4) 0#64 * 256#64 ||| 3#64)) (tp + wN0))
    · refine ⟨⟨hsp, h13, h14, h15, (by first | rfl | exact hdf), hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl, hjl,
        Nat.zero_le _, hbp, hbx, ?_, ?_, hqU, hRuAt, ?_, types, ctors, rs, _, [], htypes, hctors, hrs, hcv, rfl, hmw,
        hB.1, hB.2, trivial⟩
      · simp only [i13]; simp only [wn] at hrn; lia
      · simp only [i12, hqp]
      · exact rc_r12 h12n (Nat.le_trans hmp hnW) htpc hbb
    · rw [rc_sp8 hsp] at hm
      simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg] at hm ⊢
      rw [← h14, ← h13, ← hsp]
      rw [PaLps.words_split3 x.lb x.LW off x.rcs[j].cv.levelParams.length (by lia), WordList.ofNat_mul8]
      simp only [i4, i7, i13, i14, q0, q1, q2] at hm
      xsep hm
    · simp only [List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
      have := hrl j hjl
      lia

set_option maxHeartbeats 400000 in
theorem r_rc {k : Nat} (hk : XInfixAt code k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (ws : List (BitVec 64)) (tp : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.rc j ws tp) := by
  by_cases hjl : j < x.rcs.length
  · exact rc_mem hk hlps x R ra t j ws tp hjl
  · exact rc_last hk x R ra t j ws tp hjl

end ConLecheX86.Prove.F1.PaIndBuild
