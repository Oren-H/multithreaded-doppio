import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.PaIndBuildFactsL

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
/-- BLOCK after a TYPE member's four stores at `mpos x i 0`: the block with one more member. -/
theorem ty_blk {x : Args} {ws ws1 : List (BitVec 64)} {tp w i : Nat} {done : List CInfoH} {m : CInfoH}
    {v0 v1 v2 v3 : BitVec 64} (hil : i < x.tys.length) (hblk : Blk x ws tp done) (hmw : membersWords done = 4 * i)
    (hkeep : BlkKeep ws ws1 tp) (hmp : mpos x i 0 + 4 ≤ tp) (hTP : tp + w ≤ x.d.bcap)
    (hm : MemberAt ((((ws1.set (mpos x i 0 + 1) v1).set (mpos x i 0 + 2) v2).set (mpos x i 0 + 3) v3).set
      (mpos x i 0) v0) (tp + w) (mpos x i 0) m)
    (hlo : x.d.top + nW x ≤ v1.toNat / 2 ^ 32) :
    Blk x ((((ws1.set (mpos x i 0 + 1) v1).set (mpos x i 0 + 2) v2).set (mpos x i 0 + 3) v3).set (mpos x i 0) v0)
      (tp + w) (done ++ [m]) := by
  have hbl := hblk.1
  have hlen1 := hkeep.1
  have hpos : mpos x i 0 = x.d.top + 1 + membersWords done := by simp only [mpos, hmw]; lia
  have hle : mpos x i 0 + 4 ≤ x.d.top + nW x := by simp only [mpos, nW]; lia
  obtain ⟨e0, e1, e2, e3, elen, eA⟩ := sets4 ws1 (mpos x i 0) v0 v1 v2 v3 (by lia)
  rw [hpos] at e0 e1 e2 e3 elen eA hm hle ⊢
  exact Blk.step hblk (by lia) (Agree.trans (Agree.of_keep hkeep) (eA tp _ hle) (Nat.le_refl _) (Nat.le_refl _))
    (elen.trans hlen1) (by lia) hTP hm (by rw [e1]; exact hlo)

omit [XHost] in
/-- The TYPE member's words, as `MemberAt` reads them. -/
theorem ty_member {x : Args} {ws1 : List (BitVec 64)} {tp w i : Nat} {cv : CValH} {f : Option IndFlags}
    {v0 v1 v2 : BitVec 64} (hmp : mpos x i 0 + 4 ≤ tp) (hlen : mpos x i 0 + 3 < ws1.length)
    (h0 : v0.toNat = 1 + flagBits f) (h1n : v1.toNat % 2 ^ 32 = cv.name) (h1l : v1.toNat / 2 ^ 32 = tp)
    (h2 : v2.toNat = cv.type) (hat : LpsAt ws1 (tp + w) tp cv.lps) :
    MemberAt ((((ws1.set (mpos x i 0 + 1) v1).set (mpos x i 0 + 2) v2).set (mpos x i 0 + 3) 0#64).set
      (mpos x i 0) v0) (tp + w) (mpos x i 0) (CInfoH.indInfo cv { flags := f }) := by
  obtain ⟨e0, e1, e2, e3, _, eA⟩ := sets4 ws1 (mpos x i 0) v0 v1 v2 0#64 hlen
  refine ⟨by rw [e0]; exact h0, rfl, ⟨by rw [e1]; exact h1n, ?_, by rw [e2]; exact h2⟩, by rw [e3]; rfl⟩
  rw [e1, h1l]
  exact LpsAt.agree hat (Nat.le_refl _) (eA (tp + w) tp hmp) (Nat.le_refl _)

set_option maxHeartbeats 8000000 in
/-- The flags-present arm of `ty_tail`: w0 = 1 | 256 | 512 b1 | ... | 8192 b5, then the cut `.ty (i + 1)`. -/
theorem ty_flags_present {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat)
    (ws : List (BitVec 64)) (tp : Nat) (s : MachineData) (s' : MachineData) (off : Nat) (done : List CInfoH)
    (hs : List Handle) (ws1 : List (BitVec 64)) (w : Nat)
    (hrl : RulesLt x) (hbp : s.regs.rbp.toBitVec.toNat = x.tys.length - i)
    (hbx : s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)))
    (h12 : s.regs.r12.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * mpos x i 0))
    (hdone : List.mapM (tyInfo x.p x.w) (List.take i x.tys) = Except.ok done) (hmw : membersWords done = 4 * i)
    (hblk : Blk x ws tp done) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (h13 : s.regs.r13 = t.regs.rdi)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 48 t.regs.rsp.toBitVec) (hin : InOK x)
    (a1 : x.tys.length < 2 ^ 16) (a2 : x.cts.length < 2 ^ 16) (a3 : x.rcs.length < 2 ^ 16)
    (hacc0 : buildC.acc x t.noMem) (hIW : RdOK x.ib (8 * x.IW.length)) (hty : x.o + 20 * x.tys.length ≤ x.IW.length)
    (hib : x.ib.toNat + 8 * x.IW.length < 2 ^ 64) (hbxn : s.regs.rbx.toBitVec.toNat = x.ib.toNat + 8 * (x.o + 20 * i))
    (hS : WrOK s.regs.r14.toBitVec 4096) (hbl : ws.length = x.d.bcap) (hb32 : x.d.bcap ≤ 2 ^ 32)
    (hbb : x.d.bb.toNat + 8 * x.d.bcap < 2 ^ 64) (hil : i < x.tys.length)
    (hoff : off + x.tys[i].cv.levelParams.length ≤ x.LW.length)
    (hrax : s'.regs.rax.toBitVec.toNat = tp) (hmp : mpos x i 0 + 4 ≤ tp)
    (h12n : s.regs.r12.toBitVec.toNat = x.d.bb.toNat + 8 * mpos x i 0) (hBB : WrOK x.d.bb (8 * x.d.bw.length))
    (hbw : x.d.bw.length = x.d.bcap) (htpc : tp ≤ x.d.bcap) (hnW : x.d.top + nW x ≤ tp)
    (hI0 : (s.regs.rbx.toBitVec - x.ib).toNat / 8 = x.o + 20 * i)
    (hQ0 : (s.regs.r12.toBitVec - x.d.bb).toNat / 8 = mpos x i 0)
    (i10 : (s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8 = x.o + 20 * i + 10)
    (i14 : (s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8 = x.o + 20 * i + 14)
    (i15 : (s.regs.rbx.toBitVec + 120#64 - x.ib).toNat / 8 = x.o + 20 * i + 15)
    (i16 : (s.regs.rbx.toBitVec + 128#64 - x.ib).toNat / 8 = x.o + 20 * i + 16)
    (i17 : (s.regs.rbx.toBitVec + 136#64 - x.ib).toNat / 8 = x.o + 20 * i + 17)
    (i18 : (s.regs.rbx.toBitVec + 144#64 - x.ib).toNat / 8 = x.o + 20 * i + 18)
    (i19 : (s.regs.rbx.toBitVec + 152#64 - x.ib).toNat / 8 = x.o + 20 * i + 19)
    (q1 : (s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8 = mpos x i 0 + 1)
    (q2 : (s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8 = mpos x i 0 + 2)
    (q3 : (s.regs.r12.toBitVec + 24#64 - x.d.bb).toNat / 8 = mpos x i 0 + 3)
    (hnm32 : wn x.IW (x.o + 20 * i + 10) < 2 ^ 32) (htp32 : tp < 2 ^ 32)
    (hw1 : (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64).toNat =
      (x.IW.getD (x.o + 20 * i + 10) 0#64).toNat + 2 ^ 32 * tp)
    (hflg : wn x.IW (x.o + 20 * i) &&& 63488 = flagsMask x.tys[i])
    (hfI : OptBoolAt (wn x.IW (x.o + 20 * i + 15)) x.tys[i].isImpredicative)
    (hfK : OptBoolAt (wn x.IW (x.o + 20 * i + 16)) x.tys[i].isK)
    (hfP : OptBoolAt (wn x.IW (x.o + 20 * i + 17)) x.tys[i].hasProjections)
    (hfE : OptBoolAt (wn x.IW (x.o + 20 * i + 18)) x.tys[i].hasEta)
    (hfL : OptBoolAt (wn x.IW (x.o + 20 * i + 19)) x.tys[i].hasLargeElim)
    (hcv : cvH x.p (lpCv x.w x.tys[i].cv) =
      Except.ok { name := wn x.IW (x.o + 20 * i + 10), lps := hs, type := wn x.IW (x.o + 20 * i + 14) })
    (hkeep : BlkKeep ws ws1 tp) (hlen1 : ws1.length = ws.length) (hat : LpsAt ws1 (tp + w) tp hs)
    (hTP : tp + w ≤ x.d.bcap) (hW1 : 1 ≤ w)
    (hb : BitVec.setWidth 32 (x.IW.getD ((s.regs.rbx.toBitVec - x.ib).toNat / 8) 0#64) &&& 63488#32 = 63488#32) :
    ExitS (fun a s' => Runs a s' ((cuts x R ra t).Tgt (buildC.Outcome 48 x R ra t) (2 ^ 59 + (x.tys.length - i))))
    (Kraken.Labels.label! "pa_ind_build__ty")
    {
      regs :=
        {
          rax :=
            {
              toBitVec :=
                257#64 ||| x.IW.getD ((s.regs.rbx.toBitVec + 120#64 - x.ib).toNat / 8) 0#64 * 512#64 |||
                        x.IW.getD ((s.regs.rbx.toBitVec + 128#64 - x.ib).toNat / 8) 0#64 * 1024#64 |||
                      x.IW.getD ((s.regs.rbx.toBitVec + 136#64 - x.ib).toNat / 8) 0#64 * 2048#64 |||
                    x.IW.getD ((s.regs.rbx.toBitVec + 144#64 - x.ib).toNat / 8) 0#64 * 4096#64 |||
                  x.IW.getD ((s.regs.rbx.toBitVec + 152#64 - x.ib).toNat / 8) 0#64 * 8192#64 },
          rbx := { toBitVec := s.regs.rbx.toBitVec + 160#64 },
          rcx := { toBitVec := x.IW.getD ((s.regs.rbx.toBitVec + 152#64 - x.ib).toNat / 8) 0#64 * 8192#64 },
          rdx := s'.regs.rdx, rsi := s'.regs.rsi, rdi := s'.regs.rdi, rsp := s.regs.rsp,
          rbp := { toBitVec := s.regs.rbp.toBitVec - 1#64 }, r8 := s'.regs.r8, r9 := s'.regs.r9, r10 := s'.regs.r10,
          r11 := s'.regs.r11, r12 := { toBitVec := s.regs.r12.toBitVec + 32#64 }, r13 := s.regs.r13, r14 := s.regs.r14,
          r15 := s.regs.r15 },
      zmms := s'.zmms, status := Flags.sub s.regs.rbp.toBitVec 1#64, dmem := s'.dmem }
    (x.d.bb ↦₆₄*
          (((ws1.set ((s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8)
                        (s'.regs.rax.toBitVec <<< 32 |||
                          x.IW.getD ((s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8) 0#64)).set
                    ((s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8)
                    (x.IW.getD ((s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8) 0#64)).set
                ((s.regs.r12.toBitVec + 24#64 - x.d.bb).toNat / 8) 0#64).set
            ((s.regs.r12.toBitVec - x.d.bb).toNat / 8)
            (257#64 ||| x.IW.getD ((s.regs.rbx.toBitVec + 120#64 - x.ib).toNat / 8) 0#64 * 512#64 |||
                    x.IW.getD ((s.regs.rbx.toBitVec + 128#64 - x.ib).toNat / 8) 0#64 * 1024#64 |||
                  x.IW.getD ((s.regs.rbx.toBitVec + 136#64 - x.ib).toNat / 8) 0#64 * 2048#64 |||
                x.IW.getD ((s.regs.rbx.toBitVec + 144#64 - x.ib).toNat / 8) 0#64 * 4096#64 |||
              x.IW.getD ((s.regs.rbx.toBitVec + 152#64 - x.ib).toNat / 8) 0#64 * 8192#64) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          (IdCells s.regs.r14.toBitVec x.m ∗
              ((s.regs.r14.toBitVec + 1080#64) ↦₆₄ x.d.db ∗
                  (s.regs.r14.toBitVec + 1088#64) ↦₆₄ BitVec.ofNat 64 x.d.n ∗
                    (s.regs.r14.toBitVec + 1096#64) ↦₆₄ BitVec.ofNat 64 x.d.cap ∗
                      (s.regs.r14.toBitVec + 1112#64) ↦₆₄ x.d.bb ∗
                        (s.regs.r14.toBitVec + 1120#64) ↦₆₄ BitVec.ofNat 64 (tp + w) ∗
                          (s.regs.r14.toBitVec + 1128#64) ↦₆₄ BitVec.ofNat 64 x.d.bcap ∗ x.d.db ↦₆₄* x.d.dw) ∗
                (x.lb + BitVec.ofNat 64 (8 * off)) ↦₆₄* List.take x.tys[i].cv.levelParams.length (List.drop off x.LW) ∗
                  memRegion (s.regs.r14.toBitVec + 4040#64) 4) ∗
            (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                (t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec ∗
                  (t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                    (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec ∗
                      (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
              s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.d.top ∗
                (s.regs.r13.toBitVec ↦₆₄* x.LR ∗
                    (s.regs.r14.toBitVec + 824#64) ↦₆₄ x.ob ∗
                      x.ob ↦₆₄* x.OW ∗
                        x.ib ↦₆₄* x.IW ∗
                          (x.lb ↦₆₄* List.take off x.LW ∗
                              (x.lb + BitVec.ofNat 64 (8 * off) +
                                  BitVec.ofNat 64
                                    (8 * (List.take x.tys[i].cv.levelParams.length (List.drop off x.LW)).length)) ↦₆₄*
                                List.drop (off + x.tys[i].cv.levelParams.length) x.LW) ∗
                            x.ub ↦₆₄* x.UW) ∗
                  R).Satisfies := by
  have hmask : flagsMask x.tys[i] = 63488 := by
    rw [hI0] at hb
    exact hflg ▸ (mask32 (x.IW.getD (x.o + 20 * i) 0#64)).mp hb
  have optw : ∀ (j : Nat) (b : Bool), OptBoolAt (wn x.IW j) (some b) →
      x.IW.getD j 0#64 = BitVec.ofNat 64 b.toNat := by
    intro j b h
    apply BitVec.eq_of_toNat_eq
    simp only [OptBoolAt, wn] at h
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases b <;> simp)]
  obtain ⟨b1, b2, b3, b4, b5, e1, e2, e3, e4, e5, hf⟩ := flags_some hmask
  rw [e1] at hfI; rw [e2] at hfK; rw [e3] at hfP; rw [e4] at hfE; rw [e5] at hfL
  have h0 : (257#64 ||| x.IW.getD (x.o + 20 * i + 15) 0#64 * 512#64 |||
      x.IW.getD (x.o + 20 * i + 16) 0#64 * 1024#64 ||| x.IW.getD (x.o + 20 * i + 17) 0#64 * 2048#64 |||
      x.IW.getD (x.o + 20 * i + 18) 0#64 * 4096#64 ||| x.IW.getD (x.o + 20 * i + 19) 0#64 * 8192#64).toNat =
      1 + flagBits x.tys[i].flags := by
    rw [optw _ _ hfI, optw _ _ hfK, optw _ _ hfP, optw _ _ hfE, optw _ _ hfL, hf]
    exact w0_flags b1 b2 b3 b4 b5
  have hbl := hblk.1
  have hlenw : mpos x i 0 + 3 < ws1.length := by rw [hlen1, hbl]; lia
  have hlp : (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64).toNat / 2 ^ 32 = tp := by
    rw [hw1]; simp only [wn] at hnm32; lia
  have hn1 : (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64).toNat % 2 ^ 32 =
      wn x.IW (x.o + 20 * i + 10) := by
    rw [hw1]; simp only [wn] at hnm32 ⊢; lia
  have hty1 : tyInfo x.p x.w x.tys[i] = .ok (CInfoH.indInfo ⟨wn x.IW (x.o + 20 * i + 10), hs,
      wn x.IW (x.o + 20 * i + 14)⟩ { flags := x.tys[i].flags }) := by
    simp only [tyInfo, hcv]; rfl
  simp only [hQ0, i10, i14, i15, i16, i17, i18, i19, q1, q2, q3]
  xcut (.ty (i + 1) ((((ws1.set (mpos x i 0 + 1)
      (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64)).set
      (mpos x i 0 + 2) (x.IW.getD (x.o + 20 * i + 14) 0#64)).set (mpos x i 0 + 3) 0#64).set (mpos x i 0)
      (257#64 ||| x.IW.getD (x.o + 20 * i + 15) 0#64 * 512#64 |||
        x.IW.getD (x.o + 20 * i + 16) 0#64 * 1024#64 ||| x.IW.getD (x.o + 20 * i + 17) 0#64 * 2048#64 |||
        x.IW.getD (x.o + 20 * i + 18) 0#64 * 4096#64 ||| x.IW.getD (x.o + 20 * i + 19) 0#64 * 8192#64))
      (tp + w))
  · refine ⟨⟨hsp, h13, h14, h15, (by first | rfl | exact hdf), hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩,
      hrl, hil, ?_, ?_, ?_,
      done ++ [CInfoH.indInfo ⟨wn x.IW (x.o + 20 * i + 10), hs, wn x.IW (x.o + 20 * i + 14)⟩
        { flags := x.tys[i].flags }], mapM_take_succ hil hdone hty1, ?_, ?_⟩
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    · rw [hbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · rw [h12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mpos]; lia
    · rw [membersWords_append, hmw]; simp only [membersWords, ciWords]; lia
    · exact ty_blk hil hblk hmw hkeep hmp hTP
        (ty_member hmp hlenw h0 hn1 hlp (by simp only [wn]) hat) (by rw [hlp]; exact hnW)
  ·
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
    simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg] at hm ⊢
    rw [← h14, ← h13, ← hsp]
    rw [PaLps.words_split3 x.lb x.LW off x.tys[i].cv.levelParams.length (by lia), WordList.ofNat_mul8]
    xsep hm
  · lia

end ConLecheX86.Prove.F1.PaIndBuild
