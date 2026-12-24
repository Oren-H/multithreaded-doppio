import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.PaIndBuildFactsL
import ConLecheX86.Prove.F1.PaIndBuildTyF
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
/-- The memory side of the cut `.ty (i + 1)` in the arm without flags: the memory after the four stores of the
member is the cut's `LMem` at the new block words and the new top. -/
theorem ty_mem_absent {x : Args} {R : SepProp} {ra : Int64} {t s : MachineData} {i tp w off : Nat}
    {ws1 : List (BitVec 64)} {a : BitVec 64} {m : DataMem} (hil : i < x.tys.length)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (h13 : s.regs.r13 = t.regs.rdi)
    (h14 : s.regs.r14 = t.regs.r14) (hoff : off + x.tys[i].cv.levelParams.length ≤ x.LW.length)
    (hQ0 : (s.regs.r12.toBitVec - x.d.bb).toNat / 8 = mpos x i 0)
    (i10 : (s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8 = x.o + 20 * i + 10)
    (i14 : (s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8 = x.o + 20 * i + 14)
    (q1 : (s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8 = mpos x i 0 + 1)
    (q2 : (s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8 = mpos x i 0 + 2)
    (q3 : (s.regs.r12.toBitVec + 24#64 - x.d.bb).toNat / 8 = mpos x i 0 + 3)
    (hm : m ⊨ (x.d.bb ↦₆₄*
          (((ws1.set ((s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8)
                        (a <<< 32 |||
                          x.IW.getD ((s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8) 0#64)).set
                    ((s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8)
                    (x.IW.getD ((s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8) 0#64)).set
                ((s.regs.r12.toBitVec + 24#64 - x.d.bb).toNat / 8) 0#64).set
            ((s.regs.r12.toBitVec - x.d.bb).toNat / 8) 1#64 ∗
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
                  R)) :
    m ⊨ LMem x t ra ((((ws1.set (mpos x i 0 + 1) (a <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64)).set
      (mpos x i 0 + 2) (x.IW.getD (x.o + 20 * i + 14) 0#64)).set (mpos x i 0 + 3) 0#64).set (mpos x i 0) 1#64)
      (tp + w) R := by
  rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
  simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg] at hm ⊢
  rw [← h14, ← h13, ← hsp]
  rw [PaLps.words_split3 x.lb x.LW off x.tys[i].cv.levelParams.length (by lia), WordList.ofNat_mul8]
  simp only [i10, i14, q1, q2, q3, hQ0] at hm
  xsep hm

set_option maxHeartbeats 8000000 in
/-- The TYPE member's stores after the `pa_lps` call, to the next cut (`.ty (i + 1)`): the goal of `r_ty` after the
call, stated apart so that its proof term is checked on its own. -/
theorem ty_tail {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat)
    (ws : List (BitVec 64)) (tp : Nat) (s : MachineData) {af : Bool} {s' : MachineData} (off : Nat) (done : List CInfoH)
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
    (hTP : tp + w ≤ x.d.bcap) (hW1 : 1 ≤ w) :
    wpS
    (⸨prog|
      shlq $32, %rax
      orq 80(%rbx), %rax
      movq %rax, 8(%r12)
      movq 112(%rbx), %rax
      movq %rax, 16(%r12)
      movq $0, 24(%r12)
      movl $1, %eax
      movq 0(%rbx), %rcx
      andl $63488, %ecx
      cmpl $63488, %ecx
      jne pa_ind_build__tyw0
      orq $256, %rax
      imulq $512, 120(%rbx), %rcx
      orq %rcx, %rax
      imulq $1024, 128(%rbx), %rcx
      orq %rcx, %rax
      imulq $2048, 136(%rbx), %rcx
      orq %rcx, %rax
      imulq $4096, 144(%rbx), %rcx
      orq %rcx, %rax
      imulq $8192, 152(%rbx), %rcx
      orq %rcx, %rax⸩)
    (fun s' =>
      Runs (Host.addrOf (k + List.length b_entry + List.length b_sum + List.length b_room + List.length b_ty)) s'
        ((cuts x R ra t).Tgt (buildC.Outcome 48 x R ra t) (2 ^ 59 + (x.tys.length - i))))
    (fun a s' => Runs a s' ((cuts x R ra t).Tgt (buildC.Outcome 48 x R ra t) (2 ^ 59 + (x.tys.length - i))))
    (afterCall
      {
        regs :=
          { rax := s.regs.rax, rbx := s.regs.rbx, rcx := s.regs.rcx, rdx := s.regs.rdx,
            rsi := { toBitVec := x.IW.getD ((s.regs.rbx.toBitVec + 72#64 - x.ib).toNat / 8) 0#64 },
            rdi := { toBitVec := x.lb + BitVec.ofNat 64 (8 * off) }, rsp := s.regs.rsp, rbp := s.regs.rbp,
            r8 := s.regs.r8, r9 := s.regs.r9, r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.r12,
            r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
        zmms := s.zmms, status := Flags.logic s.regs.rbp.toBitVec af, df := s.df, dmem := s.dmem }
      s')
    (memRegion (s.regs.rsp.toBitVec - 8) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8 - 0#64) 0 ∗
          (IdCells s.regs.r14.toBitVec x.m ∗
              ((s.regs.r14.toBitVec + 1080#64) ↦₆₄ x.d.db ∗
                  (s.regs.r14.toBitVec + 1088#64) ↦₆₄ BitVec.ofNat 64 x.d.n ∗
                    (s.regs.r14.toBitVec + 1096#64) ↦₆₄ BitVec.ofNat 64 x.d.cap ∗
                      (s.regs.r14.toBitVec + 1112#64) ↦₆₄ x.d.bb ∗
                        (s.regs.r14.toBitVec + 1120#64) ↦₆₄ BitVec.ofNat 64 (tp + w) ∗
                          (s.regs.r14.toBitVec + 1128#64) ↦₆₄ BitVec.ofNat 64 x.d.bcap ∗
                            x.d.db ↦₆₄* x.d.dw ∗ x.d.bb ↦₆₄* ws1) ∗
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
  have hlenw : mpos x i 0 + 3 < ws1.length := by rw [hlen1, hbl]; lia
  have hpos : mpos x i 0 = x.d.top + 1 + membersWords done := by simp only [mpos, hmw]; lia
  have hname32 : (x.IW.getD (x.o + 20 * i + 10) 0#64).toNat % 2 ^ 32 = wn x.IW (x.o + 20 * i + 10) := by
    simp only [wn] at hnm32 ⊢; lia
  have hlp : (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64).toNat / 2 ^ 32 = tp := by
    rw [hw1]; simp only [wn] at hnm32; lia
  have hn1 : (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64).toNat % 2 ^ 32 =
      wn x.IW (x.o + 20 * i + 10) := by
    rw [hw1]; simp only [wn] at hnm32 ⊢; lia
  have hty1 : tyInfo x.p x.w x.tys[i] = .ok (CInfoH.indInfo ⟨wn x.IW (x.o + 20 * i + 10), hs, wn x.IW (x.o + 20 * i + 14)⟩
      { flags := x.tys[i].flags }) := by
    simp only [tyInfo, hcv]; rfl
  have hq20 : x.o + 20 * i + 20 ≤ x.IW.length := by lia
  have hqI : ∀ c : Nat, c < 20 → x.o + 20 * i + c < x.IW.length := fun c hc => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) hq20
  have eI : ∀ (c : Nat) (e : BitVec 64), c < 20 → e.toNat = 8 * c → (s.regs.rbx.toBitVec + e - x.ib).toNat = 8 * (x.o + 20 * i + c) :=
    fun c e hc he => Given.off_at hbxn he (hqI c hc) hib
  have eI0 : (s.regs.rbx.toBitVec - x.ib).toNat = 8 * (x.o + 20 * i) := Given.off_at0 hbxn (hqI 0 (by decide)) hib
  have hqQ : ∀ c : Nat, c < 4 → mpos x i 0 + c < x.d.bcap := fun c hc =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (Nat.le_trans hmp htpc)
  have hqW : ∀ c : Nat, c < 4 → mpos x i 0 + c < ws1.length := by rw [hlen1, hbl]; exact hqQ
  have eQ : ∀ (c : Nat) (e : BitVec 64), c < 4 → e.toNat = 8 * c → (s.regs.r12.toBitVec + e - x.d.bb).toNat = 8 * (mpos x i 0 + c) :=
    fun c e hc he => Given.off_at h12n he (hqQ c hc) hbb
  have eQ0 : (s.regs.r12.toBitVec - x.d.bb).toNat = 8 * mpos x i 0 := Given.off_at0 h12n (hqQ 0 (by decide)) hbb
  have hBB' : WrOK x.d.bb (8 * x.d.bcap) := hbw ▸ hBB
  have a0 : RdOK s.regs.rbx.toBitVec 8 := RdOK.within hIW (by rw [eI0]; exact Nat.mul_le_mul_left 8 (hqI 0 (by decide)))
  have a10 : RdOK (s.regs.rbx.toBitVec + 80#64) 8 := Given.acc_at 80#64 hIW (eI 10 80#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqI 10 (by decide)))
  have a14 : RdOK (s.regs.rbx.toBitVec + 112#64) 8 := Given.acc_at 112#64 hIW (eI 14 112#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqI 14 (by decide)))
  have a15 : RdOK (s.regs.rbx.toBitVec + 120#64) 8 := Given.acc_at 120#64 hIW (eI 15 120#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqI 15 (by decide)))
  have a16 : RdOK (s.regs.rbx.toBitVec + 128#64) 8 := Given.acc_at 128#64 hIW (eI 16 128#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqI 16 (by decide)))
  have a17 : RdOK (s.regs.rbx.toBitVec + 136#64) 8 := Given.acc_at 136#64 hIW (eI 17 136#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqI 17 (by decide)))
  have a18 : RdOK (s.regs.rbx.toBitVec + 144#64) 8 := Given.acc_at 144#64 hIW (eI 18 144#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqI 18 (by decide)))
  have a19 : RdOK (s.regs.rbx.toBitVec + 152#64) 8 := Given.acc_at 152#64 hIW (eI 19 152#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqI 19 (by decide)))
  have b0 : WrOK s.regs.r12.toBitVec 8 := WrOK.within hBB' (by rw [eQ0]; exact Nat.mul_le_mul_left 8 (hqQ 0 (by decide)))
  have b1 : WrOK (s.regs.r12.toBitVec + 8#64) 8 := Given.wac_at 8#64 hBB' (eQ 1 8#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqQ 1 (by decide)))
  have b2 : WrOK (s.regs.r12.toBitVec + 16#64) 8 := Given.wac_at 16#64 hBB' (eQ 2 16#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqQ 2 (by decide)))
  have b3 : WrOK (s.regs.r12.toBitVec + 24#64) 8 := Given.wac_at 24#64 hBB' (eQ 3 24#64 (by decide) rfl)
    (Nat.mul_le_mul_left 8 (hqQ 3 (by decide)))
  refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 80#64 (by xent) (eI 10 80#64 (by decide) rfl)
    (hqI 10 (by decide))) (fun _ => ?_)
  xstep 2
  refine Given.wpS_wr (Given.wr_at (a := x.d.bb) (r := s.regs.r12.toBitVec) (ws := ws1)
    8#64 (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD ((s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8) 0#64) (by xent) (eQ 1 8#64 (by decide) rfl)
    (by simpa only [List.length_set] using hqW 1 (by decide))) (fun _ => ?_)
  xstep 1
  refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 112#64 (by xent) (eI 14 112#64 (by decide) rfl)
    (hqI 14 (by decide))) (fun _ => ?_)
  xstep 1
  refine Given.wpS_wr (Given.wr_at (a := x.d.bb) (r := s.regs.r12.toBitVec) (ws := ws1.set ((s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8) (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD ((s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8) 0#64))
    16#64 (x.IW.getD ((s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8) 0#64) (by xent) (eQ 2 16#64 (by decide) rfl)
    (by simpa only [List.length_set] using hqW 2 (by decide))) (fun _ => ?_)
  xstep 1
  refine Given.wpS_wr (Given.wr_at (a := x.d.bb) (r := s.regs.r12.toBitVec) (ws := (ws1.set ((s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8) (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD ((s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8) 0#64)).set ((s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8) (x.IW.getD ((s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8) 0#64))
    24#64 0#64 (by xent) (eQ 3 24#64 (by decide) rfl)
    (by simpa only [List.length_set] using hqW 3 (by decide))) (fun _ => ?_)
  xstep 2
  refine Given.wpS_rd (Given.rd_at0 (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) (by xent) eI0 (hqI 0 (by decide))) (fun _ => ?_)
  xstep 4
  ·
    refine Given.exit_wr (Given.wr_at0 (a := x.d.bb) (r := s.regs.r12.toBitVec)
      (ws := ((ws1.set ((s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8) (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD ((s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8) 0#64)).set ((s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8) (x.IW.getD ((s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8) 0#64)).set ((s.regs.r12.toBitVec + 24#64 - x.d.bb).toNat / 8) 0#64)
      1#64 (by xent) eQ0 (by simp only [List.length_set]; exact hqW 0 (by decide))) (fun hw0 => ?_)
    xrun hk
    rename_i hb
    have hne : flagsMask x.tys[i] ≠ 63488 := by
      intro h
      have := (mask32 (x.IW.getD (x.o + 20 * i) 0#64)).mpr (hflg.trans h)
      rw [hI0, this] at hb
      simp at hb
    have h0 : (1#64 : BitVec 64).toNat = 1 + flagBits x.tys[i].flags := by rw [flags_none hne]; rfl
    xcut (.ty (i + 1) ((((ws1.set (mpos x i 0 + 1) (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.o + 20 * i + 10) 0#64)).set
      (mpos x i 0 + 2) (x.IW.getD (x.o + 20 * i + 14) 0#64)).set (mpos x i 0 + 3) 0#64).set (mpos x i 0) 1#64) (tp + w))
    · refine ⟨⟨hsp, h13, h14, h15, rfl, ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2⟩, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl, hil, ?_, ?_, ?_,
        done ++ [CInfoH.indInfo ⟨wn x.IW (x.o + 20 * i + 10), hs, wn x.IW (x.o + 20 * i + 14)⟩
          { flags := x.tys[i].flags }], mapM_take_succ hil hdone hty1, ?_, ?_⟩
      · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      · rw [hbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · rw [h12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mpos]; lia
      · rw [membersWords_append, hmw]; simp only [membersWords, ciWords]; lia
      · exact ty_blk hil hblk hmw hkeep hmp hTP
          (ty_member hmp hlenw h0 hn1 hlp (by simp only [wn]) hat) (by rw [hlp]; exact hnW)
    · exact ty_mem_absent hil hsp h13 h14 hoff hQ0 i10 i14 q1 q2 q3 hm
    · lia
  · refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 120#64 (by xent) (eI 15 120#64 (by decide) rfl)
      (hqI 15 (by decide))) (fun _ => ?_)
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 128#64 (by xent) (eI 16 128#64 (by decide) rfl)
      (hqI 16 (by decide))) (fun _ => ?_)
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 136#64 (by xent) (eI 17 136#64 (by decide) rfl)
      (hqI 17 (by decide))) (fun _ => ?_)
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 144#64 (by xent) (eI 18 144#64 (by decide) rfl)
      (hqI 18 (by decide))) (fun _ => ?_)
    refine Given.wpS_rd (Given.rd_at (a := x.ib) (r := s.regs.rbx.toBitVec) (ws := x.IW) 152#64 (by xent) (eI 19 152#64 (by decide) rfl)
      (hqI 19 (by decide))) (fun _ => ?_)
    refine Given.wpS_wr (Given.wr_at0 (a := x.d.bb) (r := s.regs.r12.toBitVec)
      (ws := ((ws1.set ((s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8) (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD ((s.regs.rbx.toBitVec + 80#64 - x.ib).toNat / 8) 0#64)).set ((s.regs.r12.toBitVec + 16#64 - x.d.bb).toNat / 8) (x.IW.getD ((s.regs.rbx.toBitVec + 112#64 - x.ib).toNat / 8) 0#64)).set ((s.regs.r12.toBitVec + 24#64 - x.d.bb).toNat / 8) 0#64)
      (257#64 ||| x.IW.getD ((s.regs.rbx.toBitVec + 120#64 - x.ib).toNat / 8) 0#64 * 512#64 ||| x.IW.getD ((s.regs.rbx.toBitVec + 128#64 - x.ib).toNat / 8) 0#64 * 1024#64 ||| x.IW.getD ((s.regs.rbx.toBitVec + 136#64 - x.ib).toNat / 8) 0#64 * 2048#64 ||| x.IW.getD ((s.regs.rbx.toBitVec + 144#64 - x.ib).toNat / 8) 0#64 * 4096#64 ||| x.IW.getD ((s.regs.rbx.toBitVec + 152#64 - x.ib).toNat / 8) 0#64 * 8192#64)
      (by xent) eQ0 (by simp only [List.length_set]; exact hqW 0 (by decide))) (fun hw0 => ?_)
    xrun hk
    exact ty_flags_present hk x R ra t i ws tp s s' off done hs ws1 w hrl hbp hbx h12 hdone hmw hblk hsp h13
      h14 h15 hdf hkept hal hstk hin a1 a2 a3 hacc0 hIW hty hib hbxn hS hbl hb32 hbb hil hoff hrax hmp h12n
      hBB hbw htpc hnW hI0 hQ0 i10 i14 i15 i16 i17 i18 i19 q1 q2 q3 hnm32 htp32 hw1 hflg hfI hfK hfP hfE hfL
      hcv hkeep hlen1 hat hTP hW1 (by assumption)

set_option maxHeartbeats 8000000 in
theorem r_ty {k : Nat} (hk : XInfixAt code k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (ws : List (BitVec 64)) (tp : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.ty i ws tp) := by
  xenter hk
  obtain ⟨hc, hrl, hi, hbp, hbx, h12, done, hdone, hmw, hblk⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, hNA⟩ := hacc
  have hSW : WrOK (t.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  have hSW' : WrOK s.regs.rsp.toBitVec 8 := hSW.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hty := hin.tys.1
  have hib := hin.ib64
  have hlrl := hin.lrl
  have hbxn : s.regs.rbx.toBitVec.toNat = x.ib.toNat + 8 * (x.o + 20 * i) := by
    rw [hbx, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hLR' : RdOK s.regs.r13.toBitVec (8 * x.LR.length) := by rw [h13]; exact hLR
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hDA.1
  simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
  rw [← h14, ← h13, ← hsp]
  have hbl := hblk.1
  have hb32 := hin.decls.bcap32
  have hbb := hin.bb64
  by_cases hil : i < x.tys.length
  · have hTy := hin.tys.2 i hil
    obtain ⟨hcnt, off, hptr, hoff, hvals⟩ := hTy.lps
    have hptr' : x.IW.getD (x.o + 20 * i + 8) 0#64 = x.lb + BitVec.ofNat 64 (8 * off) := hptr
    have hcnt' : (x.IW.getD (x.o + 20 * i + 9) 0#64).toNat = x.tys[i].cv.levelParams.length := hcnt
    have hidx8 : (s.regs.rbx.toBitVec + 64#64 - x.ib).toNat / 8 = x.o + 20 * i + 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hidx9 : (s.regs.rbx.toBitVec + 72#64 - x.ib).toNat / 8 = x.o + 20 * i + 9 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hidl := ids_length (LW := x.LW) (off := off) (n := x.tys[i].cv.levelParams.length) (by lia)
    rw [PaLps.words_split3 x.lb x.LW off x.tys[i].cv.levelParams.length (by lia), WordList.ofNat_mul8]
    xrun hk
    · xcallHe hlps with (⟨x.m, dImg x ws tp, (x.LW.drop off).take x.tys[i].cv.levelParams.length, x.p.names⟩ :
        PaLps.Args) (frame := F)
      case hd => lia
      case hmem =>
        simp only [PaLps.lpsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells, DeclCells, dImg,
          hidx8, hptr']
        rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        refine ⟨?_, hin.names.len, hbl, hblk.2.2.2.2.1, hb32, hin.cap32, hin.tab⟩
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hidx9, hcnt', hidl]
      case hacc =>
        refine ⟨⟨hS, hDA.2.1, ?_⟩, hNM, ?_, by simp only [callEntry, h14]; exact hNA⟩
        · show WrOK x.d.bb (8 * ws.length); rw [hbl, ← hin.decls.blen]; exact hDA.2.2
        · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hidx8, hptr', hidl]
          exact hLW.within (by
            rw [show x.lb + BitVec.ofNat 64 (8 * off) - x.lb = BitVec.ofNat 64 (8 * off) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              BitVec.toNat_ofNat]
            have := hin.lb64; lia)
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact ib_stk48 hstk
      case hend =>
        intro ra' a' s' hends hm'
        simp only [← SepProp.sepConj_assoc] at hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
          ib_kept_trans hkept hends.2.2.2.2⟩, give_mem hm'⟩))
      case hret =>
        intro s' hres0
        simp only [PaLps.lpsC]
        refine ib_wpS_lps (fun own hφ => ?_)
        obtain ⟨-, hrax, hk32, hroom, hidsb⟩ := hφ
        simp only [afterCall, dImg] at hrax hroom
        have hmp : mpos x i 0 + 4 ≤ tp := by have := hblk.2.2.2.1; simp only [mpos, nW] at this ⊢; lia
        have h12n : s.regs.r12.toBitVec.toNat = x.d.bb.toNat + 8 * mpos x i 0 := by
          rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have hlo := (PaLps.lpsOut_keep ⟨x.m, dImg x ws tp, (x.LW.drop off).take x.tys[i].cv.levelParams.length,
          x.p.names⟩ (by simp only [dImg]; lia)).1
        simp only [dImg] at hlo
        have hBB : WrOK x.d.bb (8 * x.d.bw.length) := hDA.2.2
        have hbw := hin.decls.blen
        have htpc := hblk.2.2.2.2.1
        simp only [callEntry, Reg64s.get64, Reg64s.set64, IdCells, DeclCells, PaLps.lpsD, dImg, hidx8, hptr']
        have hnW := hblk.2.2.2.1
        have hnWe : nW x = 1 + 4 * (x.tys.length + x.cts.length + x.rcs.length) + 2 * rulesBefore x x.rcs.length :=
          rfl
        have hI : ∀ c : Nat, c < 20 → ∀ e : BitVec 64, e.toNat = 8 * c →
            (s.regs.rbx.toBitVec + e - x.ib).toNat / 8 = x.o + 20 * i + c := by
          intro c hc e he
          simp only [BitVec.toNat_sub, BitVec.toNat_add, he]; lia
        have hI0 : (s.regs.rbx.toBitVec - x.ib).toNat / 8 = x.o + 20 * i := by
          simp only [BitVec.toNat_sub]; lia
        have hQ : ∀ c : Nat, c < 4 → ∀ e : BitVec 64, e.toNat = 8 * c →
            (s.regs.r12.toBitVec + e - x.d.bb).toNat / 8 = mpos x i 0 + c := by
          intro c hc e he
          simp only [BitVec.toNat_sub, BitVec.toNat_add, he]; simp only [mpos] at h12n hmp ⊢; lia
        have hQ0 : (s.regs.r12.toBitVec - x.d.bb).toNat / 8 = mpos x i 0 := by
          simp only [BitVec.toNat_sub]; simp only [mpos] at h12n hmp ⊢; lia
        have i10 := hI 10 (by lia) 80#64 rfl
        have i14 := hI 14 (by lia) 112#64 rfl
        have i15 := hI 15 (by lia) 120#64 rfl
        have i16 := hI 16 (by lia) 128#64 rfl
        have i17 := hI 17 (by lia) 136#64 rfl
        have i18 := hI 18 (by lia) 144#64 rfl
        have i19 := hI 19 (by lia) 152#64 rfl
        have q1 := hQ 1 (by lia) 8#64 rfl
        have q2 := hQ 2 (by lia) 16#64 rfl
        have q3 := hQ 3 (by lia) 24#64 rfl
        have hmapM := PaLps.lps_mapM ⟨x.m, dImg x ws tp,
          List.take x.tys[i].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ hin.names hidsb
        dsimp only at hmapM
        rw [ids_map hoff hvals] at hmapM
        have hcv := cv_ok hTy.name hTy.type hmapM
        have hkeep := PaLps.lpsOut_keep ⟨x.m, dImg x ws tp,
          List.take x.tys[i].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ (by simp only [dImg]; lia)
        have hat := PaLps.lpsOut_at ⟨x.m, dImg x ws tp,
          List.take x.tys[i].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ (by simp only [dImg]; lia) hk32
        dsimp only [dImg] at hkeep hat hcv
        have hnm32 : wn x.IW (x.o + 20 * i + 10) < 2 ^ 32 := by
          have hn := hTy.name
          exact hin.names32 _ _ hn
        have hwN1 : 1 ≤ PaLps.wN ⟨x.m, dImg x ws tp,
            List.take x.tys[i].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ := by
          simp only [PaLps.wN, lpsWords]; lia
        dsimp only [dImg] at hwN1
        have htp32 : tp < 2 ^ 32 := by lia
        have hw1 := w1_toNat hrax htp32 hnm32
        have hlen1 := hkeep.1
        have hTP := hroom
        have hW1 := hwN1
        have hflg := hTy.flags
        have hfI := hTy.isImpredicative
        have hfK := hTy.isK
        have hfP := hTy.hasProjections
        have hfE := hTy.hasEta
        have hfL := hTy.hasLargeElim
        have hname := hTy.name
        have htype := hTy.type
        generalize hHS : PaLps.hsOf (⟨x.m, { x.d with bw := ws, top := tp }, List.take x.tys[i].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ : PaLps.Args) = hs at hcv hat
        generalize hWS : PaLps.lpsOut (⟨x.m, { x.d with bw := ws, top := tp }, List.take x.tys[i].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ : PaLps.Args) = ws1 at hkeep hat hlo hlen1 ⊢
        generalize hWN : PaLps.wN (⟨x.m, { x.d with bw := ws, top := tp }, List.take x.tys[i].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ : PaLps.Args) = w at hat hTP hW1 ⊢
        clear hmapM hidsb hI hQ hvals hroom hwN1 hHS hWS hWN hres0 hlo hk32 hidl hTy
        exact ty_tail hk x R ra t i ws tp s off done hs ws1 w hrl hbp hbx h12 hdone hmw hblk hsp h13 h14 h15 hdf
          hkept hal hstk hin a1 a2 a3 hacc0 hIW hty hib hbxn hS hbl hb32 hbb hil hoff hrax hmp h12n hBB hbw htpc hnW
          hI0 hQ0 i10 i14 i15 i16 i17 i18 i19 q1 q2 q3 hnm32 htp32 hw1 hflg hfI hfK hfP hfE hfL hcv hkeep hlen1 hat hTP
          hW1
    · exfalso; rename_i hb; rw [hb] at hbp; simp at hbp; lia
  · have hin' : i = x.tys.length := by lia
    subst hin'
    xstep 3
    rotate_left
    · exfalso; rename_i hb
      have : s.regs.rbp.toBitVec = 0#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; lia
      simp [this] at hb
    · xrun hk
      xcut (.ct 0 ws tp)
      · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl, Nat.zero_le _,
          by simp only [hin.w5, BitVec.toNat_ofNat]; lia, by simp, h12,
          done, [], by simpa using hdone, rfl, by simpa using hmw, by simpa using hblk⟩
      · simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
        rw [← h14, ← h13, ← hsp]
        xsep hm
      · show 2 ^ 58 + (x.cts.length - 0) < 2 ^ 59 + (x.tys.length - x.tys.length); lia

end ConLecheX86.Prove.F1.PaIndBuild
