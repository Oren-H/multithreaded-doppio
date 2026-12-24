import ConLecheX86.F2.Prove.Env.InstallQuotRCb
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot
open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.Env.InstallQuot (b0 b4 b5 b6 b7 b8 b11 b12 D)

open ConLecheX86.Prove.Env.QuotAt (spineDoms recN recCI hit_parts)

variable [XHost]

attribute [local xnorm] putW_W64 rc_mod8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **Tail part t1**: the name-word test (`cl_reject` if the name is declared) and the room
test (`cl_exhausted` if ENV has no room for the CREC), then the obligation of t2. -/
theorem rc_t1 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64)
    (t : MachineData) (M : Nat) (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2)
    (vic : V.Img) (u : MachineData) (hlow : Low V x t u) (hsl : sl.length = 7)
    (hsl5 : sl.getD 5 0#64 = BitVec.ofNat 64 lp) (hrbx : u.regs.rbx.toBitVec.toNat = rhs) (hrhs : rhs < 2 ^ 32)
    (hlp32 : lp < 2 ^ 32) (hqa : quotAtHF2 x.st x.q x.cv = some (recCI x.q x.cv (x.wk.get .quotMkName) lp rhs, st'))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vic) (hvac : V.acc t.regs.r14.toBitVec vic)
    (hgr2 : Grow2 x.img img') (hx2 : x.st.Ext st') (hen2 : EnvRep st' (EnvV.ofT x.E x.wk) img' x.e)
    (hM : 2 ^ 80 ≤ M)
    (hBo : rcObB k V x R ra t M sl lp rhs st' img' vic u) :
    wpS
      (⸨prog|
      movl 8(%r12), %eax
      cmpl $0, 16(%r15,%rax,4)
      jne cl_reject
      movq 1112(%r14), %rsi
      movl 12(%r12), %eax
      leaq (%rsi,%rax,8), %rsi
      movl (%rsi), %r11d
      addq $2, %r11
      shrq %r11
      leaq 4(%r11), %r9
      addq $6, %r9
      movq 1264(%r14), %r10
      movq 1256(%r14), %rax
      subq %rax, %r10
      shrq $3, %r10
      cmpq %r9, %r10
      jb cl_exhausted
      movq %rax, %r10
      subq 1248(%r14), %r10
      shrq $3, %r10
      movq %r9, %rcx
      shlq $32, %rcx
      orq $6, %rcx
      movq %rcx, 0(%rax)
      leaq 6(%r10), %rcx
      shlq $32, %rcx
      movl 8(%r12), %edx
      orq %rdx, %rcx
      movq %rcx, 8(%rax)
      movl 16(%r12), %ecx
      movq %rcx, 16(%rax)
      movq %r13, %rcx
      shlq $32, %rcx
      orq %r13, %rcx
      movq %rcx, 24(%rax)
      leaq 6(%r10,%r11), %rdx
      movq %rdx, %rcx
      shlq $32, %rcx
      orq $1, %rcx
      movq %rcx, 32(%rax)
      movq $0, 40(%rax)
      leaq (%rax,%r11,8), %r8
      movl $1, %ecx
      shlq $32, %rcx
      movl 8240(%r14), %edi
      orq %rdi, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      leaq 2(%rdx), %rcx
      shlq $32, %rcx
      movl %ebx, %edi
      orq %rdi, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      movl $1, %ecx
      shlq $32, %rcx
      orq $2, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      movl 40(%rsp), %ecx
      movq %rcx, 48(%r8)
      leaq (%rax,%r9,8), %rcx
      movq %rcx, 1256(%r14)
      movl 8(%r12), %edx
      movl %r10d, 16(%r15,%rdx,4)
      movl (%rsi), %r8d
      addq $1, %r8
      xorl %r9d, %r9d⸩)
      (fun s' => Runs
        (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 +
          List.length b5 + List.length b6 + List.length b7 + List.length b8 + List.length b9 + List.length b10))
        s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      (fun a s' => Runs a s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      u
      (SepProp.Satisfies (memRegion (u.regs.rsp.toBitVec - 8#64) 8 ∗
        StoreCells2 u.regs.r15.toBitVec u.regs.r14.toBitVec img' ∗
        ((u.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗ ((u.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((u.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((u.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((u.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (u.regs.rsp.toBitVec ↦₆₄* sl) ∗
        ((V.cells u.regs.r14.toBitVec vic ∗ EnvCells u.regs.r14.toBitVec x.e ∗
          ((u.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr) ∗ X86WP.Heap.pointsToWords32 (u.regs.r14.toBitVec + 8192#64) x.hs ∗
          F1.Decl.DeclCells u.regs.r14.toBitVec x.d) ∗ R))) := by
  have hlow0 := hlow
  obtain ⟨hsp, ⟨h14, h15, hdf, hkept⟩, hal, hstk, hst, hacc, hq, hr, h12, h13⟩ := hlow0
  have hacc' := hacc
  rw [← h14, ← h15] at hacc
  have hsR : RdOK (u.regs.rsp.toBitVec - 8#64) 104 := by
    have := hstk.1
    rw [hsp, rc_stk_addr] at this
    exact this
  have hsW : WrOK (u.regs.rsp.toBitVec - 8#64) 104 := by
    have := hstk.2
    rw [hsp, rc_stk_addr] at this
    exact this
  obtain ⟨hsa0, hva0, hea, hda, hhs⟩ := hacc
  have hsa := StoreAcc2.of_grow hsa0 hgr2
  obtain ⟨hS4k, hBw, hTa, hTl, hTp⟩ := id hsa
  obtain ⟨heb, hob, hmb, hrb⟩ := hea
  obtain ⟨-, hdb, hbb⟩ := hda
  have hn5 : recN x.q ≤ 5 := by rcases hq with h | h <;> rw [h] <;> decide
  have hn4 : 4 ≤ recN x.q := by rcases hq with h | h <;> rw [h] <;> decide
  have hwf0 : x.st.WF := hst.img.wf
  have hrcd := hst.rcd
  rw [hr] at hrcd
  obtain ⟨hw0, ⟨hname, hlps, hty⟩, hw3⟩ := hrcd
  obtain ⟨pb, ps, -, hps, hdn, hdt⟩ := hit_parts hwf0 hst.hit
  obtain ⟨vn, hvn⟩ := rc_name_node hdn
  have hvn' := node_ext hx2 hvn
  have hnwl := name_word_lt hok' hvn'
  have hjl := hst.jlt
  have hdg := hst.dgeom
  have h12N : u.regs.r12.toBitVec.toNat = x.d.db.toNat + 32 * x.j := by
    rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  delta StoreCells2 EnvCells F1.Decl.DeclCells
  have hi1 : (u.regs.r12.toBitVec + 8#64 - x.d.db).toNat / 8 = 4 * x.j + 1 := by
    rw [h12]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [Handle] at hname hnwl
  have hnm32 : @LT.lt Nat _ x.cv.name (2 ^ 32) := by omega
  have hA : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64)) =
      BitVec.ofNat 64 x.cv.name := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine rc_wpS_append (a := (⸨prog|
      movl 8(%r12), %eax
      cmpl $0, 16(%r15,%rax,4)
      jne cl_reject
      movq 1112(%r14), %rsi
      movl 12(%r12), %eax
      leaq (%rsi,%rax,8), %rsi
      movl (%rsi), %r11d
      addq $2, %r11
      shrq %r11
      leaq 4(%r11), %r9
      addq $6, %r9
      movq 1264(%r14), %r10
      movq 1256(%r14), %rax
      subq %rax, %r10
      shrq $3, %r10
      cmpq %r9, %r10
      jb cl_exhausted⸩)) (b := rcPB) ?_
  xstep 1
  simp only [hi1, hA]
  xstep 2
  ·
    xend
    have hm2 : _ ⊨ anyHeap ∗ R := rc_any_of (by xent) hm
    exact rc_out_end GiveUp.reject h14 h15 hdf hkept hm2
  have hnw0 : nw img'.us x.cv.name = 0 := rc_nw0 hnm32 (by assumption)
  have hdecl : x.E.declared st' x.cv.name = false := rc_undeclared hen2 hvn' hnw0
  have hi12a : (u.regs.r12.toBitVec + 12#64 - x.d.db).toNat / 8 = 4 * x.j + 1 := by
    rw [h12]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hi12b : (u.regs.r12.toBitVec + 12#64 - x.d.db).toNat % 8 = 4 := by
    rw [h12]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo32 : lpsOff V x < 2 ^ 32 := by
    have := (x.d.dw.getD (4 * x.j + 1) 0#64).isLt
    unfold lpsOff
    omega
  have hloE : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64 >>> 32)) =
      BitVec.ofNat 64 (lpsOff V x) := by
    apply BitVec.eq_of_toNat_eq
    unfold lpsOff
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hrsi : x.d.bb + BitVec.ofNat 64 (lpsOff V x) * 8#64 = x.d.bb + BitVec.ofNat 64 (8 * lpsOff V x) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hlob : lpsOff V x + (x.cv.lps.length + 2) / 2 ≤ x.d.bw.length := by
    have h1 := hlps.1
    have h2 := hst.top_le
    unfold F1.Decl.lpsWords at h1
    unfold lpsOff
    omega
  xstep 2
  simp only [hi12a, hi12b, hloE]
  xstep 1
  simp only [hrsi]
  have hcnt0 : (x.d.bw.getD (lpsOff V x) 0#64).toNat % 2 ^ 32 = x.cv.lps.length := by
    have h1 := hlps.2.1
    unfold F1.Decl.u32At at h1
    unfold lpsOff
    simpa using h1
  have hp32 : x.cv.lps.length < 2 ^ 32 := by omega
  have hcnt := rc_cnt hlo32 hcnt0
  have hr11 := rc_half hp32
  have hetl := hen2.et_le
  have hcap := (Nat.le_of_lt hen2.ews_cap)
  have hebg := hen2.eb_geom
  have hr10 := rc_room hetl (by omega)
  xrun hk
  ·
    xend
    have hm2 : _ ⊨ anyHeap ∗ R := rc_any_of (by xent) hm
    exact rc_out_end GiveUp.exhausted h14 h15 hdf hkept hm2
  have hroom0 : ((BitVec.ofNat 64 (8 * x.e.ews.length) - BitVec.ofNat 64 (8 * x.e.et)) >>> 3).ult
      ((BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD ((BitVec.ofNat 64 (8 * lpsOff V x)).toNat / 8) 0#64)) +
        2#64) >>> 1 + 10#64) = false := by assumption
  rw [hcnt, hr11, hr10, BitVec.ofNat_add_ofNat, ult_ofNat_iff (by omega) (by omega)] at hroom0
  have hroom : (x.cv.lps.length + 2) / 2 + 10 ≤ x.e.ews.length - x.e.et := by
    have := of_decide_eq_false hroom0; omega
  have hwl2 : BitVec.ofNat 64 (x.cv.lps.length + 2) >>> 1 = BitVec.ofNat 64 ((x.cv.lps.length + 2) / 2) :=
    rc_shr1 (by omega)
  have hty32 : @LT.lt Nat _ x.cv.type (2 ^ 32) := (MkApp.kid_facts2 hst.img (by rw [hdt]; rfl)).2.2
  have hB : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 2) 0#64)) =
      BitVec.ofNat 64 x.cv.type := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  simp only [hcnt, hr10, BitVec.ofNat_add_ofNat, hwl2]
  refine wpS_nil (fun m hm => ?_)
  exact hBo ⟨hdecl, hroom, hp32, hnm32, hA, hB, hnwl, hcnt, hlob, hlo32⟩ _ _ _ _ _ _ m m
    (by delta rcMem StoreCells2 F1.Decl.DeclCells; xsep hm)

end ConLecheX86.F2.Prove.Env.InstallQuot
