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

open ConLecheX86.Prove.Env.QuotAt (spineDoms recN recCI)

variable [XHost]

attribute [local xnorm] putW_W64 rc_mod8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **Tail part t3**: the CREC words A .. A + 3 (the rule: maker name, rhs, level list),
`S_ENV_TOP` := top + 8 size, the name word := top, then the obligation of t4. -/
theorem rc_t3 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64)
    (t : MachineData) (M : Nat) (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2)
    (vic : V.Img) (u : MachineData) (hlow : Low V x t u) (hsl : sl.length = 7)
    (hsl5 : sl.getD 5 0#64 = BitVec.ofNat 64 lp) (hrbx : u.regs.rbx.toBitVec.toNat = rhs) (hrhs : rhs < 2 ^ 32)
    (hlp32 : lp < 2 ^ 32) (hqa : quotAtHF2 x.st x.q x.cv = some (recCI x.q x.cv (x.wk.get .quotMkName) lp rhs, st'))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vic) (hvac : V.acc t.regs.r14.toBitVec vic)
    (hgr2 : Grow2 x.img img') (hx2 : x.st.Ext st') (hen2 : EnvRep st' (EnvV.ofT x.E x.wk) img' x.e)
    (hM : 2 ^ 80 ≤ M)
    (hDo : rcObD k V x R ra t M sl lp rhs st' img' vic u) : rcObC k V x R ra t M sl lp rhs st' img' vic u := by
  intro hF vcx vdi v8 f dm
  obtain ⟨hdecl, hroom, hp32, hnm32, hA, hB, hnwl, hcnt, hlob, hlo32⟩ := hF
  obtain ⟨hsp, ⟨h14, h15, hdf, hkept⟩, hal, hstk, hst, hacc, hq, hr, h12, h13⟩ := id hlow
  have hacc0 := hacc
  rw [← h14, ← h15] at hacc0
  obtain ⟨hsa0, hva0, hea, hda, hhs⟩ := hacc0
  obtain ⟨heb, hob, hmb, hrb⟩ := hea
  obtain ⟨-, hdb, hbb⟩ := hda
  have hn5 : recN x.q ≤ 5 := by rcases hq with h | h <;> rw [h] <;> decide
  have hjl := hst.jlt
  have hdg := hst.dgeom
  have hetl := hen2.et_le
  have hcap := (Nat.le_of_lt hen2.ews_cap)
  have hebg := hen2.eb_geom
  have h12N : u.regs.r12.toBitVec.toNat = x.d.db.toNat + 32 * x.j := by
    rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hi1 : (u.regs.r12.toBitVec + 8#64 - x.d.db).toNat / 8 = 4 * x.j + 1 := by
    rw [h12]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsR : RdOK (u.regs.rsp.toBitVec - 8#64) 104 := by
    have := hstk.1
    rw [hsp, rc_stk_addr] at this
    exact this
  have hsW : WrOK (u.regs.rsp.toBitVec - 8#64) 104 := by
    have := hstk.2
    rw [hsp, rc_stk_addr] at this
    exact this
  have hsa := StoreAcc2.of_grow hsa0 hgr2
  obtain ⟨hS4k, hBw, hTa, hTl, hTp⟩ := id hsa
  obtain ⟨pb, ps, -, -, hdn, -⟩ := ConLecheX86.Prove.Env.QuotAt.hit_parts hst.img.wf hst.hit
  obtain ⟨vn, hvn⟩ := rc_name_node hdn
  have hWN : WrOK (u.regs.r15.toBitVec + BitVec.ofNat 64 x.cv.name * 4#64 + 16#64) 4 :=
    (hsa.nodes hok').nm (node_ext hx2 hvn) (by
      have hnw := name_word_lt hok' (node_ext hx2 hvn)
      rw [BitVec.toNat_ofNat]; have := hok'.wf2.cap_le; have := hok'.arena.len; simp only [Handle] at hnw; omega)
  have hH12 : 12 < x.hs.length := (hst.hok .quotMkName).1
  have hHv : (x.hs.getD 12 0#32).toNat = x.wk.get .quotMkName := (hst.hok .quotMkName).2
  have hwsl := rc_ews6_len x.e.ews x.e.et ((x.cv.lps.length + 2) / 2) x.cv.name x.cv.type (recN x.q)
  delta rcMem StoreCells2 F1.Decl.DeclCells
  refine rc_wpS_append (a := (⸨prog|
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
      movl %r10d, 16(%r15,%rdx,4)⸩)) (b := rcPD) ?_
  xstep 3
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (LitRes.rd_slot (hs := x.hs) (S := u.regs.r14.toBitVec) 8240 12 (by xent) hH12 rfl (by decide))
    (LitRes.acc_slot 8240 12 hhs hH12 rfl (by decide)))) WrM.reg32 ?_
  xnorm
  xstep 19
  simp only [hi1, hA]
  xstep 1
  refine wpS_nil (fun m hm => ?_)
  simp only [rc_r x.e.eb x.e.et x.cv.lps.length x.e.ews.length 48 hroom hetl hebg (by decide),
    rc_r x.e.eb x.e.et x.cv.lps.length x.e.ews.length 56 hroom hetl hebg (by decide),
    rc_r x.e.eb x.e.et x.cv.lps.length x.e.ews.length 64 hroom hetl hebg (by decide),
    rc_r x.e.eb x.e.et x.cv.lps.length x.e.ews.length 72 hroom hetl hebg (by decide),
    rc_v6 _ _ hHv, rc_v7 x.e.et x.cv.lps.length x.e.ews.length rhs _ hrbx hrhs hroom hetl hcap, rc_v8,
    rc_v9 _ lp hsl5 hlp32, rc_top, rc_nT _ hnm32, rc_s32] at hm
  rw [rc_setNW] at hm
  exact hDo ⟨hdecl, hroom, hp32, hnm32, hA, hB, hnwl, hcnt, hlob, hlo32⟩ _ _ _ _ _ _ _ _ m m
    (by delta rcMem rcEws StoreCells2 F1.Decl.DeclCells; dsimp only; xsep hm)

end ConLecheX86.F2.Prove.Env.InstallQuot
