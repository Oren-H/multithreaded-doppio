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
/-- **Tail part t2**: the CREC words 0-5 (`c0` size, `c1` name and list offset, `c2` type,
`c3` the counts, `c4` the rule offset, `c5` = 0), then the obligation of t3. -/
theorem rc_t2 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64)
    (t : MachineData) (M : Nat) (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2)
    (vic : V.Img) (u : MachineData) (hlow : Low V x t u) (hsl : sl.length = 7)
    (hsl5 : sl.getD 5 0#64 = BitVec.ofNat 64 lp) (hrbx : u.regs.rbx.toBitVec.toNat = rhs) (hrhs : rhs < 2 ^ 32)
    (hlp32 : lp < 2 ^ 32) (hqa : quotAtHF2 x.st x.q x.cv = some (recCI x.q x.cv (x.wk.get .quotMkName) lp rhs, st'))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vic) (hvac : V.acc t.regs.r14.toBitVec vic)
    (hgr2 : Grow2 x.img img') (hx2 : x.st.Ext st') (hen2 : EnvRep st' (EnvV.ofT x.E x.wk) img' x.e)
    (hM : 2 ^ 80 ≤ M)
    (hCo : rcObC k V x R ra t M sl lp rhs st' img' vic u) : rcObB k V x R ra t M sl lp rhs st' img' vic u := by
  intro hF vcx vdx vdi v8 v10 f dm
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
  have hi2 : (u.regs.r12.toBitVec + 16#64 - x.d.db).toNat / 8 = 4 * x.j + 2 := by
    rw [h12]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have het3 : BitVec.ofNat 64 (8 * x.e.et) >>> 3 = BitVec.ofNat 64 x.e.et := rc_shr3 (by omega)
  have hsa := StoreAcc2.of_grow hsa0 hgr2
  obtain ⟨hS4k, hBw, hTa, hTl, hTp⟩ := id hsa
  delta rcMem StoreCells2 F1.Decl.DeclCells
  refine rc_wpS_append (a := (⸨prog|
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
      movq $0, 40(%rax)⸩)) (b := rcPC) ?_
  xrun hk
  refine wpS_nil (fun m hm => ?_)
  simp only [rc_j0 x.e.et x.e.ews.length x.e.eb.toNat hetl hebg,
    rc_j x.e.et x.e.ews.length x.e.eb.toNat 8 hetl hebg, rc_j x.e.et x.e.ews.length x.e.eb.toNat 16 hetl hebg,
    rc_j x.e.et x.e.ews.length x.e.eb.toNat 24 hetl hebg, rc_j x.e.et x.e.ews.length x.e.eb.toNat 32 hetl hebg,
    rc_j x.e.et x.e.ews.length x.e.eb.toNat 40 hetl hebg, het3, hi1, hA, hi2, hB, rc_v0 _ hp32,
    rc_v1 x.e.et x.cv.lps.length x.e.ews.length x.cv.name hroom hetl hcap hnm32,
    rc_v3 _ _ h13 hn5, rc_v4 x.e.et x.cv.lps.length x.e.ews.length hroom hetl hcap] at hm
  rw [het3]
  exact hCo ⟨hdecl, hroom, hp32, hnm32, hA, hB, hnwl, hcnt, hlob, hlo32⟩ _ _ _ _ m m
    (by delta rcMem rcEws6 StoreCells2 F1.Decl.DeclCells; xsep hm)

end ConLecheX86.F2.Prove.Env.InstallQuot
