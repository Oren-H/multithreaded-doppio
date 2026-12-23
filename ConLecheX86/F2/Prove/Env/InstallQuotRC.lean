import ConLecheX86.F2.Prove.Env.InstallQuotRCt1
import ConLecheX86.F2.Prove.Env.InstallQuotRCt2
import ConLecheX86.F2.Prove.Env.InstallQuotRCt3
import ConLecheX86.F2.Prove.Env.InstallQuotRCt4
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
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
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
open ConLecheX86.F2.Prove.Env.QuotAt (lamsM quotRuleM)

variable [XHost]

/-! ## The region -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **The rule's CREC**: from the lambda loop's exit (`rbp = 0`, the rhs in `rbx`) through
the name-word test, the room test, the CREC words, `S_ENV_TOP` and the name word, into the cut
`env_install_quot__rcopy`: the four parts composed. -/
theorem rc_tail {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64)
    (t : MachineData) (M : Nat) (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2)
    (vic : V.Img) (u : MachineData) (hlow : Low V x t u) (hsl : sl.length = 7)
    (hsl5 : sl.getD 5 0#64 = BitVec.ofNat 64 lp) (hrbx : u.regs.rbx.toBitVec.toNat = rhs) (hrhs : rhs < 2 ^ 32)
    (hlp32 : lp < 2 ^ 32) (hqa : quotAtHF2 x.st x.q x.cv = some (recCI x.q x.cv (x.wk.get .quotMkName) lp rhs, st'))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vic) (hvac : V.acc t.regs.r14.toBitVec vic)
    (hgr2 : Grow2 x.img img') (hx2 : x.st.Ext st') (hen2 : EnvRep st' (EnvV.ofT x.E x.wk) img' x.e)
    (hM : 2 ^ 80 ≤ M) :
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
          F1.Decl.DeclCells u.regs.r14.toBitVec x.d) ∗ R))) :=
  rc_t1 hk V x R ra t M sl lp rhs st' img' vic u hlow hsl hsl5 hrbx hrhs hlp32 hqa hok' hvok' hvac hgr2 hx2
      hen2 hM
    (rc_t2 hk V x R ra t M sl lp rhs st' img' vic u hlow hsl hsl5 hrbx hrhs hlp32 hqa hok' hvok' hvac hgr2 hx2
      hen2 hM
      (rc_t3 hk V x R ra t M sl lp rhs st' img' vic u hlow hsl hsl5 hrbx hrhs hlp32 hqa hok' hvok' hvac hgr2 hx2
      hen2 hM
        (rc_t4 hk V x R ra t M sl lp rhs st' img' vic u hlow hsl hsl5 hrbx hrhs hlp32 hqa hok' hvok' hvac hgr2 hx2
      hen2 hM)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **The region of `env_install_quot__lam`.** -/
theorem r_lam {k : Nat} (hk : XInfixAt code k) (hQ : QuotRecFact) (V : Tables2)
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) (hkeep : TablesKeep2 V)
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (lp l : Handle)
    (st6 stc : Store) (imgc : StoreImg2) (vic : V.Img) :
    (cuts V x R ra t).Region ((installQuotC V).Outcome ConLecheX86.Prove.Env.InstallQuot.D x R ra t)
      (.lam sl lp l st6 stc imgc vic) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨h14, h15, hdf, hkept⟩, hal, hstk, hst, hacc, hq, hr, h12, h13⟩, hsl, ds, p0, mm, hds, hp0, hhd,
    hsl5, hsld, hm1, hmn, hbp, hlm, hokc, hvokc, hvac, hgrc, hxc, hdcl, henc⟩ := hpre
  rw [rc_lowMem] at hmem ⊢
  rw [← h14, ← h15]
  have hacc' := hacc
  rw [← h14, ← h15] at hacc
  have hsR : RdOK (s.regs.rsp.toBitVec - 8#64) 104 := by
    have := hstk.1
    rw [hsp, rc_stk_addr] at this
    exact this
  have hsW : WrOK (s.regs.rsp.toBitVec - 8#64) 104 := by
    have := hstk.2
    rw [hsp, rc_stk_addr] at this
    exact this
  obtain ⟨hsa0, hva0, hea, hda, hhs⟩ := hacc
  have hsa := StoreAcc2.of_grow hsa0 hgrc
  obtain ⟨hS4k, hBw, hTa, hTl, hTp⟩ := id hsa
  obtain ⟨heb, hob, hmb, hrb⟩ := hea
  obtain ⟨-, hdb, hbb⟩ := hda
  have hn5 : recN x.q ≤ 5 := by rcases hq with h | h <;> rw [h] <;> decide
  have hn4 : 4 ≤ recN x.q := by rcases hq with h | h <;> rw [h] <;> decide
  have hwf0 : x.st.WF := hst.img.wf
  obtain ⟨hdsl, hdsd⟩ := rc_spine_dec hwf0 _ _ _ hds
  have hdc : (stc.decodeE (ds.getD (mm - 1) 0)).isSome := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hdsd (mm - 1) (by omega))
    rw [ConLecheX86.Link.decodeE_ext hxc he]; rfl
  have hbc : (stc.decodeE s.regs.rbx.toBitVec.toNat).isSome := by
    refine rc_lamsM_dec hlm hokc.wf (fun he _ => ?_)
    subst he
    obtain ⟨st5, b, ap, hmk⟩ := rc_head_lam hhd
    exact rc_dec_of_node hokc.wf (rc_intern_node (v := .e (.lam b ap)) hmk hokc.wf)
  have hd32 := (MkApp.kid_facts2 hokc hdc).2.2
  have hb32 := (MkApp.kid_facts2 hokc hbc).2.2
  have hsl' : sl.getD (mm - 1) 0#64 = BitVec.ofNat 64 (ds.getD (mm - 1) 0) := hsld (mm - 1) (by omega)
  have hbm1 : (s.regs.rbp.toBitVec - 1#64).toNat = mm - 1 := by
    rw [BitVec.toNat_sub, hbp]; simp only [BitVec.toNat_ofNat]; omega
  xrun hk
  rw [hbm1, hsl']
  xcallHe hlam with (⟨stc, imgc, ds.getD (mm - 1) 0, s.regs.rbx.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := fr)
  case hd => decide
  case hmem =>
    rw [rc_lamC_pre]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hokc, hdc, hbc, ?_, rfl⟩
    show (BitVec.ofNat 64 (ds.getD (mm - 1) 0)).toNat = ds.getD (mm - 1) 0
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have : ds.getD (mm - 1) 0 < 2 ^ 32 := hd32; omega)
  case hacc => exact hsa
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsR.within (by simp), hsW.within (by simp)⟩
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := hends
    subst ha
    have hm2 : s'.dmem ⊨ anyHeap ∗ R := rc_any_of (by xent) hm'
    exact Runs.done (Or.inl (rc_out_end (st := s') GiveUp.exhausted (h14'.trans h14) (h15'.trans h15) hdf'
      (kept_trans (c := s') hkept hk') hm2))
  case hret =>
    intro s' _
    rw [rc_lamC_post]
    refine rc_wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk0, hok', hgr'⟩ := hφ
    have hmk : stc.mkLam2 (ds.getD (mm - 1) 0) s.regs.rbx.toBitVec.toNat = some (s'.regs.rax.toBitVec.toNat, st') :=
      hmk0
    obtain ⟨ed, hed⟩ := Option.isSome_iff_exists.mp hdc
    obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hbc
    obtain ⟨hwf', hX', hdec'⟩ := ConLecheX86.Link.mkLam2_spec hokc.wf hed heb hmk
    have hlm' : lamsM st6 (ds.drop (mm - 1)) l = some (s'.regs.rax.toBitVec.toNat, st') := by
      rw [rc_drop_cons (by omega), show mm - 1 + 1 = mm by omega]
      exact rc_lamsM_cons hlm hmk
    have hvok' : V.ok st' img' vic := hkeep.lam hmk hokc hok' hgr' hvokc
    have hgr2 : Grow2 x.img img' := rc_grow_trans hgrc hgr'
    have hx2 : x.st.Ext st' := hxc.trans hX'
    have hd2 : st'.decl = x.st.decl := (intern_decl (v := .e (.lam _ _)) hmk).trans hdcl
    have hen2 : EnvRep st' (EnvV.ofT x.E x.wk) img' x.e :=
      envRep_intern (v := .e (.lam _ _)) hokc henc hmk (fun w h => by cases h) hgr'
    xrun hk
    ·
      have hnz : (s.regs.rbp.toBitVec - 1#64 == 0#64) = false := by assumption
      have hm2 : mm - 1 ≠ 0 := by
        intro h0; rw [← hbm1] at h0
        have : s.regs.rbp.toBitVec - 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      xcut (.lam sl lp l st6 st' img' vic)
      · exact ⟨⟨hsp, ⟨h14, h15, rfl, hkept⟩, hal, hstk, hst, hacc', hq, hr, h12, h13⟩, hsl, ds, p0, mm - 1, hds,
          hp0, hhd, hsl5, hsld, by omega, by omega, hbm1, hlm', hok', hvok', hvac, hgr2, hx2, hd2, hen2⟩
      · rw [h14, h15] at hm
        rw [rc_lowMem]
        xsep hm
      · show 2 ^ 80 + (s.regs.rbp.toBitVec - 1#64).toNat < 2 ^ 80 + s.regs.rbp.toBitVec.toNat
        rw [hbm1, hbp]; omega
    ·
      have hz : s.regs.rbp.toBitVec - 1#64 = 0#64 := by assumption
      have hmm : mm = 1 := by
        have h0 := hbm1
        rw [hz, BitVec.toNat_zero] at h0
        omega
      subst hmm
      have hdrop : List.drop (1 - 1) ds = ds := List.drop_zero
      rw [hdrop] at hlm'
      have hqr := rc_quotRuleM hhd hlm'
      have hqa : quotAtHF2 x.st x.q x.cv =
          some (recCI x.q x.cv (x.wk.get .quotMkName) lp s'.regs.rax.toBitVec.toNat, st') := by
        rw [hQ hst.img hst.wk hq hst.hit hds hp0, hqr]; rfl
      have hrhs : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' (by rw [hdec']; rfl)).2.2
      have hlp32 : @LT.lt Nat _ lp (2 ^ 32) := by
        obtain ⟨st1, h1⟩ := rc_head_lp hhd
        exact rc_intern_lt (v := .l (.param p0)) hwf0 h1
      exact rc_tail hk V x R ra t _ sl lp _ st' img' vic _
        ⟨hsp, ⟨h14, h15, rfl, hkept⟩, hal, hstk, hst, hacc', hq, hr, h12, h13⟩ hsl hsl5 rfl hrhs hlp32 hqa hok' hvok'
        hvac hgr2 hx2 hen2 (Nat.le_add_right _ _)

end ConLecheX86.F2.Prove.Env.InstallQuot
