import ConLecheX86.Hand.Memo.WkLookBase
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn.Look
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn.Key (KArgs KOut Second lookKC askKC KLookOnly KAskRuns wkOK_take)

variable [XHost]

/-! ## The cuts -/

inductive LCut
  | entry | first (j : Nat) | tree (w : WkSt) | look (w : WkSt) (m k : Nat) | down (w : WkSt) (e k : Nat) | new (w : WkSt) (m : Nat) | index (w : WkSt) (m : Nat) | found (w : WkSt) (e : Nat)
  | take (w : WkSt) (j : Nat) | ftake (j : Nat) | ffound (j : Nat) | ffree (w : WkSt) (j : Nat) | fshort (w : WkSt) (j : Nat) | fspent (w : WkSt) | none (w : WkSt)

def lcuts (x : KArgs) (w0 : WkSt) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts LCut where
  lab
    | .entry => "wk_look"
    | .first _ => "wk_look__first"
    | .tree _ => "wk_look__tree"
    | .look _ _ _ => "wk_look__at"
    | .down _ _ _ => "wk_look__down"
    | .new _ _ => "wk_look__new"
    | .index _ _ => "wk_look__index"
    | .found _ _ => "wk_look__found"
    | .take _ _ => "wk_look__take"
    | .ftake _ => "wk_look__first_take"
    | .ffound _ => "wk_look__first_found"
    | .ffree _ _ => "wk_look__first_free"
    | .fshort _ _ => "wk_look__first_short"
    | .fspent _ => "wk_look__first_spent"
    | .none _ => "wk_look__none"
  pre
    | .entry => fun s => s = t
    | .first j => fun s => LRegs 0#64 x t s ∧ LKeep t s ∧ j < 16384 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * j) ∧ Cnt s
    | .tree w => fun s => LRegs 0#64 x t s ∧ LKeep t s ∧ Fit x w
    | .look w m k => fun s => LRegs 16#64 x t s ∧ Fit x w ∧ Ents t s ∧ Bits k s ∧ m < 2 * wkNodes ∧ s.regs.rdi.toBitVec = ndA t.regs.r14.toBitVec m
    | .down w e k => fun s => LRegs 16#64 x t s ∧ Fit x w ∧ Ents t s ∧ Bits k s ∧ e < 8388608 ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * e)
    | .new w m => fun s => LRegs 16#64 x t s ∧ Fit x w ∧ Ents t s ∧ m < 2 * wkNodes ∧ s.regs.rdi.toBitVec = ndA t.regs.r14.toBitVec m
    | .index w m => fun s => LRegs 16#64 x t s ∧ Fit x w ∧ Ents t s ∧ m < 2 * wkNodes ∧ s.regs.rdi.toBitVec = ndA t.regs.r14.toBitVec m
    | .found w e => fun s => LRegs 16#64 x t s ∧ Fit x w ∧ Ents t s ∧ e < 8388608 ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * e) ∧ Hit x w (16384 + e)
    | .take w j => fun s => LRegs 0#64 x t s ∧ s.regs.rdi = t.regs.rdi ∧ Fit x w ∧ WkPlace j ∧ s.regs.rcx.toBitVec = wkOff j
    | .ftake j => fun s => LRegs 0#64 x t s ∧ s.regs.rdi = t.regs.rdi ∧ j < 16384 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * j)
    | .ffound j => fun s => LRegs 0#64 x t s ∧ LKeep t s ∧ j < 16384 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * j) ∧ Hit x x.c.wk j
    | .ffree w j => fun s => LRegs 0#64 x t s ∧ s.regs.rdi = t.regs.rdi ∧ Fit x w ∧ j < 16384 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * j)
    | .fshort w j => fun s => LRegs 0#64 x t s ∧ LKeep t s ∧ Fit x w ∧ j < 16384 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * j) ∧ Hit x w j
    | .fspent w => fun s => LRegs 0#64 x t s ∧ LKeep t s ∧ Fit x w
    | .none w => fun s => LRegs 16#64 x t s ∧ Fit x w ∧ Ents t s
  mem
    | .entry => fun _ => Satisfies (LMem x R ra t w0)
    | .tree w => fun _ => Satisfies (LMem x R ra t w)
    | .take w _ => fun _ => Satisfies (LMem x R ra t w)
    | .ffree w _ => fun _ => Satisfies (LMem x R ra t w)
    | .fshort w _ => fun _ => Satisfies (LMem x R ra t w)
    | .fspent w => fun _ => Satisfies (LMem x R ra t w)
    | .look w _ _ => fun _ => Satisfies (FMem x R ra t w)
    | .down w _ _ => fun _ => Satisfies (FMem x R ra t w)
    | .new w _ => fun _ => Satisfies (FMem x R ra t w)
    | .index w _ => fun _ => Satisfies (FMem x R ra t w)
    | .found w _ => fun _ => Satisfies (FMem x R ra t w)
    | .none w => fun _ => Satisfies (FMem x R ra t w)
    | _ => fun _ => Satisfies (LMem x R ra t x.c.wk)
  meas
    | .entry => fun _ => 2 ^ 34
    | .first _ => fun s => 1000 + s.regs.rax.toBitVec.toNat
    | .tree _ => fun _ => 1000
    | .look _ _ k => fun _ => 10 * k + 20
    | .down _ _ k => fun _ => 10 * k + 15
    | .new _ _ => fun _ => 10
    | .index _ _ => fun _ => 9
    | .found _ _ => fun _ => 5
    | .take _ _ => fun _ => 2
    | .ftake _ => fun _ => 4
    | .ffree _ _ => fun _ => 3
    | .ffound _ => fun _ => 2
    | .fshort _ _ => fun _ => 1
    | .fspent _ => fun _ => 1
    | .none _ => fun _ => 3

variable {x : KArgs} {w0 : WkSt} {R : SepProp} {ra : Int64} {t : MachineData}

theorem l_ret {st : MachineData} {w : WkSt} (hdf : st.df = false) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hsv : Kraken.X64.SysV.SavedRegs t st)
    (hdi : st.regs.rdi = t.regs.rdi) (hdx : st.regs.rdx = t.regs.rdx) (ho : KOut x t st w) (hm : st.dmem ⊨ LMem x R ra t w) : lookKC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsv, ?_⟩, Kept.intro, ⟨hdi, hdx⟩⟩
  refine sysv_ret_mem (by decide) (Satisfies.mono ?_ hm)
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))
  show _ ⊢ ∃∗ w' : WkSt, ⌜KOut x t.noMem st.noMem w'⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w')
  have ho' : KOut x t.noMem st.noMem w := ⟨ho.ok, ho.inv, ho.hit, ho.mark, ho.place⟩
  refine entails_trans (SepProp.pure_intro ho') ?_
  exact sepExists_intro (P := fun w' => ⌜KOut x t.noMem st.noMem w'⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w')) w

theorem out_none {s : MachineData} {w : WkSt} (hax : s.regs.rax.toBitVec = 0#64) (hcx : s.regs.rcx = t.regs.rcx) (hF : Fit x w) : KOut x t s w :=
  ⟨hF.ok, hF.inv, fun h => absurd hax h, hF.mark, fun _ => .inl hcx⟩

def tookK (Q : BitVec 64 → BitVec 32 → Prop) (key : BitVec 64) (c : NumSt) : KArgs := ⟨Q, key, setWk c { c.wk with took := BitVec.setWidth 64 (numW c.num) }⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) {Q : BitVec 64 → BitVec 32 → Prop} {key : BitVec 64} {c : NumSt} (hargs : lookKC.args (tookK Q key c) t.noMem)
    (hacc : lookKC.acc (tookK Q key c) t.noMem) (hdf : t.df = false) : (lcuts (tookK Q key c) c.wk R ra t).Region (lookKC.Outcome 16 (tookK Q key c) R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hok, hN, hinv, hkl, hdx⟩ := id hargs
  replace hS : WrOK s.regs.r14.toBitVec 4096 := hS
  have hst := lregs0 (x := tookK Q key c) hdf
  have hF : Fit (tookK Q key c) (tookK Q key c).c.wk := ⟨hok.wk, hinv, rfl, rfl⟩
  simp only [LMem, NumCells, WkCells, wkHints, setWk, tookK]
  xrun hk
  · xcut (.tree (tookK Q key c).c.wk)
    · exact ⟨hst _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨rfl, rfl⟩, hF⟩
    · show _ ⊨ LMem (tookK Q key c) R ra s (tookK Q key c).c.wk
      simp only [LMem, NumCells, WkCells, wkHints, setWk, tookK]
      xsep hm
  · obtain ⟨j, hj, hE⟩ := mask_first (BitVec.setWidth 32 ((15485907386659405203#64 * s.regs.rdx.toBitVec) >>> 46))
    xcut (.first j)
    · refine ⟨hst _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨rfl, rfl⟩, hj, hE, ?_⟩
      show 1 ≤ (64#64 : BitVec 64).toNat ∧ (64#64 : BitVec 64).toNat < 2 ^ 32
      exact ⟨by decide, by decide⟩
    · show _ ⊨ LMem (tookK Q key c) R ra s (tookK Q key c).c.wk
      simp only [LMem, NumCells, WkCells, wkHints, setWk, tookK]
      xsep hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem r_first {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hargs : lookKC.args x t.noMem) (hacc : lookKC.acc x t.noMem) (j : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.first j) := by
  xenter hk
  obtain ⟨hL, hK, hj, h9, hC⟩ := hpre
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hok, hN, hinv, hkl, hdx⟩ := id hargs
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  replace hdx : t.regs.rdx.toBitVec = x.key := hdx
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  have hF : Fit x x.c.wk := ⟨hok.wk, hinv, rfl, rfl⟩
  obtain ⟨hpl, hAd, -⟩ := place_first hj
  have hAd := hAd t.regs.r14.toBitVec
  obtain ⟨k1, k2, k3, k4⟩ := slot_oks hA hpl hAd
  obtain ⟨G, hGG⟩ : ∃ G, LMem x R ra t x.c.wk ⊢ WkCells t.regs.r14.toBitVec x.c.wk ∗ G := by
    simp only [LMem, NumCells]; exact ⟨_, by xent⟩
  obtain ⟨m1, m2, m3, -⟩ := slot_reads hGG (hpl.slot hok.wk) hAd
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = LMem x R ra t x.c.wk := ⟨_, rfl⟩
  have hback : LMem x R ra t x.c.wk ⊢ Q := Entails.of_eq hQ.symm
  clear k3 hGG
  rw [BitVec.add_assoc (t.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j))] at k2 k4 m1 m3
  simp only [LMem, NumCells, WkCells, wkHints, setWk] at m1 m2 m3 hback ⊢
  rw [← h14, ← h9] at k1 k2 k4 m1 m2 m3
  rw [← h14] at hS hback ⊢
  xstep 1
  refine X86WP.wpS_cmp (X86WP.RdM.mem addr_one m1 k4) (X86WP.OpRdM.rm X86WP.RdM.reg32) ?_
  xnorm
  xstep 1
  · xcut (.ftake j)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hK.rdi, hj, h9⟩
    · show _ ⊨ LMem x R ra t x.c.wk; rw [← hQ]; exact Satisfies.mono hback hm
    · show 4 < 1000 + s.regs.rax.toBitVec.toNat; omega
  rename_i ht
  refine X86WP.wpS_cmp (X86WP.RdM.mem addr_one m2 k1) (X86WP.OpRdM.rm X86WP.RdM.reg64) ?_
  xnorm
  xstep 1
  · rename_i hkey
    xcut (.ffound j)
    · refine ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨hK.rdi, hK.rcx⟩, hj, h9, ?_, ?_⟩
      · rw [ht, hL.r10]; simp
      · rw [hkey, hL.rdx]; exact hdx
    · show _ ⊨ LMem x R ra t x.c.wk; rw [← hQ]; exact Satisfies.mono hback hm
    · show 2 < 1000 + s.regs.rax.toBitVec.toNat; omega
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem addr_one m3 k2)) X86WP.WrM.reg32 ?_
  xnorm
  xstep 4
  · xcut (.ftake j)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hK.rdi, hj, h9⟩
    · show _ ⊨ LMem x R ra t x.c.wk; rw [← hQ]; exact Satisfies.mono hback hm
    · show 4 < 1000 + s.regs.rax.toBitVec.toNat; omega
  obtain ⟨hx1, hx2⟩ := id hC
  have h1 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = s.regs.rax.toBitVec.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx2]
  xstep 4
  · rename_i hne
    have h2 : s.regs.rax.toBitVec.toNat ≠ 1 := fun e =>
      absurd (BitVec.eq_of_toNat_eq (by rw [h1, e]; rfl) : BitVec.setWidth 32 s.regs.rax.toBitVec = 1#32) (by simpa using hne)
    have h3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec - 1#32)).toNat = s.regs.rax.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, h1, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
    obtain ⟨j', hj', hE⟩ := mask_first (BitVec.setWidth 32 s.regs.r9.toBitVec + 16#32)
    xcut (.first j')
    · refine ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨hK.rdi, hK.rcx⟩, hj', hE, ?_⟩
      show 1 ≤ (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec - 1#32)).toNat ∧ (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec - 1#32)).toNat < 2 ^ 32
      rw [h3]; omega
    · show _ ⊨ LMem x R ra t x.c.wk; rw [← hQ]; exact Satisfies.mono hback hm
    · show 1000 + (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec - 1#32)).toNat < _; rw [h3]; omega
  xrun hk
  xcut (.tree ⟨BitVec.setWidth 32 s.regs.rsi.toBitVec, x.c.wk.turn, x.c.wk.ser + 1#32, x.c.wk.ents, x.c.wk.tab, x.c.wk.nodes, x.c.wk.mark, x.c.wk.acct, x.c.wk.took, x.c.wk.kept⟩)
  · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨hK.rdi, hK.rcx⟩, hF.hint _ _ _ hok.wk.nlen⟩
  · show _ ⊨ LMem x R ra t _
    simp only [LMem, NumCells, WkCells, wkHints, setWk]
    rw [← h14]
    xsep hm
  · show 1000 < 1000 + s.regs.rax.toBitVec.toNat; omega

set_option maxHeartbeats 4000000 in
theorem r_ftake {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hargs : lookKC.args x t.noMem) (hacc : lookKC.acc x t.noMem) (j : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.ftake j) := by
  xenter hk
  obtain ⟨hL, hdi, hj, h9⟩ := hpre
  obtain ⟨hok, hN, hinv, -⟩ := id hargs
  obtain ⟨hS, -⟩ := id hacc
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  have hF : Fit x x.c.wk := ⟨hok.wk, hinv, rfl, rfl⟩
  simp only [LMem, NumCells, WkCells, wkHints, setWk]
  rw [← h14] at hS ⊢
  xstep 4
  generalize (64#32 - BitVec.setWidth 32 s.regs.rax.toBitVec) >>> 4 = u
  xstep 2
  · xcut (.ffree (cntSt x.c.wk (u + x.c.wk.ents)) j)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hdi, hF.hint _ _ _ hok.wk.nlen, hj, h9⟩
    · show _ ⊨ LMem x R ra t _
      simp only [LMem, NumCells, WkCells, wkHints, setWk]
      rw [← h14]
      xsep hm
  xrun hk
  xcut (.ffree (cntSt x.c.wk 4294967295#32) j)
  · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hdi, hF.hint _ _ _ hok.wk.nlen, hj, h9⟩
  · show _ ⊨ LMem x R ra t _
    simp only [LMem, NumCells, WkCells, wkHints, setWk]
    rw [← h14]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_ffree {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (w : WkSt) (j : Nat) : (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.ffree w j) := by
  xenter hk
  obtain ⟨hL, hdi, hF, hj, h9⟩ := hpre
  obtain ⟨hpl, -, hO⟩ := place_first hj
  xrun hk
  xcut (.take w j)
  · refine ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hdi, hF, hpl, ?_⟩
    rw [← hO, ← h9]
    show s.regs.r9.toBitVec >>> 3 - 27581936#64 = s.regs.r9.toBitVec >>> 3 + 18446744073681969680#64
    generalize s.regs.r9.toBitVec >>> 3 = a
    bv_omega
  · exact hm

set_option maxHeartbeats 4000000 in
theorem r_take {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hargs : lookKC.args x t.noMem) (hacc : lookKC.acc x t.noMem) (hstk : StackOK 16 t) (w : WkSt) (j : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.take w j) := by
  xenter hk
  obtain ⟨hL, hdi, hF, hpl, hcx⟩ := hpre
  obtain ⟨hok, hN, hinv, hkl, hdx⟩ := id hargs
  obtain ⟨hS, hA⟩ := id hacc
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  replace hdx : t.regs.rdx.toBitVec = x.key := hdx
  have h0 := rsp_eq hL
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by rw [h0]; exact hstk.ret (by decide)
  have hrsp : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [h0]
  have hsl := hpl.slot hF.ok
  obtain ⟨w1, w2⟩ := hA.slot hpl
  have ho := wkCells_open t.regs.r14.toBitVec hsl
  have hp := wkCells_put t.regs.r14.toBitVec hsl (x.key) (takenW w.turn)
  rw [← hcx] at ho hp w1 w2
  simp only [LMem, NumCells, setWk]
  rw [ho]
  rw [← h14] at w1 w2 ⊢
  rw [← h0]
  xrun hk
  xend
  refine l_ret (w := { w with tab := putKA w.tab j (x.key) (takenW w.turn) }) hL.df hrsp hL.saved hdi hL.rdx
    ⟨wkOK_take hF.ok hsl hkl, hF.inv.take hsl _, fun h => absurd rfl h, hF.mark, fun _ => .inr ⟨j, hpl, hcx⟩⟩ ?_
  show _ ⊨ LMem x R ra t _
  simp only [LMem, NumCells, setWk]
  rw [hp]
  have e1 : s.regs.rdx.toBitVec = x.key := by rw [hL.rdx]; exact hdx
  have e2 : s.regs.r10.toBitVec <<< 32 = takenW w.turn := by rw [hL.r10, hF.turn]; rfl
  rw [← e1, ← e2, ← h14, ← h0]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_ffound {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hargs : lookKC.args x t.noMem) (hacc : lookKC.acc x t.noMem) (j : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.ffound j) := by
  xenter hk
  obtain ⟨hL, hK, hj, h9, hH⟩ := hpre
  obtain ⟨hok, hN, hinv, -⟩ := id hargs
  obtain ⟨hS, -⟩ := id hacc
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  have hF : Fit x x.c.wk := ⟨hok.wk, hinv, rfl, rfl⟩
  simp only [LMem, NumCells, WkCells, wkHints, setWk]
  rw [← h14] at hS ⊢
  have hfold : ∀ (v : BitVec 32) (P : SepProp) (m : DataMem), m ⊨ P → (P ⊢ LMem x R ra t (cntSt x.c.wk v)) → m ⊨ LMem x R ra t (cntSt x.c.wk v) := fun _ _ _ h1 h2 => Satisfies.mono h2 h1
  xstep 4
  generalize (64#32 - BitVec.setWidth 32 s.regs.rax.toBitVec) >>> 4 = u
  xstep 1
  ·
    xcut (.fshort x.c.wk j)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨hK.rdi, hK.rcx⟩, hF, hj, h9, hH⟩
    · show _ ⊨ LMem x R ra t _
      simp only [LMem, NumCells, WkCells, wkHints, setWk]
      rw [← h14]
      xsep hm
  xstep 2
  · xcut (.fspent (cntSt x.c.wk (u + x.c.wk.ents)))
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨hK.rdi, hK.rcx⟩, hF.hint _ _ _ hok.wk.nlen⟩
    · show _ ⊨ LMem x R ra t _
      simp only [LMem, NumCells, WkCells, wkHints, setWk]
      rw [← h14]
      xsep hm
  xstep 2
  · xcut (.fspent (cntSt x.c.wk (u + x.c.wk.ents)))
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨hK.rdi, hK.rcx⟩, hF.hint _ _ _ hok.wk.nlen⟩
    · show _ ⊨ LMem x R ra t _
      simp only [LMem, NumCells, WkCells, wkHints, setWk]
      rw [← h14]
      xsep hm
  xrun hk
  xcut (.fshort (cntSt x.c.wk (u + x.c.wk.ents)) j)
  · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ⟨hK.rdi, hK.rcx⟩, hF.hint _ _ _ hok.wk.nlen, hj, h9, hH⟩
  · show _ ⊨ LMem x R ra t _
    simp only [LMem, NumCells, WkCells, wkHints, setWk]
    rw [← h14]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_fshort {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hacc : lookKC.acc x t.noMem) (hstk : StackOK 16 t) (w : WkSt) (j : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.fshort w j) := by
  xenter hk
  obtain ⟨hL, hK, hF, hj, h9, hturn, hkey⟩ := hpre
  obtain ⟨hS, hA⟩ := id hacc
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  have h0 := rsp_eq hL
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by rw [h0]; exact hstk.ret (by decide)
  have hrsp : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [h0]
  obtain ⟨hpl, hAd, -⟩ := place_first hj
  have hAd := hAd t.regs.r14.toBitVec
  have hsl := hpl.slot hF.ok
  obtain ⟨k1, k2, k3, k4⟩ := slot_oks hA hpl hAd
  obtain ⟨G, hGG⟩ : ∃ G, LMem x R ra t w ⊢ WkCells t.regs.r14.toBitVec w ∗ G := by
    simp only [LMem, NumCells, setWk]; exact ⟨_, by xent⟩
  obtain ⟨-, -, -, m4⟩ := slot_reads hGG hsl hAd
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = LMem x R ra t w := ⟨_, rfl⟩
  have hback : LMem x R ra t w ⊢ Q := Entails.of_eq hQ.symm
  clear k1 k2 k4 hGG
  rw [BitVec.add_assoc (t.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j))] at k3 m4
  simp only [LMem] at m4 hback ⊢
  generalize NumCells t.regs.r14.toBitVec (setWk x.c w) = Z at m4 hback ⊢
  rw [← h0] at m4 hback ⊢
  rw [← h14, ← h9] at k3 m4
  xstep 1
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem addr_one m4 k3)) X86WP.WrM.reg32 ?_
  xnorm
  xrun hk
  xend
  refine l_ret (w := w) hL.df hrsp hL.saved hK.rdi hL.rdx ⟨hF.ok, hF.inv, fun h => ⟨_, rfl, ?_⟩, hF.mark, fun _ => .inl hK.rcx⟩ ?_
  · refine second_hit hF.inv hsl hkey (by rw [hturn, hF.turn]) (fun e => h ?_)
    show BitVec.setWidth 64 (aRes (aW w.tab j)) = 0#64
    rw [e]; rfl
  · rw [← hQ]; exact Satisfies.mono hback hm

set_option maxHeartbeats 4000000 in
theorem r_fspent {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hacc : lookKC.acc x t.noMem) (hstk : StackOK 16 t) (w : WkSt) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.fspent w) := by
  xenter hk
  obtain ⟨hL, hK, hF⟩ := hpre
  obtain ⟨hS, -⟩ := id hacc
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  have h0 := rsp_eq hL
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by rw [h0]; exact hstk.ret (by decide)
  have hrsp : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [h0]
  simp only [LMem, NumCells, WkCells, wkHints, setWk]
  rw [← h0]
  rw [← h14] at hS ⊢
  xrun hk
  xend
  refine l_ret (w := cntSt w 4294967295#32) hL.df hrsp hL.saved hK.rdi hL.rdx (out_none rfl hK.rcx (hF.hint _ _ _ hF.ok.nlen)) ?_
  show _ ⊨ LMem x R ra t _
  simp only [LMem, NumCells, WkCells, wkHints, setWk]
  rw [← h14, ← h0]
  xsep hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem r_tree {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hacc : lookKC.acc x t.noMem) (hstk : StackOK 16 t) (w : WkSt) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.tree w) := by
  xenter hk
  obtain ⟨hL, hK, hF⟩ := hpre
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  have h0 := rsp_eq hL
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  simp only [LMem, NumCells, WkCells, wkHints, setWk]
  rw [split16]
  rw [← h0] at hsr hsw ⊢
  rw [← h14] at hS ⊢
  xrun hk
  obtain ⟨i, hi, hr, hr4⟩ := root_addr s.regs.r14.toBitVec s.regs.r8.toBitVec
  rw [hr]
  rw [h14] at hr4 ⊢
  have hnl : ∀ m, m < 131072 → m < 2 * w.nodes.length := fun m hm => by rw [hF.ok.nlen]; unfold wkNodes; omega
  have hmn : ∀ m, m < 131072 → m < 2 * wkNodes := fun m hm => by unfold wkNodes; omega
  refine wpS_conseq (M' := Satisfies (((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w)) (fun m hm => ?_) ?_
  · simp only [FRest]
    rw [← hK.rdi, ← hK.rcx, ← h0]
    xsep hm
  have hL' : ∀ st : MachineData, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 16#64 → Kraken.X64.SysV.SavedRegs s st → st.df = s.df → st.regs.rdx = s.regs.rdx → st.regs.r10 = s.regs.r10 →
      LRegs 16#64 x t st := fun st h1 h2 h3 h4 h5 => hL.next (by rw [h1, h0]) h2 h3 h4 h5
  obtain ⟨v, m0⟩ := nd_read (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w = _)) (hnl (2 * i + 1) (by omega))
  have k1 := nd_ok hA (hmn (2 * i + 1) (by omega))
  have k0 := nd_ok hA (hmn (2 * i) (by omega))
  rw [← hr4] at m0 k1
  refine X86WP.wpS_cmp (X86WP.RdM.mem X86WP.AddrEq.base_disp m0 (RdOK.of_wr k1)) (X86WP.OpRdM.rm X86WP.RdM.reg32) ?_
  xnorm
  xstep 1
  · xcut (.look w (2 * i) 24)
    · refine ⟨hL' _ rfl ⟨rfl, rfl, rfl, rfl, h14.symm, rfl⟩ rfl rfl rfl, hF, by rfl, ⟨Nat.le_refl _, by show BitVec.setWidth 32 46#64 = BitVec.ofNat 32 (2 * 24) - 2#32; decide⟩, hmn _ (by omega), by rfl⟩
    · show _ ⊨ FMem x R ra t w
      rw [fmem_nodes]; exact hm
  have W1 := nd_write (v := 0#32) (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w = _)) (hnl (2 * i) (by omega))
  rw [← BitVec.add_zero (ndA t.regs.r14.toBitVec (2 * i))] at W1 k0
  refine X86WP.wpS_mov X86WP.OpRdM.imm (X86WP.WrM.mem X86WP.AddrEq.base_disp W1 k0) ?_
  xnorm
  have W2 := nd_write (v := BitVec.setWidth 32 (BitVec.setWidth 64 w.ser))
    (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* ndPut w.nodes (2 * i) 0#32) ∗ FRest x R ra t w = _)) (m := 2 * i + 1) (by rw [length_ndPut]; exact hnl _ (by omega))
  rw [← hr4] at W2
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg32) (X86WP.WrM.mem X86WP.AddrEq.base_disp W2 k1) ?_
  xnorm
  xrun hk
  xcut (.look ⟨w.tree, w.turn, w.ser, w.ents, w.tab, ndPut (ndPut w.nodes (2 * i) 0#32) (2 * i + 1) (BitVec.setWidth 32 (BitVec.setWidth 64 w.ser)), w.mark, w.acct, w.took, w.kept⟩ (2 * i) 24)
  · refine ⟨hL' _ rfl ⟨rfl, rfl, rfl, rfl, h14.symm, rfl⟩ rfl rfl rfl, hF.hint _ _ _ (by rw [length_ndPut, length_ndPut]; exact hF.ok.nlen), by rfl, ⟨Nat.le_refl _, by show BitVec.setWidth 32 46#64 = BitVec.ofNat 32 (2 * 24) - 2#32; decide⟩,
      hmn _ (by omega), by rfl⟩
  · show _ ⊨ FMem x R ra t _
    rw [fmem_nodes]; exact hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem r_look {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hargs : lookKC.args x t.noMem) (hacc : lookKC.acc x t.noMem) (w : WkSt) (mi k' : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.look w mi k') := by
  xenter hk
  obtain ⟨hL, hF, hE, hB, hmm, hdi⟩ := hpre
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hok, hN, hinv, hkl, hdx⟩ := id hargs
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  replace hdx : t.regs.rdx.toBitVec = x.key := hdx
  have hnl : mi < 2 * w.nodes.length := by rw [hF.ok.nlen]; exact hmm
  obtain ⟨v, m0⟩ := nd_read (Entails.of_eq (fmem_nodes (x := x) (R := R) (ra := ra) (t := t) w)) hnl
  have k0 := RdOK.of_wr (nd_ok hA hmm)
  rw [← hdi, ← BitVec.add_zero s.regs.rdi.toBitVec] at m0 k0
  xstep 1
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_disp m0 k0)) X86WP.WrM.reg32 ?_
  xnorm
  xstep 2
  ·
    xcut (.new w mi)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE, hmm, hdi⟩
    · exact hm
    · show 10 < 10 * k' + 20; omega
  obtain ⟨e, he', hax⟩ := mask_entry v
  obtain ⟨hpl, hAd, -⟩ := place_entry he'
  have hAd := hAd t.regs.r14.toBitVec
  rw [← hE] at hAd
  obtain ⟨k1, k2, k3, k4⟩ := slot_oks hA hpl hAd
  obtain ⟨G, hGG⟩ : ∃ G, FMem x R ra t w ⊢ WkCells t.regs.r14.toBitVec w ∗ G := by
    simp only [FMem, NumCells, setWk]; exact ⟨_, by xent⟩
  obtain ⟨m1, m2, m3, m4⟩ := slot_reads hGG (hpl.slot hF.ok) hAd
  rw [← BitVec.add_zero (s.regs.r11.toBitVec + BitVec.ofNat 64 (16 * e))] at k1 m2
  xstep 1
  rw [hax]
  refine X86WP.wpS_cmp (X86WP.RdM.mem addr_one m2 k1) (X86WP.OpRdM.rm X86WP.RdM.reg64) ?_
  xnorm
  xstep 1
  ·
    xcut (.down w e k')
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE, hB, he', by rfl⟩
    · exact hm
    · show 10 * k' + 15 < 10 * k' + 20; omega
  rename_i hkey
  refine X86WP.wpS_cmp (X86WP.RdM.mem addr_one m1 k4) (X86WP.OpRdM.rm X86WP.RdM.reg32) ?_
  xnorm
  xrun hk
  · rename_i ht
    xcut (.found w e)
    · refine ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE, he', by rfl, ?_, ?_⟩
      · rw [ht, hL.r10]; simp
      · rw [hkey, hL.rdx]; exact hdx
    · exact hm
    · show 5 < 10 * k' + 20; omega
  · xcut (.down w e k')
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE, hB, he', by rfl⟩
    · exact hm
    · show 10 * k' + 15 < 10 * k' + 20; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem r_down {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (w : WkSt) (e k' : Nat) : (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.down w e k') := by
  xenter hk
  obtain ⟨hL, hF, hE, hB, he, hax⟩ := hpre
  xrun hk
  · xcut (.none w)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE⟩
    · exact hm
    · show 3 < 10 * k' + 15; omega
  have hms : (BitVec.setWidth 32 s.regs.rcx.toBitVec).msb = false := by assumption
  obtain ⟨k1, rfl⟩ : ∃ k1, k' = k1 + 1 := by
    cases k' with
    | zero => rw [hB.2] at hms; exact absurd hms (by decide)
    | succ n => exact ⟨n, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : BitVec 32, BitVec.setWidth 32 (s.regs.r8.toBitVec >>> ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)) &&& 3#32 = b := ⟨_, rfl⟩
  have hb4 : b.toNat < 4 := by rw [← hb, BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨hmm, hA⟩ := child_addr t.regs.r14.toBitVec he b hb4
  rw [hb]
  xcut (.look w (131072 + 4 * e + b.toNat) k1)
  · refine ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE, ⟨by have := hB.1; omega, ?_⟩, hmm, ?_⟩
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 2#32)) = _
      rw [hB.2, show 2 * (k1 + 1) = 2 * k1 + 2 by omega, ← BitVec.ofNat_add_ofNat]
      generalize BitVec.ofNat 32 (2 * k1) = a
      rw [show a + BitVec.ofNat 32 2 - 2#32 = a by bv_omega]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have := (a - 2#32).isLt
      omega
    · rw [← hA, ← hE, ← hax]
      show s.regs.r11.toBitVec + (s.regs.rax.toBitVec + BitVec.setWidth 64 b * 4#64) - 134219776#64 = _
      generalize s.regs.r11.toBitVec + (s.regs.rax.toBitVec + BitVec.setWidth 64 b * 4#64) = a
      bv_omega
  · exact hm
  · show 10 * k1 + 20 < 10 * (k1 + 1) + 15; omega

set_option maxHeartbeats 4000000 in
theorem r_found {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hargs : lookKC.args x t.noMem) (hacc : lookKC.acc x t.noMem) (hstk : StackOK 16 t) (w : WkSt) (e : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.found w e) := by
  xenter hk
  obtain ⟨hL, hF, hE, he, hax, hturn, hkey⟩ := hpre
  obtain ⟨hok, hN, hinv, hkl, hdx⟩ := id hargs
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  obtain ⟨hpl, hAd, -⟩ := place_entry he
  have hAd := hAd t.regs.r14.toBitVec
  rw [← hE, ← hax] at hAd
  obtain ⟨k1, k2, k3, k4⟩ := slot_oks hA hpl hAd
  obtain ⟨G, hGG⟩ : ∃ G, FMem x R ra t w ⊢ WkCells t.regs.r14.toBitVec w ∗ G := by
    simp only [FMem, NumCells, setWk]; exact ⟨_, by xent⟩
  obtain ⟨-, -, -, m4⟩ := slot_reads hGG (hpl.slot hF.ok) hAd
  obtain ⟨e16, e8, e0⟩ := popped hL
  have hr0 : RdOK s.regs.rsp.toBitVec 24 := by
    rw [hL.rsp]
    exact hsr
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = FMem x R ra t w := ⟨_, rfl⟩
  have hback : FMem x R ra t w ⊢ Q := Entails.of_eq hQ.symm
  have e24 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [e0, BitVec.sub_zero]
  clear k1 k2 k4 hGG
  xstep 1
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem addr_one m4 k3)) X86WP.WrM.reg32 ?_
  xnorm
  simp only [FMem] at hback ⊢
  generalize NumCells t.regs.r14.toBitVec (setWk x.c w) = Z at hback ⊢
  rw [e16, e8, e24] at hback ⊢
  xrun hk
  xend
  have hrsp : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64 := by rw [e24, BitVec.add_assoc]; rfl
  refine l_ret (w := w) hL.df hrsp hL.saved rfl hL.rdx ⟨hF.ok, hF.inv, fun h => ⟨_, rfl, ?_⟩, hF.mark, fun _ => .inl rfl⟩ ?_
  · refine second_hit hF.inv (hpl.slot hF.ok) hkey (by rw [hturn, hF.turn]) (fun e' => h ?_)
    show BitVec.setWidth 64 (aRes (aW w.tab (16384 + e))) = 0#64
    rw [e']; rfl
  · refine Satisfies.mono unframe ?_
    rw [← hQ]; exact Satisfies.mono hback hm

set_option maxHeartbeats 4000000 in
theorem r_none {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hacc : lookKC.acc x t.noMem) (hstk : StackOK 16 t) (w : WkSt) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.none w) := by
  xenter hk
  obtain ⟨hL, hF, -⟩ := hpre
  obtain ⟨hS, -⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  obtain ⟨e16, e8, e0⟩ := popped hL
  have hr0 : RdOK s.regs.rsp.toBitVec 24 := by
    rw [hL.rsp]
    exact hsr
  have e24 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [e0, BitVec.sub_zero]
  rw [← h14] at hS
  rw [fmem_nodes]
  simp only [FRest]
  rw [e16, e8, e24, ← h14]
  xrun hk
  xend
  have hrsp : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64 := by rw [e24, BitVec.add_assoc]; rfl
  refine l_ret (w := cntSt w 4294967295#32) hL.df hrsp hL.saved rfl hL.rdx (out_none rfl rfl (hF.hint _ _ _ hF.ok.nlen)) ?_
  refine Satisfies.mono unframe ?_
  rw [fmem_nodes]
  simp only [FRest]
  rw [e16, e8, e24, ← h14]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_new {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hacc : lookKC.acc x t.noMem) (w : WkSt) (mi : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.new w mi) := by
  xenter hk
  obtain ⟨hL, hF, hE, hmm, hdi⟩ := hpre
  obtain ⟨hS, hA⟩ := id hacc
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  have hnl : w.nodes.length = wkNodes := hF.ok.nlen
  have q0 : 131072 < 2 * wkNodes := by unfold wkNodes; omega
  have q1 : 131073 < 2 * wkNodes := by unfold wkNodes; omega
  obtain ⟨a0, a1⟩ := begin_addr t.regs.r14.toBitVec
  rw [← hE] at a0 a1
  rw [← h14] at hS
  rw [fmem_nodes]
  have m0 := cnt_read (x := x) (R := R) (ra := ra) (t := t) w w.nodes (congrArg UInt64.toBitVec h14)
  obtain ⟨v1, m1⟩ := nd_read (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w = _)) (m := 131073) (by rw [hnl]; exact q1)
  have k0 := nd_ok hA q0
  have k1 := nd_ok hA q1
  have r1 := RdOK.of_wr k1
  rw [← a1] at m1 k1 r1
  rw [← a0] at k0
  have kc : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS.sub 3908 4 (by omega)
  xstep 1
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_disp m0 (RdOK.of_wr kc))) X86WP.WrM.reg32 ?_
  xnorm
  refine X86WP.wpS_cmp (X86WP.RdM.mem X86WP.AddrEq.base_disp m1 r1) (X86WP.OpRdM.rm X86WP.RdM.reg32) ?_
  xnorm
  xstep 1
  · xcut (.index w mi)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE, hmm, hdi⟩
    · show _ ⊨ FMem x R ra t w
      rw [fmem_nodes]; exact hm
  have W0 := nd_write (v := BitVec.setWidth 32 (BitVec.setWidth 64 w.ents)) (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w = _)) (m := 131072) (by rw [hnl]; exact q0)
  rw [← a0] at W0
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg32) (X86WP.WrM.mem X86WP.AddrEq.base_disp W0 k0) ?_
  xnorm
  have W1 := nd_write (v := BitVec.setWidth 32 s.regs.rsi.toBitVec)
    (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* ndPut w.nodes 131072 w.ents) ∗ FRest x R ra t w = _)) (m := 131073) (by rw [length_ndPut, hnl]; exact q1)
  rw [← a1] at W1
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg32) (X86WP.WrM.mem X86WP.AddrEq.base_disp W1 k1) ?_
  xnorm
  xrun hk
  xcut (.index ⟨w.tree, w.turn, w.ser, w.ents, w.tab, ndPut (ndPut w.nodes 131072 w.ents) 131073 (BitVec.setWidth 32 s.regs.rsi.toBitVec), w.mark, w.acct, w.took, w.kept⟩ mi)
  · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF.hint _ _ _ (by rw [length_ndPut, length_ndPut]; exact hnl), hE, hmm, hdi⟩
  · show _ ⊨ FMem x R ra t _
    rw [fmem_nodes]; exact hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem r_index {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) (hacc : lookKC.acc x t.noMem) (hstk : StackOK 16 t) (w : WkSt) (mi : Nat) :
    (lcuts x w0 R ra t).Region (lookKC.Outcome 16 x R ra t) (.index w mi) := by
  xenter hk
  obtain ⟨hL, hF, hE, hmm, hdi⟩ := hpre
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  replace hS : WrOK t.regs.r14.toBitVec 4096 := hS
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  have h14 : s.regs.r14 = t.regs.r14 := hL.saved.2.2.2.2.1
  obtain ⟨e16, e8, e0⟩ := popped hL
  have hr0 : RdOK s.regs.rsp.toBitVec 16 := by
    rw [hL.rsp]
    exact hsr.within (by rw [BitVec.sub_self]; decide)
  have hnl : w.nodes.length = wkNodes := hF.ok.nlen
  have q0 : 131072 < 2 * wkNodes := by unfold wkNodes; omega
  obtain ⟨a0, -⟩ := begin_addr t.regs.r14.toBitVec
  rw [← hE] at a0
  rw [← h14] at hS
  have kc : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS.sub 3908 4 (by omega)
  have r0 := RdOK.of_wr (nd_ok hA q0)
  rw [← a0] at r0
  rw [fmem_nodes]
  xstep 3
  ·
    xcut (.none w)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hF, hE⟩
    · show _ ⊨ FMem x R ra t w
      rw [fmem_nodes]; exact hm
  obtain ⟨c, hc⟩ : ∃ c : BitVec 32, c = BitVec.setWidth 32 s.regs.rax.toBitVec + 1#32 := ⟨_, rfl⟩
  rw [← hc]
  have Wc := cnt_put (x := x) (R := R) (ra := ra) (t := t) w w.nodes (BitVec.setWidth 32 (BitVec.setWidth 64 c)) (congrArg UInt64.toBitVec h14)
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg32) (X86WP.WrM.mem X86WP.AddrEq.base_disp Wc kc) ?_
  xnorm
  obtain ⟨w1, hw1⟩ : ∃ w1 : WkSt, w1 = cntSt w c := ⟨_, rfl⟩
  rw [← hw1]
  obtain ⟨b, mb⟩ := nd_read (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w1 = _)) (m := 131072) (by rw [hnl]; exact q0)
  rw [← a0] at mb
  refine X86WP.wpS_sub (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_disp mb r0)) X86WP.RdM.reg32 X86WP.WrM.reg32 ?_
  xnorm
  xstep 2
  ·
    xcut (.none w1)
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, by rw [hw1]; exact hF.hint _ _ _ hnl, hE⟩
    · show _ ⊨ FMem x R ra t w1
      rw [fmem_nodes, hw1]; rw [hw1] at hm; exact hm
  obtain ⟨u, hu⟩ : ∃ u : BitVec 32, u = c - b := ⟨_, rfl⟩
  rw [← hu]
  have W1 := nd_write (v := BitVec.setWidth 32 (BitVec.setWidth 64 u))
    (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w1 = _)) (m := mi) (by rw [hnl]; exact hmm)
  have k0 := nd_ok hA hmm
  rw [← hdi, ← BitVec.add_zero s.regs.rdi.toBitVec] at W1 k0
  refine X86WP.wpS_mov (X86WP.OpRdM.rm X86WP.RdM.reg32) (X86WP.WrM.mem X86WP.AddrEq.base_disp W1 k0) ?_
  xnorm
  xstep 2
  obtain ⟨e, he, hax⟩ := mask_entry u
  obtain ⟨hk1, hA1, hA2⟩ := kids_addr t.regs.r14.toBitVec he
  obtain ⟨hpl, -, hO⟩ := place_entry he
  rw [← hE] at hA1 hA2
  rw [hax]
  have hnl1 : (ndPut w.nodes mi u).length = wkNodes := by rw [length_ndPut]; exact hnl
  have W2 := nd_write8 (v := 0#64) (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* ndPut w.nodes mi u) ∗ FRest x R ra t w1 = _))
    (i := 65536 + 2 * e) (by rw [hnl1]; omega)
  have k2 := nd_ok8 hA (i := 65536 + 2 * e) (by omega)
  rw [← hA1] at W2 k2
  refine X86WP.wpS_mov X86WP.OpRdM.imm (X86WP.WrM.mem addr_one W2 k2) ?_
  xnorm
  have W3 := nd_write8 (v := 0#64) (Entails.of_eq (rfl : ((t.regs.r14.toBitVec + oNd) ↦₆₄* (ndPut w.nodes mi u).set (65536 + 2 * e) 0#64) ∗ FRest x R ra t w1 = _))
    (i := 65536 + 2 * e + 1) (by rw [List.length_set, hnl1]; omega)
  have k3 := nd_ok8 hA (i := 65536 + 2 * e + 1) hk1
  rw [← hA2] at W3 k3
  refine X86WP.wpS_mov X86WP.OpRdM.imm (X86WP.WrM.mem addr_one W3 k3) ?_
  xnorm
  have hnl3 : (((ndPut w.nodes mi u).set (65536 + 2 * e) 0#64).set (65536 + 2 * e + 1) 0#64).length = wkNodes := by
    rw [List.length_set, List.length_set]; exact hnl1
  generalize ((ndPut w.nodes mi u).set (65536 + 2 * e) 0#64).set (65536 + 2 * e + 1) 0#64 = ns at hnl3 ⊢
  subst hw1
  simp only [FRest]
  rw [e16, e8]
  xrun hk
  xcut (.take ⟨w.tree, w.turn, w.ser, c, w.tab, ns, w.mark, w.acct, w.took, w.kept⟩ (16384 + e))
  · refine ⟨hL.next e0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, rfl, hF.hint _ _ _ hnl3, hpl, ?_⟩
    rw [← hO]
  · show _ ⊨ LMem x R ra t _
    refine Satisfies.mono unframe ?_
    rw [fmem_nodes]
    simp only [FRest]
    rw [e16, e8]
    xsep hm

omit [XHost] in
theorem tookK_args [XHost] {x : KArgs} {t : MachineData} (h : lookKC.args x t) : lookKC.args (tookK x.Q x.key x.c) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨h1.num, h1.old, h1.len, h1.fresh, h1.wk.hint _ _ _ h1.wk.nlen _ _ _ _⟩, h2, h3.hint _ _ _ _ _ _ _ _, h4, h5⟩

theorem tookK_out {x : KArgs} {st : MachineState} (ho : lookKC.Outcome 16 (tookK x.Q x.key x.c) R ra t st) : lookKC.Outcome 16 x R ra t st := by
  rcases ho with ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ | ⟨h1, -⟩
  · refine Or.inl ⟨h1, ⟨h2, h3, h4, ?_⟩, h6, h7⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) h5
    refine sepExists_elim (fun w => SepProp.pure_elim (fun ho => ?_))
    have ho' : KOut x t.noMem st.data.noMem w := ⟨ho.ok, ho.inv, ho.hit, ho.mark, ho.place⟩
    refine entails_trans (SepProp.pure_intro ho') ?_
    exact sepExists_intro (P := fun w' => ⌜KOut x t.noMem st.data.noMem w'⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w')) w
  · exact h1.elim

theorem look_runsK {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) : KLookOnly := by
  intro x R ra t hargs hacc hdf hstk hmem
  replace hargs := tookK_args hargs
  refine Runs.mono ((lcuts (tookK x.Q x.key x.c) x.c.wk R ra t).runs_label
    (fun
      | .entry => r_entry hk hargs hacc hdf
      | .first j => r_first hk hargs hacc j
      | .tree w => r_tree (x := tookK x.Q x.key x.c) hk hacc hstk w
      | .look w m k' => r_look hk hargs hacc w m k'
      | .down w e k' => r_down (x := tookK x.Q x.key x.c) hk w e k'
      | .new w m => r_new (x := tookK x.Q x.key x.c) hk hacc w m
      | .index w m => r_index (x := tookK x.Q x.key x.c) hk hacc hstk w m
      | .found w e => r_found hk hargs hacc hstk w e
      | .take w j => r_take hk hargs hacc hstk w j
      | .ftake j => r_ftake hk hargs hacc j
      | .ffound j => r_ffound hk hargs hacc j
      | .ffree w j => r_ffree hk w j
      | .fshort w j => r_fshort (x := tookK x.Q x.key x.c) hk hacc hstk w j
      | .fspent w => r_fspent (x := tookK x.Q x.key x.c) hk hacc hstk w
      | .none w => r_none (x := tookK x.Q x.key x.c) hk hacc hstk w)
    .entry rfl rfl hmem) (fun st h => tookK_out h)

theorem look_runsP {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) : PLookRuns := pLookRuns_of (look_runsK hk)

theorem look_runs {k : Nat} (hk : XInfixAt WkCode.code_wk_look k) : LookRuns := lookRuns_of (look_runsP hk)

end ConLecheX86.F2.Prove.Walk.Wn.Look
