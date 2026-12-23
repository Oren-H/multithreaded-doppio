import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.FlushIface
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.F2.Prove.F9.FlushIfaceR
import ConLecheX86.F2.Prove.F9.MemoWords

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Model (fold declStep Parts)
open ConLecheX86.Prove.F9.Flush (BndW BndCells FlushI LArgs)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit MemoCells)
open ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Decl ConLecheX86.Prove.F9.Decl.Cap16Fold

namespace ConLecheX86.F2.Cap16.DrvFoldR

def b1R : Program := ⸨prog|
drv_fold__loop:
  cmpq %r12, %rbx
  jae drv_fold__done
  movl (%r13,%rbx,4), %edi
  cmpq 1088(%r14), %rdi
  jae cl_exhausted
  callq decl_step
  cmpq $0, 2184(%r14)
  je drv_fold__next
  movq 72(%r14), %rax
  cmpq 2056(%r14), %rax
  ja drv_fold__flush
  movq 152(%r14), %rax
  cmpq 2064(%r14), %rax
  jb drv_fold__flush
  movq 216(%r14), %rax
  cmpq 2072(%r14), %rax
  jb drv_fold__flush
  movq 280(%r14), %rax
  cmpq 2080(%r14), %rax
  jb drv_fold__flush
  movq 344(%r14), %rax
  cmpq 2088(%r14), %rax
  ja drv_fold__flush
  movq 584(%r14), %rax
  subq 576(%r14), %rax
  cmpq $4194304, %rax
  jb drv_fold__flush
  movq 1528(%r14), %rax
  subq 1520(%r14), %rax
  cmpq $2097152, %rax
  jb drv_fold__flush
  movq 1568(%r14), %rax
  subq 1560(%r14), %rax
  cmpq $4194304, %rax
  jae drv_fold__next⸩

def codeR : Program := b0 ++ b1R ++ b2 ++ b3 ++ b4

variable [XHost] (I : Iface) (L : FlushI I)

/-! ## The regions -/

theorem r_entryR {k : Nat} (hk : XInfixAt codeR k) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t) :
    (cuts I L x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept⟩ := hpre
  obtain ⟨h14t, h15t, hshape, hos32, hrecs, hliveA, hlok, hroom, htl⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, hrO, harea⟩ := hacc
  simp only [room] at hroom
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14t
  have hroom32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; omega
  have harea' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 32) hroom32
  have hr1200 : X86WP.RdOK (s.regs.r14.toBitVec + 1200#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1200 8 (by omega))
  have hr1096 : X86WP.RdOK (s.regs.r14.toBitVec + 1096#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1096 8 (by omega))
  have hr1192 : X86WP.RdOK (s.regs.r14.toBitVec + 1192#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1192 8 (by omega))
  simp only [Cells, DeclCells, OrderCells, StackCells]
  rw [stack_split hroom32, frame32, ← h14]
  obtain ⟨hbx, hbp, h12', h13', h14', h15'⟩ := hsaved
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' hdf hkept, by xdrop hm⟩
  ·
    xcut (.loop x.σ0 x.g0)
    · exact ⟨by rw [hsp], hbp, h14', h15', hdf, hkept,
        rfl, rfl, by simp, by simpa using (FoldF.nil : FoldF I L.Fl x.σ0 x.g0 [] x.σ0 x.g0), hliveA, hlok, htl⟩
    · rw [hbx, h12', h13'] at hm
      simp only [Cells, DeclCells, OrderCells]
      rw [← h14]
      xnorm_at hm
      xsep hm
    · show 3 * (x.os.length - (0#64).toNat) < 2 ^ 64; omega

set_option maxHeartbeats 8000000 in
theorem r_loopR (K : MemoSplit L) {k : Nat} (hk : XInfixAt codeR k)
    (hs : (stepC I).Meets 0 (Kraken.Labels.label! "decl_step")) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t)
    (hal : Kraken.X64.Stack.EntryAligned t) (σ : I.P.St) (g : I.G) :
    (cuts I L x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) (.loop σ g) := by
  xenter hk
  obtain ⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hi, hfold, hliveA, hlok, htl⟩ := hpre
  have hinv : I.Inv σ g := inv_loop I hmem
  obtain ⟨h14t, h15t, hshape, hos32, ⟨hlen, hrecs⟩, -, -, hroom, -⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, hrO, harea⟩ := hacc
  simp only [room] at hroom
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hr1088 : X86WP.RdOK (s.regs.r14.toBitVec + 1088#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1088 8 (by omega))
  have hr2184 : X86WP.RdOK (s.regs.r14.toBitVec + 2184#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2184 8 (by omega))
  have hr72 : X86WP.RdOK (s.regs.r14.toBitVec + 72#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 72 8 (by omega))
  have hr2056 : X86WP.RdOK (s.regs.r14.toBitVec + 2056#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2056 8 (by omega))
  have hr152 : X86WP.RdOK (s.regs.r14.toBitVec + 152#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 152 8 (by omega))
  have hr2064 : X86WP.RdOK (s.regs.r14.toBitVec + 2064#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2064 8 (by omega))
  have hr216 : X86WP.RdOK (s.regs.r14.toBitVec + 216#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 216 8 (by omega))
  have hr2072 : X86WP.RdOK (s.regs.r14.toBitVec + 2072#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2072 8 (by omega))
  have hr280 : X86WP.RdOK (s.regs.r14.toBitVec + 280#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 280 8 (by omega))
  have hr2080 : X86WP.RdOK (s.regs.r14.toBitVec + 2080#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2080 8 (by omega))
  have hr344 : X86WP.RdOK (s.regs.r14.toBitVec + 344#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 344 8 (by omega))
  have hr2088 : X86WP.RdOK (s.regs.r14.toBitVec + 2088#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2088 8 (by omega))
  have hr584 : X86WP.RdOK (s.regs.r14.toBitVec + 584#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 584 8 (by omega))
  have hr576 : X86WP.RdOK (s.regs.r14.toBitVec + 576#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 576 8 (by omega))
  have hr1528 : X86WP.RdOK (s.regs.r14.toBitVec + 1528#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1528 8 (by omega))
  have hr1520 : X86WP.RdOK (s.regs.r14.toBitVec + 1520#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1520 8 (by omega))
  have hr1568 : X86WP.RdOK (s.regs.r14.toBitVec + 1568#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1568 8 (by omega))
  have hr1560 : X86WP.RdOK (s.regs.r14.toBitVec + 1560#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1560 8 (by omega))
  have hrO' : X86WP.RdOK s.regs.r13.toBitVec (4 * x.os.length) := by rw [h13]; exact hrO
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [← hsp]; bv_omega
  have hroomT : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsR : X86WP.RdOK s.regs.rsp.toBitVec 32 := by
    have h := (harea.guard (slack := 32) hroomT).1
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) = 8#64 by rw [← hsp]; bv_omega]
    decide
  simp only [Cells, DeclCells, OrderCells]
  rw [← h14S, ← h13]
  xrun hk
  ·
    rename_i hlt
    rw [h12, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hi' : s.regs.rbx.toBitVec.toNat < x.rs.length := by omega
    have hin : s.regs.rbx.toBitVec.toNat < x.os.length := by omega
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14 h15 hdf hkept, by xdrop hm⟩
    rename_i hkn
    have hkn' : (x.os.getD s.regs.rbx.toBitVec.toNat 0#32).toNat < x.d.n := by
      have h32 := (x.os.getD s.regs.rbx.toBitVec.toNat 0#32).isLt
      rw [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by obtain ⟨h1, h2, h3⟩ := hshape; omega)] at hkn
      simpa using hkn
    have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from hrsp8]
      exact harea.below hroomT
    have hroomS : x.lo.toNat + (4096 + 48) ≤ (s.regs.rsp.toBitVec - 8).toNat := by
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 from hrsp8,
        BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]; omega
    xcallHe hs with (⟨x.S, x.B, x.d, σ, g, (x.os.getD s.regs.rbx.toBitVec.toNat 0#32).toNat,
      x.rs[s.regs.rbx.toBitVec.toNat]'hi', x.lo⟩ : KArgs I) (frame := F)
    case hd => omega
    case hmem =>
      simp only [stepC, Cells, DeclCells, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero]
      rw [← h14S]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this
      rw [← hsp] at this; bv_omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨h14S, by rw [h15]; exact h15t, ?_, hkn', (x.os.getD _ 0#32).isLt, hshape, hrecs _ hi' hkn',
        L.liveF_live _ _ _ (hliveA _ (List.getElem_mem hi')), hlok, hroomS⟩
      show BitVec.setWidth 64 (x.os.getD s.regs.rbx.toBitVec.toNat 0#32) = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea8⟩
    case hstk => exact harea8.guard (by have := harea8.1; omega)
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
      intro s2 _
      simp only [stepC]
      refine wpS_open1 (fun p hp => ?_)
      obtain ⟨hstep, hgrow⟩ := hp
      have hfoldF : FoldF I L.Fl x.σ0 x.g0 (x.rs.take (s.regs.rbx.toBitVec.toNat + 1)) p.1 p.2 :=
        foldF_take_succ I L.Fl hi' hfold hstep hgrow
      have hlive' : ∀ r ∈ x.rs, L.LiveF p.1 p.2 r :=
        fun r hr => L.liveF_step _ _ _ _ _ _ (hliveA r hr) hstep hgrow
      have hlok' : I.LoOK p.2 x.lo := I.lo_grows _ _ _ _ _ hgrow hlok
      have hsm' : (L.bnd x.S x.B p.1 p.2).small = (L.bnd x.S x.B σ g).small :=
        L.small_step _ _ _ _ _ _ _ hstep hgrow
      simp only [Cells, DeclCells, L.v_bnd, BndCells]
      rcases htl with h0 | htl
      ·
        have h0' : (L.bnd x.S x.B p.1 p.2).small = 0#64 := hsm'.trans h0
        rw [h0']
        rw [← h14S]
        xrun hk
        all_goals first
          | (xcut (.next p.1 p.2)
             · exact ⟨hsp, hbp, h14, h15, rfl, hkept, h12, h13, hin, hfoldF, hlive', hlok', Or.inl h0'⟩
             · simp only [Cells, DeclCells, OrderCells, L.v_bnd, BndCells]
               rw [h0']
               simp only [StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
               rw [← h14S, ← h13]
               xnorm_at hm
               xsep hm
             · omega)
      have htl' : L.Tiled p.1 p.2 := L.tiled_step _ _ _ _ _ htl hinv (hliveA _ (List.getElem_mem hi')) hstep hgrow
      simp only [K.vb_memo, MemoCells]
      rw [← h14S]
      xrun hk
      all_goals first
        | (xcut (.flush p.1 p.2)
           · exact ⟨hsp, hbp, h14, h15, rfl, hkept, h12, h13, hin, hfoldF, hlive', hlok', htl'⟩
           · simp only [Cells, DeclCells, OrderCells, L.v_bnd, BndCells, K.vb_memo, MemoCells]
             simp only [StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
             rw [← h14S, ← h13]
             xnorm_at hm
             xsep hm
           · omega)
        | (xcut (.next p.1 p.2)
           · exact ⟨hsp, hbp, h14, h15, rfl, hkept, h12, h13, hin, hfoldF, hlive', hlok', Or.inr htl'⟩
           · simp only [Cells, DeclCells, OrderCells, L.v_bnd, BndCells, K.vb_memo, MemoCells]
             simp only [StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
             rw [← h14S, ← h13]
             xnorm_at hm
             xsep hm
           · omega)
  ·
    rename_i hge
    rw [h12, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    xend
    have hn : s.regs.rbx.toBitVec.toNat = x.os.length := by omega
    have hall : x.rs.take s.regs.rbx.toBitVec.toNat = x.rs := by rw [hn, ← hlen, List.take_length]
    have hfold' : FoldF I L.Fl x.σ0 x.g0 x.rs σ g := hall ▸ hfold
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, hbp, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [← hsp]; bv_omega
    · apply sysv_ret_mem (by omega)
      simp only [foldFC]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (fun m' hm' => ⟨(σ, g), pure_intro hfold' m' hm'⟩)))) ?_
      simp only [StackCells, MachineData.noMem]
      rw [stack_split hroomT, frame32, memRegion_zero, ← hrsp8]
      rw [← hsp]
      simp only [Cells, DeclCells, OrderCells]
      rw [← h14S, ← h13]
      have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
      xnormt
      xsep hm'

set_option maxHeartbeats 4000000 in
theorem r_flushR {k : Nat} (hk : XInfixAt codeR k)
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t)
    (hal : Kraken.X64.Stack.EntryAligned t) (σ : I.P.St) (g : I.G) :
    (cuts I L x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) (.flush σ g) := by
  xenter hk
  obtain ⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hin, hfold, hliveA, hlok, htl⟩ := hpre
  obtain ⟨h14t, h15t, hshape, hos32, ⟨hlen, hrecs⟩, -, -, hroom, -⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, hrO, harea⟩ := hacc
  simp only [room] at hroom
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [← hsp]; bv_omega
  have hroomT : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from hrsp8]
    exact harea.below hroomT
  have hroomS : x.lo.toNat + (4096 + 32) ≤ (s.regs.rsp.toBitVec - 8).toNat := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 from hrsp8,
      BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hne : x.rs.take (s.regs.rbx.toBitVec.toNat + 1) ≠ [] := by
    intro h
    have h' := congrArg List.length h
    rw [List.length_take, List.length_nil] at h'
    omega
  simp only [Cells, DeclCells, OrderCells]
  rw [← h14S, ← h13]
  xrun hk
  xcallHe hf with (⟨x.S, x.B, x.d, σ, g, x.lo⟩ : LArgs I) (frame := F)
  case hd => omega
  case hmem =>
    simp only [flushCR, Cells, DeclCells, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    rw [← h14S]
    xnormt
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this
    rw [← hsp] at this; bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨h14S, by show s.regs.r15.toBitVec = _; rw [h15]; exact h15t, hshape, hlok, hroomS, htl⟩
  case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea8⟩
  case hstk => exact harea8.guard (by have := harea8.1; omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
    intro s2 _
    simp only [flushCR]
    refine wpS_open1 (fun p hp => ?_)
    obtain ⟨hFl, -, hlok', htl'⟩ := hp
    xrun hk
    xcut (.next p.1 p.2)
    · exact ⟨hsp, hbp, h14, h15, rfl, hkept, h12, h13, hin, FoldF.flush hfold hne hFl,
        fun r hr => L.liveF_flush _ _ _ _ _ (hliveA r hr) hFl, hlok', Or.inr htl'⟩
    · simp only [Cells, DeclCells, OrderCells]
      simp only [Cells, DeclCells, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
      rw [← h14S, ← h13]
      rw [← h14S] at hm
      xnorm_at hm
      xsep hm
    · omega

/-- The step to the next record: `i := i + 1`, back to the loop head. -/
theorem r_nextR {k : Nat} (hk : XInfixAt codeR k) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t)
    (σ : I.P.St) (g : I.G) :
    (cuts I L x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) (.next σ g) := by
  xenter hk
  obtain ⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hin, hfold, hliveA, hlok, htl⟩ := hpre
  obtain ⟨h14t, h15t, hshape, hos32, ⟨hlen, hrecs⟩, -, -, hroom, -⟩ := hargs
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  simp only [Cells, DeclCells, OrderCells]
  rw [← h14S, ← h13]
  xrun hk
  have hb1 : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  xcut (.loop σ g)
  · refine ⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, by rw [hb1]; omega, ?_, hliveA, hlok, htl⟩
    rw [hb1]; exact hfold
  · simp only [Cells, DeclCells, OrderCells]
    rw [← h14S, ← h13]
    xnorm_at hm
    xsep hm
  · rw [hb1]; omega

/-! ## The theorem -/

/-- **`drv_fold` meets `foldFC I L`** (the model's fold with a flush step after any record, `FoldF`) in the knot's
form, on every host that holds its code (at any placement `k`), whose `decl_step` meets `stepC I` and whose
`cap_flush` meets `flushCR I L`, for every view `I` and every flush interface `L` whose view holds the six words of the
tables that forget (`K`). -/
theorem drvFoldFR_meets_code (K : MemoSplit L) {k : Nat} (hk : XInfixAt codeR k)
    (hs : (stepC I).Meets 0 (Kraken.Labels.label! "decl_step"))
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    (foldFC I L).Meets 0 (Kraken.Labels.label! "drv_fold") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts I L x R ra t).runs_label
    (fun
      | .entry => r_entryR I L hk x R ra t hargs hacc
      | .loop σ g => r_loopR I L K hk hs x R ra t hargs hacc hal σ g
      | .flush σ g => r_flushR I L hk hf x R ra t hargs hacc hal σ g
      | .next σ g => r_nextR I L hk x R ra t hargs hacc σ g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem

end ConLecheX86.F2.Cap16.DrvFoldR
