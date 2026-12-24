import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.FldSimp
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.InstallBlock

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env ConLecheX86.Prove.Env.LitRes ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.LitRes ConLecheX86.F2.Prove.Env.Block

namespace ConLecheX86.F2.Prove.Env.InstallBlock
open_if_ns ConLecheX86.Prove.Env.InstallBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env ConLecheX86.Prove.Env.InstallBlock

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-- `env_install_block:` (6 instructions). -/
def b0 : Program := ⸨prog|
env_install_block:
  subq $8, %rsp
  testq %rsi, %rsi
  je env_install_block__done
  movq %rsi, %r9
  movq %rdi, %r10
  movq 1248(%r14), %r11⸩

/-- `env_install_block__loop:` (8 instructions). -/
def b1 : Program := ⸨prog|
env_install_block__loop:
  leaq (%r11,%r10,8), %r8
  movl 8(%r8), %edi
  movl %r10d, 16(%r15,%rdi,4)
  callq env_lit_res
  movl 4(%r8), %eax
  addq %rax, %r10
  subq $1, %r9
  jne env_install_block__loop⸩

/-- `env_install_block__done:` (2 instructions). -/
def b2 : Program := ⸨prog|
env_install_block__done:
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The contract -/

/-- The ghost values of a call: the arena words, the H cells, the word at `S + 704`, ENV's base and words, the
first CREC's word offset and the number of CRECs. -/
structure Args where
  ws : List (BitVec 32)
  hs : List (BitVec 32)
  lr : BitVec 64
  eb : BitVec 64
  ews : List (BitVec 64)
  j0 : Nat
  n : Nat

/-- The CREC offsets of the block. -/
def Args.offs (x : Args) : List Nat := chainOffs x.ews x.j0 x.n

/-- The cells: the arena, the H cells, the word at `S + 704`, `S_ENV_BASE`, ENV. -/
def cells (x : Args) (S B : BitVec 64) (ws : List (BitVec 32)) (lr : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 B ws) ∗ ((S + 8192#64) ↦₃₂* x.hs) ∗ ((S + 704#64) ↦₆₄ lr) ∗ ((S + 1248#64) ↦₆₄ x.eb) ∗
    (x.eb ↦₆₄* x.ews)

/-- What the ghost values must satisfy: `env_lit_res`'s H slots and literal names inside the arena; every CREC of
the chain inside ENV (its words 0 and 1) with an offset below `2^32`, and its name word inside the arena. -/
def ArgsOK (x : Args) : Prop :=
  101 ≤ x.hs.length ∧ (∀ i ∈ litSlots, hsl x.hs i + 5 ≤ x.ws.length) ∧
    ∀ o ∈ x.offs, o + 2 ≤ x.ews.length ∧ o < 2 ^ 32 ∧ nameAt x.ews o + 5 ≤ x.ws.length

variable [XHost]

/-- **The contract of `env_install_block`** (System V; `rdi` = `j0`, `rsi` = `n`; `r14` = S, `r15` = B). -/
def blockMC : Contract Args where
  pre x t := cells x t.regs.r14.toBitVec t.regs.r15.toBitVec x.ws x.lr
  args x t := t.regs.rdi.toBitVec.toNat = x.j0 ∧ t.regs.rsi.toBitVec.toNat = x.n ∧ ArgsOK x
  post x t _ := cells x t.regs.r14.toBitVec t.regs.r15.toBitVec (ConLecheX86.F2.Prove.Env.Block.foldM x.ews x.hs x.ws x.lr x.offs).1
    (ConLecheX86.F2.Prove.Env.Block.foldM x.ews x.hs x.ws x.lr x.offs).2
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧
    WrOK (t.regs.r14.toBitVec + 704#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1248#64) 8 ∧ RdOK x.eb (8 * x.ews.length) ∧
    ∀ o ∈ x.offs, WrOK (t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * nameAt x.ews o + 16)) 4

/-! ## Cuts -/

/-- The arena words and the word at `S + 704` with `m` CRECs left. -/
def done (x : Args) (m : Nat) : List (BitVec 32) × BitVec 64 :=
  ConLecheX86.F2.Prove.Env.Block.foldM x.ews x.hs x.ws x.lr (x.offs.take (x.n - m))

def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.Env.InstallBlock.Cut where
  lab | .entry => "env_install_block" | .loop => "env_install_block__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ blockMC.args x s ∧ blockMC.acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
    | .loop => fun s => t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ ArgsOK x ∧ blockMC.acc x t ∧
        1 ≤ s.regs.r9.toBitVec.toNat ∧ s.regs.r9.toBitVec.toNat ≤ x.n ∧
        s.regs.r10.toBitVec.toNat = x.offs.getD (x.n - s.regs.r9.toBitVec.toNat) 0 ∧
        s.regs.r11.toBitVec = x.eb ∧
        RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 24) ∧
        WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 24)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (blockMC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        (cells x t.regs.r14.toBitVec t.regs.r15.toBitVec (done x s.regs.r9.toBitVec.toNat).1
          (done x s.regs.r9.toBitVec.toNat).2 ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.r9.toBitVec.toNat

/-- A return: what the contract's outcome asks, from the frame as the epilogue leaves it. -/
theorem blk_ret {dg : Nat} (hd : dg + 16 < 2 ^ 64) {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg) dg ∗
      (cells x t.regs.r14.toBitVec t.regs.r15.toBitVec (ConLecheX86.F2.Prove.Env.Block.foldM x.ews x.hs x.ws x.lr x.offs).1
        (ConLecheX86.F2.Prove.Env.Block.foldM x.ews x.hs x.ws x.lr x.offs).2 ∗ R)) :
    blockMC.Outcome (dg + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  rw [ConLecheX86.Prove.Env.InstallBlock.grant_pad_call _ _ hd]
  refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  simp only [blockMC, MachineData.noMem]
  xsep hm

theorem done_full (x : Args) : done x 0 = ConLecheX86.F2.Prove.Env.Block.foldM x.ews x.hs x.ws x.lr x.offs := by
  simp only [done, Nat.sub_zero]
  rw [List.take_of_length_le (by simp [Args.offs, chainOffs_length])]

/-- One more CREC done: the next step of the fold. -/
theorem done_step (x : Args) {m : Nat} (h1 : 1 ≤ m) (hm : m ≤ x.n) :
    done x (m - 1) = ConLecheX86.F2.Prove.Env.Block.stepM x.ews x.hs (done x m) (x.offs.getD (x.n - m) 0) := by
  have hi : x.n - m < x.offs.length := by rw [Args.offs, chainOffs_length]; lia
  simp only [done]
  rw [show x.n - (m - 1) = x.n - m + 1 by lia, take_succ_getD _ _ hi, ConLecheX86.F2.Prove.Env.Block.foldM_append]

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (blockMC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hok⟩, hacc, hstk⟩ := hpre
  have hacc_t : blockMC.acc x t := by
    simp only [blockMC] at hacc ⊢; rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]; exact hacc
  obtain ⟨hwB, hrH, hwL, hrE, hrV, -⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  simp only [blockMC, MachineData.noMem] at hwB hrH hwL hrE ⊢
  rw [← h14, ← h15]
  simp only [cells]
  xrun hk
  ·
    rename_i hc
    have hn : x.n ≠ 0 := by
      intro h0; rw [h0] at hsi; apply (beq_eq_false_iff_ne.mp hc); exact BitVec.eq_of_toNat_eq (by simpa using hsi)
    xcut .loop
    · refine ⟨?_, ?_, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hok, hacc_t, ?_, ?_, ?_, rfl, ?_, ?_⟩
      · rw [hsp]
      · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show 1 ≤ s.regs.rsi.toBitVec.toNat; lia
      · show s.regs.rsi.toBitVec.toNat ≤ x.n; lia
      · show s.regs.rdi.toBitVec.toNat = x.offs.getD (x.n - s.regs.rsi.toBitVec.toNat) 0
        rw [hsi, Nat.sub_self, hdi, Args.offs, chainOffs_getD_zero _ _ _ (by lia)]
      · have e : s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg =
            s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16) := by
          rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]; exact hstk.1
      · have e : s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg =
            s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16) := by
          rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]; exact hstk.2
    · show SepProp.Satisfies _ _
      simp only [cells, done, hsi, Nat.sub_self, List.take_zero, ConLecheX86.F2.Prove.Env.Block.foldM, List.foldl_nil]
      rw [← h14, ← h15]
      rw [ConLecheX86.Prove.Env.InstallBlock.grant_pad_call _ _ hdg] at hm
      xnorm_at hm
      xsep hm
    · show s.regs.rsi.toBitVec.toNat < 2 ^ 64
      exact s.regs.rsi.toBitVec.isLt
  ·
    rename_i hc
    have hn : x.n = 0 := by rw [← hsi, hc]; rfl
    xend
    have hoffs : x.offs = [] := by rw [Args.offs, hn]; rfl
    refine blk_ret hdg (by rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
    rw [hoffs]
    simp only [cells, ConLecheX86.F2.Prove.Env.Block.foldM, List.foldl_nil]
    rw [← hsp, ← h14, ← h15]
    rw [ConLecheX86.Prove.Env.InstallBlock.grant_pad_call _ _ hdg] at hm
    xnorm_at hm
    show m ⊨ _
    xsep hm

theorem r_loop {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hlit : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets dg (Kraken.Labels.label! "env_lit_res"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (blockMC.Outcome (dg + 16) x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hal, hsaved, hdf, hkept, hok, hacc_t, hm1, hmn, h10, h11, hsr, hsw⟩ := hpre
  have hacc_t' := hacc_t
  obtain ⟨hwB, hrH, hwL, hrE, hrV, hwN⟩ := hacc_t'
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hi : x.n - s.regs.r9.toBitVec.toNat < x.offs.length := by rw [Args.offs, chainOffs_length]; lia
  have hmo : x.offs.getD (x.n - s.regs.r9.toBitVec.toNat) 0 ∈ x.offs := by
    rw [getD_eq' hi]; exact List.getElem_mem hi
  obtain ⟨ho2, ho32, hon⟩ := hok.2.2 _ hmo
  rw [← h10] at ho2 ho32 hon
  have hlen : (done x s.regs.r9.toBitVec.toNat).1.length = x.ws.length := ConLecheX86.F2.Prove.Env.Block.foldM_length _ _ _ _ _
  have hnmv := lo32_toNat (x.ews.getD (s.regs.r10.toBitVec.toNat + 1) 0#64)
  have hst : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.ews.getD (s.regs.r10.toBitVec.toNat + 1) 0#64 >>> 0))).toNat
      + 5 ≤ (done x s.regs.r9.toBitVec.toNat).1.length := by
    rw [hnmv, hlen]; exact hon
  have hWN : WrOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.ews.getD (s.regs.r10.toBitVec.toNat + 1) 0#64 >>> 0)) * 4#64 + 16#64) 4 := by
    rw [show (16#64) = BitVec.ofNat 64 16 from rfl, ConLecheX86.Prove.Store.unit_adr hnmv, h10]
    have := hwN _ hmo
    rw [← h15] at this
    exact this
  simp only [← h14, ← h15] at hwB hrH hwL hrE ⊢
  simp only [cells]
  rw [← h11]
  rw [← h11] at hrV
  xrun hk
  have hw32 : BitVec.setWidth 32 s.regs.r10.toBitVec = BitVec.ofNat 32 s.regs.r10.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  rw [hnmv, hw32]
  have hlen1 : (ConLecheX86.F2.Prove.Env.Block.setNW (done x s.regs.r9.toBitVec.toNat).1 (nameAt x.ews s.regs.r10.toBitVec.toNat)
      s.regs.r10.toBitVec.toNat).length = x.ws.length := by rw [ConLecheX86.F2.Prove.Env.Block.setNW_length, hlen]
  xcallHe hlit with (⟨ConLecheX86.F2.Prove.Env.Block.setNW (done x s.regs.r9.toBitVec.toNat).1 (nameAt x.ews s.regs.r10.toBitVec.toNat)
      s.regs.r10.toBitVec.toNat, x.hs, (done x s.regs.r9.toBitVec.toNat).2, nameAt x.ews s.regs.r10.toBitVec.toNat⟩ :
      ConLecheX86.F2.Prove.Env.LitRes.Args) (frame := F)
  case hd => lia
  case hmem =>
    unfold ConLecheX86.F2.Prove.Env.LitRes.litResC
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ConLecheX86.F2.Prove.Env.Block.setNW_def, nameAt_def]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    unfold ConLecheX86.F2.Prove.Env.LitRes.litResC
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hnmv, ?_, hok.1, fun i hi => by rw [hlen1]; exact hok.2.1 i hi⟩
    exact Nat.mod_lt _ (by decide)
  case hacc =>
    unfold ConLecheX86.F2.Prove.Env.LitRes.litResC
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [hlen1]; exact hwB, hrH, hwL⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; lia),
      hsw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; lia)⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    unfold ConLecheX86.F2.Prove.Env.LitRes.litResC Keeps at hres
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
    obtain ⟨hrax, hrsi, hrdi, hr8, hr9, hr10, hr11⟩ := hres
    unfold ConLecheX86.F2.Prove.Env.LitRes.litResC
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hr8, hr9, hr10, hr11]
    have hsz := hi32_toNat (x.ews.getD s.regs.r10.toBitVec.toNat 0#64)
    have hstep := done_step x hm1 hmn
    rw [← h10] at hstep
    xrun hk
    ·
      rename_i hc
      have hne : s.regs.r9.toBitVec.toNat ≠ 1 := by
        intro h1; apply (beq_eq_false_iff_ne.mp hc); exact BitVec.eq_of_toNat_eq (by simpa using h1)
      have h9 : (s.regs.r9.toBitVec - 1#64).toNat = s.regs.r9.toBitVec.toNat - 1 := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
      have hi1 : x.n - s.regs.r9.toBitVec.toNat + 1 < x.n := by lia
      xcut .loop
      · refine ⟨hsp, hal, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hok, hacc_t, ?_, ?_, ?_, h11, hsr, hsw⟩
        · show 1 ≤ (s.regs.r9.toBitVec - 1#64).toNat; lia
        · show (s.regs.r9.toBitVec - 1#64).toNat ≤ x.n; lia
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.ews.getD s.regs.r10.toBitVec.toNat 0#64 >>> 32)) +
              s.regs.r10.toBitVec).toNat = x.offs.getD (x.n - (s.regs.r9.toBitVec - 1#64).toNat) 0
          rw [h9, show x.n - (s.regs.r9.toBitVec.toNat - 1) = x.n - s.regs.r9.toBitVec.toNat + 1 by lia,
            Args.offs, chainOffs_getD_succ _ _ _ _ hi1, ← Args.offs, ← h10, BitVec.toNat_add, hsz]
          have e : crecSize x.ews s.regs.r10.toBitVec.toNat =
              ConLecheX86.Prove.Store.fld (x.ews.getD s.regs.r10.toBitVec.toNat 0#64) 32 32 := rfl
          have hlt : ConLecheX86.Prove.Store.fld (x.ews.getD s.regs.r10.toBitVec.toNat 0#64) 32 32 < 2 ^ 32 :=
            Nat.mod_lt _ (by decide)
          rw [e]
          lia
      · show SepProp.Satisfies _ _
        rw [show (s.regs.r9.toBitVec - 1#64).toNat = s.regs.r9.toBitVec.toNat - 1 from h9, hstep]
        simp only [ConLecheX86.F2.Prove.Env.Block.stepM, cells]
        rw [← h14, ← h15, ← h11]
        xsep hm
      · show (s.regs.r9.toBitVec - 1#64).toNat < s.regs.r9.toBitVec.toNat
        lia
    ·
      rename_i hc
      have h1 : s.regs.r9.toBitVec.toNat = 1 := by rw [hc]; rfl
      xend
      refine blk_ret hdg (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
      rw [← done_full, show (0 : Nat) = s.regs.r9.toBitVec.toNat - 1 by lia, hstep]
      simp only [ConLecheX86.F2.Prove.Env.Block.stepM, cells]
      rw [hsp, ← h14, ← h15, ← h11]
      show m ⊨ _
      xnormt
      xsep hm

theorem blockM_meets_code {k : Nat} (hk : XInfixAt code k) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hlit : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets dg (Kraken.Labels.label! "env_lit_res")) :
    blockMC.Meets (dg + 16) (Kraken.Labels.label! "env_install_block") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg hdg x R ra t | .loop => r_loop hk dg hdg hlit x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.Env.InstallBlock
