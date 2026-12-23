import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Env.BlockFold
import ConLecheX86Text.G6b2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env ConLecheX86.Prove.Env.LitRes ConLecheX86.Prove.Env.Block

namespace ConLecheX86.Prove.Env.InstallBlock

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
env_install_block:
  subq $8, %rsp
  testq %rsi, %rsi
  je env_install_block__done
  movq %rsi, %r9
  movq %rdi, %r10
  movq 1248(%r14), %r11⸩

def b1 : Program := ⸨prog|
env_install_block__loop:
  leaq (%r11,%r10,8), %r8
  movl 8(%r8), %edi
  movl %r10d, 16(%r15,%rdi,8)
  callq env_lit_res
  movl 4(%r8), %eax
  addq %rax, %r10
  subq $1, %r9
  jne env_install_block__loop⸩

def b2 : Program := ⸨prog|
env_install_block__done:
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.G6b2.fn.env_install_block := by rfl

/-! ## The contract -/

/-- The ghost values of a call: the arena words, the H cells, the word at `S + 704`, ENV's base and words, the
first CREC's word offset and the number of CRECs. -/
structure Args where
  ws : List (BitVec 64)
  hs : List (BitVec 32)
  lr : BitVec 64
  eb : BitVec 64
  ews : List (BitVec 64)
  j0 : Nat
  n : Nat

/-- The CREC offsets of the block. -/
def Args.offs (x : Args) : List Nat := chainOffs x.ews x.j0 x.n

/-- The cells: the arena, the H cells, the word at `S + 704`, `S_ENV_BASE`, ENV. -/
def cells (x : Args) (S B : BitVec 64) (ws : List (BitVec 64)) (lr : BitVec 64) : SepProp :=
  (B ↦₆₄* ws) ∗ ((S + 8192#64) ↦₃₂* x.hs) ∗ ((S + 704#64) ↦₆₄ lr) ∗ ((S + 1248#64) ↦₆₄ x.eb) ∗
    (x.eb ↦₆₄* x.ews)

/-- What the ghost values must satisfy: `env_lit_res`'s H slots and literal names inside the arena; every CREC of
the chain inside ENV (its words 0 and 1) with an offset below `2^32`, and its name word inside the arena. -/
def ArgsOK (x : Args) : Prop :=
  101 ≤ x.hs.length ∧ (∀ i ∈ litSlots, hsl x.hs i + 3 ≤ x.ws.length) ∧
    ∀ o ∈ x.offs, o + 2 ≤ x.ews.length ∧ o < 2 ^ 32 ∧ nameAt x.ews o + 3 ≤ x.ws.length

variable [XHost]

/-- **The contract of `env_install_block`** (System V; `rdi` = `j0`, `rsi` = `n`; `r14` = S, `r15` = B). -/
def blockMC : Contract Args where
  pre x t := cells x t.regs.r14.toBitVec t.regs.r15.toBitVec x.ws x.lr
  args x t := t.regs.rdi.toBitVec.toNat = x.j0 ∧ t.regs.rsi.toBitVec.toNat = x.n ∧ ArgsOK x
  post x t _ := cells x t.regs.r14.toBitVec t.regs.r15.toBitVec (foldM x.ews x.hs x.ws x.lr x.offs).1
    (foldM x.ews x.hs x.ws x.lr x.offs).2
  acc x t := WrOK t.regs.r15.toBitVec (8 * x.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧
    WrOK (t.regs.r14.toBitVec + 704#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1248#64) 8 ∧ RdOK x.eb (8 * x.ews.length)

/-! ## Cuts -/

inductive Cut | entry | loop

/-- The arena words and the word at `S + 704` with `m` CRECs left. -/
def done (x : Args) (m : Nat) : List (BitVec 64) × BitVec 64 :=
  foldM x.ews x.hs x.ws x.lr (x.offs.take (x.n - m))

def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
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

/-- The grant of `dg + 16` bytes below the entry `rsp` `r`: the pad word, the call's return slot, the callee's
grant. -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by omega) hd, show dg + 16 - 8 = dg + 8 by omega]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by omega) (by omega), show dg + 8 - 8 = dg by omega]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  rw [hb, hc]

/-- A return: what the contract's outcome asks, from the frame as the epilogue leaves it. -/
theorem blk_ret {dg : Nat} (hd : dg + 16 < 2 ^ 64) {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg) dg ∗
      (cells x t.regs.r14.toBitVec t.regs.r15.toBitVec (foldM x.ews x.hs x.ws x.lr x.offs).1
        (foldM x.ews x.hs x.ws x.lr x.offs).2 ∗ R)) :
    blockMC.Outcome (dg + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  rw [grant_pad_call _ _ hd]
  refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  simp only [blockMC, MachineData.noMem]
  xsep hm

theorem done_full (x : Args) : done x 0 = foldM x.ews x.hs x.ws x.lr x.offs := by
  simp only [done, Nat.sub_zero]
  rw [List.take_of_length_le (by simp [Args.offs, chainOffs_length])]

/-- One more CREC done: the next step of the fold. -/
theorem done_step (x : Args) {m : Nat} (h1 : 1 ≤ m) (hm : m ≤ x.n) :
    done x (m - 1) = stepM x.ews x.hs (done x m) (x.offs.getD (x.n - m) 0) := by
  have hi : x.n - m < x.offs.length := by rw [Args.offs, chainOffs_length]; omega
  simp only [done]
  rw [show x.n - (m - 1) = x.n - m + 1 by omega, take_succ_getD _ _ hi, foldM_append]

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (blockMC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hok⟩, hacc, hstk⟩ := hpre
  have hacc_t : blockMC.acc x t := by
    simp only [blockMC] at hacc ⊢; rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]; exact hacc
  obtain ⟨hwB, hrH, hwL, hrE, hrV⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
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
        bv_omega
      · show 1 ≤ s.regs.rsi.toBitVec.toNat; omega
      · show s.regs.rsi.toBitVec.toNat ≤ x.n; omega
      · show s.regs.rdi.toBitVec.toNat = x.offs.getD (x.n - s.regs.rsi.toBitVec.toNat) 0
        rw [hsi, Nat.sub_self, hdi, Args.offs, chainOffs_getD_zero _ _ _ (by omega)]
      · have e : s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg =
            s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16) := by
          rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
        rw [e]; exact hstk.1
      · have e : s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dg =
            s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16) := by
          rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
        rw [e]; exact hstk.2
    · show SepProp.Satisfies _ _
      simp only [cells, done, hsi, Nat.sub_self, List.take_zero, foldM, List.foldl_nil]
      rw [← h14, ← h15]
      rw [grant_pad_call _ _ hdg] at hm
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
    simp only [cells, foldM, List.foldl_nil]
    rw [← hsp, ← h14, ← h15]
    rw [grant_pad_call _ _ hdg] at hm
    xnorm_at hm
    show m ⊨ _
    xsep hm

theorem r_loop {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hlit : litResC.Meets dg (Kraken.Labels.label! "env_lit_res"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (blockMC.Outcome (dg + 16) x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hal, hsaved, hdf, hkept, hok, hacc_t, hm1, hmn, h10, h11, hsr, hsw⟩ := hpre
  have hacc_t' := hacc_t
  obtain ⟨hwB, hrH, hwL, hrE, hrV⟩ := hacc_t'
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hi : x.n - s.regs.r9.toBitVec.toNat < x.offs.length := by rw [Args.offs, chainOffs_length]; omega
  have hmo : x.offs.getD (x.n - s.regs.r9.toBitVec.toNat) 0 ∈ x.offs := by
    rw [getD_eq' hi]; exact List.getElem_mem hi
  obtain ⟨ho2, ho32, hon⟩ := hok.2.2 _ hmo
  rw [← h10] at ho2 ho32 hon
  have hlen : (done x s.regs.r9.toBitVec.toNat).1.length = x.ws.length := foldM_length _ _ _ _ _
  have hnmv := lo32_toNat (x.ews.getD (s.regs.r10.toBitVec.toNat + 1) 0#64)
  have hst : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.ews.getD (s.regs.r10.toBitVec.toNat + 1) 0#64 >>> 0))).toNat
      + 3 ≤ (done x s.regs.r9.toBitVec.toNat).1.length := by
    rw [hnmv, hlen]; exact hon
  simp only [← h14, ← h15] at hwB hrH hwL hrE ⊢
  simp only [cells]
  rw [← h11]
  rw [← h11] at hrV
  xrun hk
  have hw32 : BitVec.setWidth 32 s.regs.r10.toBitVec = BitVec.ofNat 32 s.regs.r10.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  rw [hnmv, hw32]
  have hlen1 : (setNW (done x s.regs.r9.toBitVec.toNat).1 (nameAt x.ews s.regs.r10.toBitVec.toNat)
      s.regs.r10.toBitVec.toNat).length = x.ws.length := by rw [setNW_length, hlen]
  xcallHe hlit with (⟨setNW (done x s.regs.r9.toBitVec.toNat).1 (nameAt x.ews s.regs.r10.toBitVec.toNat)
      s.regs.r10.toBitVec.toNat, x.hs, (done x s.regs.r9.toBitVec.toNat).2, nameAt x.ews s.regs.r10.toBitVec.toNat⟩ :
      LitRes.Args) (frame := F)
  case hd => omega
  case hmem =>
    unfold litResC
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, setNW_def, nameAt_def]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    unfold litResC
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hnmv, ?_, hok.1, fun i hi => by rw [hlen1]; exact hok.2.1 i hi⟩
    exact Nat.mod_lt _ (by decide)
  case hacc =>
    unfold litResC
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [hlen1]; exact RdOK.of_wr hwB, hrH, hwL⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega),
      hsw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega)⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    unfold litResC Keeps at hres
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
    obtain ⟨hrax, hrsi, hrdi, hr8, hr9, hr10, hr11⟩ := hres
    unfold litResC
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
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      have hi1 : x.n - s.regs.r9.toBitVec.toNat + 1 < x.n := by omega
      xcut .loop
      · refine ⟨hsp, hal, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hok, hacc_t, ?_, ?_, ?_, h11, hsr, hsw⟩
        · show 1 ≤ (s.regs.r9.toBitVec - 1#64).toNat; omega
        · show (s.regs.r9.toBitVec - 1#64).toNat ≤ x.n; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.ews.getD s.regs.r10.toBitVec.toNat 0#64 >>> 32)) +
              s.regs.r10.toBitVec).toNat = x.offs.getD (x.n - (s.regs.r9.toBitVec - 1#64).toNat) 0
          rw [h9, show x.n - (s.regs.r9.toBitVec.toNat - 1) = x.n - s.regs.r9.toBitVec.toNat + 1 by omega,
            Args.offs, chainOffs_getD_succ _ _ _ _ hi1, ← Args.offs, ← h10, BitVec.toNat_add, hsz]
          have e : crecSize x.ews s.regs.r10.toBitVec.toNat =
              ConLecheX86.Prove.Store.fld (x.ews.getD s.regs.r10.toBitVec.toNat 0#64) 32 32 := rfl
          have hlt : ConLecheX86.Prove.Store.fld (x.ews.getD s.regs.r10.toBitVec.toNat 0#64) 32 32 < 2 ^ 32 :=
            Nat.mod_lt _ (by decide)
          rw [e]
          omega
      · show SepProp.Satisfies _ _
        rw [show (s.regs.r9.toBitVec - 1#64).toNat = s.regs.r9.toBitVec.toNat - 1 from h9, hstep]
        simp only [stepM, cells]
        rw [← h14, ← h15, ← h11]
        xsep hm
      · show (s.regs.r9.toBitVec - 1#64).toNat < s.regs.r9.toBitVec.toNat
        omega
    ·
      rename_i hc
      have h1 : s.regs.r9.toBitVec.toNat = 1 := by rw [hc]; rfl
      xend
      refine blk_ret hdg (by rw [hsp]; bv_omega) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
      rw [← done_full, show (0 : Nat) = s.regs.r9.toBitVec.toNat - 1 by omega, hstep]
      simp only [stepM, cells]
      rw [hsp, ← h14, ← h15, ← h11]
      show m ⊨ _
      xnormt
      xsep hm

theorem blockM_meets_code {k : Nat} (hk : XInfixAt code k) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hlit : litResC.Meets dg (Kraken.Labels.label! "env_lit_res")) :
    blockMC.Meets (dg + 16) (Kraken.Labels.label! "env_install_block") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg hdg x R ra t | .loop => r_loop hk dg hdg hlit x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`env_install_block` meets its machine contract.** The code the reader reads from the pinned text of
`env_install_block`, placed anywhere in any host program, meets `blockMC` with reservation
`dg + 16` whenever the code at `env_lit_res` meets `litResC` with reservation `dg`: for every `j0` in `rdi` and `n`
in `rsi` whose CREC chain lies inside ENV with its name words inside the arena (`ArgsOK`), the call returns with
the System V registers kept, the arena and the word at `S + 704` being `foldM` of the chain, ENV and the H cells
unchanged, and the caller's frame unchanged. -/
theorem env_install_block_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.G6b2.fn.env_install_block k) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hlit : litResC.Meets dg (Kraken.Labels.label! "env_lit_res")) :
    blockMC.Meets (dg + 16) (Kraken.Labels.label! "env_install_block") :=
  blockM_meets_code (code_eq_text ▸ hk) hdg hlit

end ConLecheX86.Prove.Env.InstallBlock
