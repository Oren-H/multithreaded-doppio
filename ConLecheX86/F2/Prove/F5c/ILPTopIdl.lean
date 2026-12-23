import ConLecheX86.F2.Prove.F5c.ILPTopCuts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F5c.ILPGoConst

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells kILP)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc ilpC ilpGoC)

namespace ConLecheX86.F2.Prove.F5c.ILPTop

variable [XHost]

omit [XHost] in
/-- A 4-byte load at the u32 cell `m` of a word list (`(%rsi,%r8,4)`), as the normaliser writes it. -/
theorem rd32 {W : List (BitVec 64)} {B ea : BitVec 64} {m : Nat} (h : (ea - B).toNat = 4 * m) :
    BitVec.setWidth 32 (W.getD ((ea - B).toNat / 8) 0#64 >>> (8 * ((ea - B).toNat % 8))) =
      BitVec.ofNat 32 (u32Of W m) := by
  rw [h]
  have e1 : 4 * m / 8 = m / 2 := by omega
  have e2 : 8 * (4 * m % 8) = 32 * (m % 2) := by omega
  rw [e1, e2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u32Of, Nat.shiftRight_eq_div_pow]
  have : (W.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
/-- A 4-byte load at the cell `i` of a buffer of u32 cells. -/
theorem rd32buf {cs : List (BitVec 32)} {L : List Handle} {i : Nat} (h : (cs.getD i 0).toNat = L.getD i 0) :
    cs.getD i 0#32 = BitVec.ofNat 32 (L.getD i 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt (cs.getD i 0).isLt).symm

omit [XHost] in
theorem u32Of_lt (W : List (BitVec 64)) (m : Nat) : u32Of W m < 2 ^ 32 := Nat.mod_lt _ (by decide)

omit [XHost] in
/-- The four places a u32 list can lie, as an equation that leaves the goal alone. -/
theorem uloc_cases (l : ULoc) : (∃ q, l = .arena q) ∨ (∃ q, l = .ext q) ∨
    (∃ a ws q, l = .ro a ws q) ∨ (∃ a cs, l = .buf a cs) := by
  cases l with
  | arena q => exact Or.inl ⟨q, rfl⟩
  | ext q => exact Or.inr (Or.inl ⟨q, rfl⟩)
  | ro a ws q => exact Or.inr (Or.inr (Or.inl ⟨a, ws, q, rfl⟩))
  | buf a cs => exact Or.inr (Or.inr (Or.inr ⟨a, cs, rfl⟩))

omit [XHost] in
/-- A 4-byte load at unit `m` of a list of u32 units held at `B` (the arena): the list's handle `i`, as a
32-bit value (given to the stepper before the step: no search of the memory). -/
theorem rdU32 {P F : SepProp} {B ea : BitVec 64} {us : List (BitVec 32)} {m i : Nat} {L : List Handle}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hea : (ea - B).toNat = 4 * m) (hm : m < us.length)
    (hv : (us.getD m 0).toNat = L.getD i 0) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (BitVec.ofNat 32 (L.getD i 0)) := by
  have e4 : 4 * m / 4 = m := by omega
  have hr := X86WP.Heap.MemRd.of_words32_in h hea (by omega) (by rw [e4]; exact hm)
  rw [e4, u32eq hv] at hr
  exact hr

omit [XHost] in
/-- The tag byte of the node at unit `j` of the arena (`movzbl 0(%r15,%r9,4)`, `r9 = j`). -/
theorem rdTagU {P F : SepProp} {B w9 : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hw : w9.toNat = j) (hj : j < us.length) (_hj4 : 4 * j < 2 ^ 64) :
    X86WP.MemRd (SepProp.Satisfies P) (B + w9 * 4#64) .W8 (BitVec.setWidth 8 (us.getD w9.toNat 0#32)) := by
  have e : w9 * 4#64 = BitVec.ofNat 64 (4 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e, hw]
  exact ConLecheX86.Prove.Store.MemRd.of_words32_unit_lowU (w := .W8) h (by decide) hj

omit [XHost] in
/-- The name of a `param` node at unit `j` of the arena (`movl 8(%r15,%r9,4)`, `r9 = j`): unit `j + 2`. -/
theorem rdNameU {P F : SepProp} {B w9 : BitVec 64} {us : List (BitVec 32)} {j : Nat} {v : BitVec 32}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hw : w9.toNat = j) (hj : j + 2 < us.length)
    (hj4 : 4 * j + 8 < 2 ^ 64) (hv : us.getD (j + 2) 0#32 = v) :
    X86WP.MemRd (SepProp.Satisfies P) (B + w9 * 4#64 + 8#64) .W32 v := by
  have hB := B.isLt
  have hea : (B + w9 * 4#64 + 8#64 - B).toNat = 4 * (j + 2) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw]
    omega
  have e4 : 4 * (j + 2) / 4 = j + 2 := by omega
  have hr := X86WP.Heap.MemRd.of_words32_in h hea (by omega) (by rw [e4]; exact hj)
  rw [e4, hv] at hr
  exact hr

omit [XHost] in
/-- A 4-byte load at u32 cell `m` of a read-only word list at `B` (`ext`, `ro`): the list's handle `i`. -/
theorem rdW64RO {P F : SepProp} {B ea : BitVec 64} {W : List (BitVec 64)} {m i : Nat} {L : List Handle}
    (h : P ⊢ (B ↦₆₄ᵣ* W) ∗ F) (hea : (ea - B).toNat = 4 * m) (hm : m < 2 * W.length)
    (hv : u32Of W m = L.getD i 0) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (BitVec.ofNat 32 (L.getD i 0)) := by
  have hr := X86WP.Heap.MemRd.of_words64RO_in_at (w := .W32) h hea (by simp only [Width.bytes]; omega) (by omega)
  have hr' : X86WP.MemRd (SepProp.Satisfies P) ea .W32
      (BitVec.setWidth 32 (W.getD (4 * m / 8) 0#64 >>> (8 * (4 * m % 8)))) := hr
  have e := rd32 (W := W) hea
  rw [hea] at e
  rw [e, hv] at hr'
  exact hr'

omit [XHost] in
/-- A 4-byte load of a read-only u32 cell (a `buf` list, its cell put at the address by `words32RO_splitB`). -/
theorem rdBuf {P F : SepProp} {a : BitVec 64} {v v' : BitVec 32}
    (h : P ⊢ (a ↦₃₂ᵣ v) ∗ F) (e : v = v') : X86WP.MemRd (SepProp.Satisfies P) a .W32 v' :=
  e ▸ X86WP.Heap.MemRd.of_pts32RO h

set_option hygiene false in
/-- `vs[i]` in the arena: its `MemRd` and read check, given before the step. -/
macro "ldv_a" : tactic => `(tactic| (
  have heaV : (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * (q' + i) := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokV : RdOK (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hrb.within (by rw [heaV]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.vsL.getD i 0))
    (rdU32 (B := s.regs.r15.toBitVec) (m := q' + i) (F := ?_) (by xent) heaV (by omega) (hvv i hilt))
    (fun hrdV => ?_)))

set_option hygiene false in
/-- `vs[i]` in the caller's extra word list. -/
macro "ldv_e" : tactic => `(tactic| (
  have heaV : (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64 - x.L.xb).toNat = 4 * (q' + i) := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokV : RdOK (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hrx.within (by rw [heaV]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.vsL.getD i 0))
    (rdW64RO (B := x.L.xb) (m := q' + i) (F := ?_) (by xent) heaV (by omega) (hvv i hilt))
    (fun hrdV => ?_)))

set_option hygiene false in
/-- `vs[i]` in a read-only word list of its own. -/
macro "ldv_r" : tactic => `(tactic| (
  have heaV : (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64 - va).toNat = 4 * (q' + i) := by
    have := va.isLt
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokV : RdOK (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hvacc.within (by rw [heaV]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.vsL.getD i 0))
    (rdW64RO (B := va) (m := q' + i) (F := ?_) (by xent) heaV (by omega) (hvv i hilt))
    (fun hrdV => ?_)))

set_option hygiene false in
/-- `vs[i]` in a caller's buffer: its cell split out at the address first (undone by `idl_join`). -/
macro "ldv_b" : tactic => `(tactic| (
  rw [← hbp, ConLecheX86.Prove.F9.words32RO_splitB s.regs.rsi.toBitVec s.regs.r8.toBitVec vcs (by omega)]
  have hokV : RdOK (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hvacc.within (by
    have := va.isLt
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.vsL.getD i 0))
    (rdBuf (F := ?_) (by xent) (by rw [hr8]; exact rd32buf (hvv i hilt)))
    (fun hrdV => ?_)))

set_option hygiene false in
/-- `ks[i]` in the arena. -/
macro "ldk_a" : tactic => `(tactic| (
  have heaK : (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * (q + i) := by
    rw [hbx]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokK : RdOK (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hrb.within (by rw [heaK]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.ksL.getD i 0))
    (rdU32 (B := s.regs.r15.toBitVec) (m := q + i) (F := ?_) (by xent) heaK (by omega) (hkv i hilt))
    (fun hrdK => ?_)))

set_option hygiene false in
/-- `ks[i]` in the caller's extra word list. -/
macro "ldk_e" : tactic => `(tactic| (
  have heaK : (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64 - x.L.xb).toNat = 4 * (q + i) := by
    rw [hbx]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokK : RdOK (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hrx.within (by rw [heaK]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.ksL.getD i 0))
    (rdW64RO (B := x.L.xb) (m := q + i) (F := ?_) (by xent) heaK (by omega) (hkv i hilt))
    (fun hrdK => ?_)))

set_option hygiene false in
/-- `ks[i]` in a read-only word list of its own. -/
macro "ldk_r" : tactic => `(tactic| (
  have heaK : (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64 - ka).toNat = 4 * (q + i) := by
    have := ka.isLt
    rw [hbx]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokK : RdOK (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hkacc.within (by rw [heaK]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.ksL.getD i 0))
    (rdW64RO (B := ka) (m := q + i) (F := ?_) (by xent) heaK (by omega) (hkv i hilt))
    (fun hrdK => ?_)))

set_option hygiene false in
/-- `ks[i]` in a caller's buffer. -/
macro "ldk_b" : tactic => `(tactic| (
  rw [← hbx, ConLecheX86.Prove.F9.words32RO_splitB s.regs.rdi.toBitVec s.regs.r8.toBitVec kcs (by omega)]
  have hokK : RdOK (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hkacc.within (by
    have := ka.isLt
    rw [hbx]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
    (a := s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.ksL.getD i 0))
    (rdBuf (F := ?_) (by xent) (by rw [hr8]; exact rd32buf (hkv i hilt)))
    (fun hrdK => ?_)))

set_option hygiene false in
/-- Undo the buffer splits in the memory hypothesis (`skip` where no split was made). -/
macro "idl_join" : tactic => `(tactic| (
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rdi.toBitVec s.regs.r8.toBitVec kcs (by omega), hbx] at hm
    | skip
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rsi.toBitVec s.regs.r8.toBitVec vcs (by omega), hbp] at hm
    | skip))

set_option hygiene false in
/-- The memory at a cut (`idl`, `walk`) or at the return: the cut's memory unfolded the way the entry left it. -/
macro "idl_mem" : tactic => `(tactic| (
  first | rw [ilpC_pre, lpMem_eq] | rw [lpMem_eq]
  simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  rw [← h15, ← hsp]
  idl_join
  xsep hm))

set_option hygiene false in
/-- The common start of the sixteen placements. -/
macro "idl_pre" : tactic => `(tactic| (
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, hlim, hfit⟩,
    ⟨hacc, hVA, hLacc, hwacc, harea⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]))

set_option hygiene false in
/-- The loop's body, the same in the sixteen placements (`lv`, `lk`: the loads of `vs[i]` and `ks[i]` for the placement of each list); each of the four loads is given its `MemRd` before the step
(`rdU32`, `rdTagU`, `rdNameU`), so that the step does not search the memory. -/
macro "idl_bodyM" "[" lv:tactic "]" "[" lk:tactic "]" : tactic => `(tactic| (
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; omega
    obtain ⟨hsr, -⟩ := harea.guard (slack := 32) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; bv_omega)
    xrun hk
    xend
    refine top_ret x.st x.img x.vi x.gen x.ws ?_ hdf hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · idl_mem
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      omega
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by omega)))
    $lv
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; omega
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; omega
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; omega)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by omega) (by omega)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · idl_mem
      · omega
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; omega
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; omega)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by omega) (by omega) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      $lk
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · idl_mem
        · omega
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 := (ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · idl_mem
        · omega))

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the arena and `vs` in the arena. -/
theorem r_idl_aa {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_a] [ldk_a]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the arena and `vs` in the caller's extra word list. -/
theorem r_idl_ae {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_e] [ldk_a]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the arena and `vs` in a read-only word list of its own. -/
theorem r_idl_ar {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_r] [ldk_a]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the arena and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_ab {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_b] [ldk_a]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the caller's extra word list and `vs` in the arena. -/
theorem r_idl_ea {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_a] [ldk_e]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the caller's extra word list and `vs` in the caller's extra word list. -/
theorem r_idl_ee {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_e] [ldk_e]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the caller's extra word list and `vs` in a read-only word list of its own. -/
theorem r_idl_er {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_r] [ldk_e]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in the caller's extra word list and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_eb {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_b] [ldk_e]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a read-only word list of its own and `vs` in the arena. -/
theorem r_idl_ra {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_a] [ldk_r]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a read-only word list of its own and `vs` in the caller's extra word list. -/
theorem r_idl_re {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_e] [ldk_r]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a read-only word list of its own and `vs` in a read-only word list of its own. -/
theorem r_idl_rr {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_r] [ldk_r]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a read-only word list of its own and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_rb {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_b] [ldk_r]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a caller's buffer of u32 cells and `vs` in the arena. -/
theorem r_idl_ba {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)} {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_a] [ldk_b]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a caller's buffer of u32 cells and `vs` in the caller's extra word list. -/
theorem r_idl_be {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)} {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  idl_bodyM [ldv_e] [ldk_b]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a caller's buffer of u32 cells and `vs` in a read-only word list of its own. -/
theorem r_idl_br {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_r] [ldk_b]

set_option maxHeartbeats 4000000 in
/-- `r_idl` with `ks` in a caller's buffer of u32 cells and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_bb {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  idl_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  idl_bodyM [ldv_b] [ldk_b]

/-- **`inst_lparams__idl` meets its cut**, wherever the two lists lie. -/
theorem r_idl {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts V x R ra t).Region ((ilpPC V p).Outcome 0 x R ra t) (.idl i) := by
  rcases uloc_cases x.L.ks with ⟨q, hksl⟩ | ⟨q, hksl⟩ | ⟨ka, kws, q, hksl⟩ | ⟨ka, kcs, hksl⟩ <;>
    rcases uloc_cases x.L.vs with ⟨q', hvsl⟩ | ⟨q', hvsl⟩ | ⟨va, vws, q', hvsl⟩ | ⟨va, vcs, hvsl⟩
  · exact r_idl_aa hk x R ra t i hksl hvsl
  · exact r_idl_ae hk x R ra t i hksl hvsl
  · exact r_idl_ar hk x R ra t i hksl hvsl
  · exact r_idl_ab hk x R ra t i hksl hvsl
  · exact r_idl_ea hk x R ra t i hksl hvsl
  · exact r_idl_ee hk x R ra t i hksl hvsl
  · exact r_idl_er hk x R ra t i hksl hvsl
  · exact r_idl_eb hk x R ra t i hksl hvsl
  · exact r_idl_ra hk x R ra t i hksl hvsl
  · exact r_idl_re hk x R ra t i hksl hvsl
  · exact r_idl_rr hk x R ra t i hksl hvsl
  · exact r_idl_rb hk x R ra t i hksl hvsl
  · exact r_idl_ba hk x R ra t i hksl hvsl
  · exact r_idl_be hk x R ra t i hksl hvsl
  · exact r_idl_br hk x R ra t i hksl hvsl
  · exact r_idl_bb hk x R ra t i hksl hvsl

end ConLecheX86.F2.Prove.F5c.ILPTop
