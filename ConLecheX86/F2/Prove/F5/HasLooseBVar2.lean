import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.Prove (Store.fld)

namespace ConLecheX86.F2.Prove.F5.HLB

/-! ## The internal contract of `has_loose_bvar_in_go` -/

/-- The walk's model on the argument registers: `looseBVarInS st w e d` (`rdi d`, `rsi w`, `rdx e`). -/
def goModel (st : Store) (t : MachineData) : Option Bool :=
  looseBVarInS st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat

/-- What the walk asks of its arguments: `e` decodes; `d + e < 2^33` (every cursor of the walk then stays below
`2^33`: it grows by one per binder entered, each step to a smaller handle). -/
def goNeed (st : Store) (t : MachineData) : Prop :=
  (st.decodeE t.regs.rdx.toBitVec.toNat).isSome ∧
    t.regs.rdi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat < 2 ^ 33

variable [XHost]

/-- **The contract of `has_loose_bvar_in_go`** in the reader form. -/
def goC : Contract RdArgs := readC goNeed goModel

/-- The contract for handles below `n` (the induction: every call goes to a child, a smaller handle). -/
def goBelow (n : Nat) : Contract RdArgs :=
  { goC with args := fun x t => goC.args x t ∧ t.regs.rdx.toBitVec.toNat < n }

def goMNeed (st : Store) (t : MachineData) : Prop :=
  goNeed st t ∧ 0 < t.regs.rsi.toBitVec.toNat ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32

/-- **The contract of `has_loose_bvar_in_go_m`**, the memo walk, in the reader form lent LBV. `goModel` is
unchanged: the memo is observationally pure, so the walk's value is the same `looseBVarInS` read. -/
def goMC : Contract LbvArgs := lbvReadC goMNeed goModel

/-- The contract for handles below `n` (the induction: every call goes to a child, a smaller handle). -/
def goMBelow (n : Nat) : Contract LbvArgs :=
  { goMC with args := fun x t => goMC.args x t ∧ t.regs.rdx.toBitVec.toNat < n }

omit [XHost] in
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
theorem split24 {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : T - 8#64 - 8#64 = T - 16#64 := by bv_omega
  have e2 : T - 16#64 - 8#64 = T - 24#64 := by bv_omega
  rw [split8 (by omega), split8 (r := T - 8#64) (by omega), e1, split8 (r := T - 16#64) (by omega), e2]

omit [XHost] in
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-! ## The cut table of `has_loose_bvar_in_go` -/

inductive GCut | entry | loop (cur c : Nat) | walk (cur c : Nat)

/-- At the loop head (`rsp` = the entry's `rsp - 24`, the three saved words above it): the node `cur` in `rbx`, the
cursor `c` in `rbp`, the window `w` in `r12`; the model's answer of the call is the walk's at `(cur, c)`. -/
def GLoop (n : Nat) (x : RdArgs) (t : MachineData) (cur c : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.rsi ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧
  RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧
  s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rbp.toBitVec.toNat = c ∧ (x.st.decodeE cur).isSome ∧
  t.regs.rdi.toBitVec.toNat ≤ c ∧ c + cur ≤ t.regs.rdi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat ∧
  t.regs.rdi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat < 2 ^ 33 ∧ t.regs.rdx.toBitVec.toNat < n ∧
  goModel x.st t = looseBVarInS x.st t.regs.rsi.toBitVec.toNat cur c

def gcuts (n : Nat) (x : RdArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab
    | .entry => "has_loose_bvar_in_go"
    | .loop _ _ => "has_loose_bvar_in_go__loop"
    | .walk _ _ => "has_loose_bvar_in_go__walk"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ (goBelow n).args x s ∧ (goBelow n).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
    | .loop cur c => fun s => GLoop n x t cur c s
    | .walk cur c => fun s => GLoop n x t cur c s ∧ lbrCut x.st cur c = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goBelow n).pre x t.noMem ∗ R))
    | .loop _ _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .walk _ _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop cur _ => fun _ => 2 * cur + 1
    | .walk cur _ => fun _ => 2 * cur

/-- **The memo walk's cut: one, its own entry.** Read in the memo text: of 14 conditional jumps **none goes
backwards**, and the eight `callq has_loose_bvar_in_go_m` are the only way the routine repeats. `gcuts`'s
`.loop` and `.walk` constructors exist because `has_loose_bvar_in_go` jumps back to
`has_loose_bvar_in_go__loop`; the memo routine replaced that loop with the memo and recursion, so `xrun` walks
it forward from one entry and the repetition is handled by the strong induction on the handle bound
(`goMBelow`) with `xcallH` at the eight sites, exactly as `meets_below` does for the plain walk. -/
inductive MCut | entry | miss

def lbvKeyOf (s : MachineData) : BitVec 64 :=
  s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)

/-- The address of the key word of the key's slot: the table's base plus `8 * (2 * slot)`, the form
`lbv_off_of_key` puts the machine's `(GOLDEN * key) >>> 38 &&& -16` into. -/
def lbvSlotAddr (x : LbvArgs) (s : MachineData) : BitVec 64 :=
  x.li.base + BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf s).toNat))

def MMiss (n : Nat) (x : LbvArgs) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  s.regs.rdx = t.regs.rdx ∧ (goMBelow n).args x s ∧ (goMBelow n).acc x s ∧
  StackAt 0 s.regs.rsp.toBitVec ∧ t.regs.rdi.toBitVec >>> 32 = 0#64 ∧
  s.regs.rcx.toBitVec = lbvKeyOf t ∧ s.regs.r9.toBitVec = lbvSlotAddr x t ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  ConLecheX86.Model.lbrCut x.st t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false ∧
  (Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 5 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 6 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 7 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 8 ∨
    Store.fld (hdrAt x.img.us t.regs.rdx.toBitVec.toNat) 0 8 = 11)

def mcuts (n : Nat) (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts MCut where
  lab
    | .entry => "has_loose_bvar_in_go_m"
    | .miss => "has_loose_bvar_in_go_m__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ (goMBelow n).args x s ∧ (goMBelow n).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
    | .miss => fun s => MMiss n x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goMBelow n).pre x t.noMem ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goMBelow n).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .miss => fun _ => 1

/-- `out_exh` for the memo walk. `goMBelow n` is `goMC` with a bound added to `args`, so it keeps `goMC.ends`,
which is `GiveUpAt`; the give-up arm is therefore the same four facts. -/
theorem m_out_exh {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (goMBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : RdArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (goBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

set_option maxHeartbeats 2000000 in
theorem g_entry {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : RdArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (gcuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx, ⟨⟨hok, hlim, hlive, hbd⟩, hn⟩, ⟨hrB, hrS, hsa⟩, hstk⟩ := hpre
  simp only [goBelow, goC, readC, RdCells, MachineData.noMem]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  xstep 2
  xstep 1
  · xend
    exact out_exh (n := n) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by omega)
    rw [← hsp, split24 (by omega)]
    obtain ⟨v, hv⟩ := view_of_decodeE hlive
    have h32 := (live_facts2 hok hv).2.2.2.2
    xrun hk
    xcut (.loop s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat)
    · obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
      refine ⟨?_, ?_, hsi, h13, h14, h15, hdf, hkept, hok, hlim, hsp ▸ hg, hrB, hrS, hsp ▸ hsa, ?_, ?_, ?_, rfl,
        hlive, by rw [hdi]; omega, by rw [hdi, hdx]; omega, by rw [← hdi, ← hdx]; exact hbd, by rw [← hdx]; exact hn, ?_⟩
      · rw [hsp]; bv_omega
      · bv_omega
      · show RdOK (s.regs.rsp.toBitVec - 24#64 - 8#64) 40
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hr32
      · show WrOK (s.regs.rsp.toBitVec - 24#64 - 8#64) 40
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hw32
      · simp only [BitVec.toNat_setWidth]; omega
      · simp only [goModel]; rw [hdx, hdi]
    · obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
      rw [← hbx, ← hbp, ← h12]
      xsep hm
    · omega

/-! ## The node's header and fields, as the stepper reads them -/

omit [XHost] in
/-- The range field of a live node's header is M1's `lbr`. -/
theorem lbr_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hH := (hok.arena.node h ent hent).1
  rw [hH.lbr]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

omit [XHost] in
theorem fld16_lt (W : BitVec 64) : Store.fld W 16 16 < 2 ^ 16 := by
  unfold Store.fld; exact Nat.mod_lt _ (by decide)

omit [XHost] in
theorem ne_65535 {X : BitVec 32} (h : (X == 65535#32) = false) : X.toNat ≠ 65535 := by
  intro he
  have : X = 65535#32 := BitVec.eq_of_toNat_eq (by rw [he]; rfl)
  rw [this] at h; exact absurd h (by decide)

/-- A return of the walk from the loop's frame at `r` (the entry's `rsp - 24`): the three saved words popped, the
System V return with the stack area whole again. -/
theorem go_ret {n : Nat} {x : RdArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (b : Bool) (hb : goModel x.st t = some b)
    (hres : st.regs.rax.toBitVec.toNat = b.toNat) (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (r ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, b, hb, hres⟩
  simp only [goBelow, goC, readC, RdCells, MachineData.noMem]
  rw [memRegion_zero, split24 (by omega), hr]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by bv_omega
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by bv_omega
  have e3 : r + 24#64 - 24#64 = r := by bv_omega
  rw [e1, e2, e3]
  xsep hm

set_option maxHeartbeats 2000000 in
theorem g_loop {k : Nat} (hk : XInfixAt codeG k) (n : Nat) (x : RdArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (cur c : Nat) :
    (gcuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) (.loop cur c) := by
  xenter hk
  obtain ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hbx, hbp, hlive,
    hdc, hcb, hb33, hn, hmod⟩ := hpre
  subst hbx hbp
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  have hj : s.regs.rbx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); omega
  have hl := lbr_fld hok hv
  have hl16 := fld16_lt (hdrAt x.img.us s.regs.rbx.toBitVec.toNat)
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  rw [hl] at hl16
  xrun hk
  ·
    have h := congrArg BitVec.toNat ‹BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)) = 65535#32›
    rw [rng32u, hl] at h
    have hcut : lbrCut x.st s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by
      unfold lbrCut satLbr; rw [h]; simp
    xcut (.walk s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat)
    · exact ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, rfl, rfl, hlive,
        hdc, hcb, hb33, hn, hmod⟩, hcut⟩
    · exact hm
    · omega
  ·
    have h := ne_65535 ‹(BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)) == 65535#32) = false›
    rw [rng32u, hl] at h
    have h' := ‹s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)))) = true›
    simp only [BitVec.ult, decide_eq_true_eq, rng64u] at h'
    rw [hl] at h'
    have hcut : lbrCut x.st s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by
      unfold lbrCut; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    xcut (.walk s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat)
    · exact ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, rfl, rfl, hlive,
        hdc, hcb, hb33, hn, hmod⟩, hcut⟩
    · exact hm
    · omega
  ·
    have h := ne_65535 ‹(BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)) == 65535#32) = false›
    rw [rng32u, hl] at h
    have h' := ‹s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)))) = false›
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, rng64u] at h'
    rw [hl] at h'
    have hcut : lbrCut x.st s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat = true := by
      unfold lbrCut satLbr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_cut hcut]) rfl (by omega) ?_
    rw [h14, h15] at hm
    exact hm

omit [XHost] in
/-- A tag that is not `d`. -/
theorem tagNe {X : BitVec 32} {c : Nat} (hX : X = BitVec.ofNat 32 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 32 ∧ d < 2 ^ 32 := by decide) : X ≠ BitVec.ofNat 32 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
/-- `xorl %eax, %eax; ...; setb %al`: the answer bit in `rax`. -/
theorem setb_val (b : Bool) : ((0#64).replaceLow (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  cases b <;> decide

omit [XHost] in
/-- `subq %rbp, %rcx` borrowed: the bvar index is below the depth. -/
theorem bvar_below {W r : BitVec 64} {j : Nat} (hW : W = BitVec.ofNat 64 j) (hj : j < 2 ^ 16)
    (h : W.ult r = true) : j < r.toNat := by
  subst hW
  have hjn : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  simp only [BitVec.ult, hjn, decide_eq_true_eq] at h
  exact h

omit [XHost] in
/-- `subq %rbp, %rcx` did not borrow: `setb` after `cmpq %r12, %rcx` is the model's window test. -/
theorem bvar_ans {W r q : BitVec 64} {j : Nat} (hW : W = BitVec.ofNat 64 j) (hj : j < 2 ^ 16)
    (hcj : W.ult r = false) :
    (decide (r.toNat ≤ j) && decide (j < r.toNat + q.toNat)) = (W - r).ult q := by
  subst hW
  have hjn : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  simp only [BitVec.ult, hjn, decide_eq_false_iff_not, Nat.not_lt] at hcj
  have hr := r.isLt
  have e : (BitVec.ofNat 64 j - r).toNat = j - r.toNat := by
    rw [BitVec.toNat_sub, hjn]; omega
  simp only [BitVec.ult, e]
  by_cases h : j < r.toNat + q.toNat
  · have h2 : j - r.toNat < q.toNat := by omega
    simp only [hcj, h, h2, decide_true, Bool.and_self]
  · have h2 : ¬ j - r.toNat < q.toNat := by omega
    simp only [hcj, h, h2, decide_true, decide_false, Bool.and_false]

/-- A live bvar's index fits the machine's field (below `2^16`). -/
theorem bvar_fits {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h j : Nat}
    (hv : st.viewE? h = some (.bvar j)) : j < 2 ^ 16 := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have := hok.wf.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

omit [XHost] in
theorem b_of_z {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : BitVec.setWidth 32 r = 0#32) : b = false := by
  cases b
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, h, Bool.toNat_true, BitVec.toNat_ofNat] at this
    omega

omit [XHost] in
theorem b_of_nz {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : (BitVec.setWidth 32 r == 0#32) = false) :
    b = true := by
  cases b
  · exfalso
    have : BitVec.setWidth 32 r = 0#32 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_setWidth, h, Bool.toNat_false, BitVec.toNat_ofNat])
    rw [this] at hz; exact absurd hz (by decide)
  · rfl

omit [XHost] in
/-- A live expression handle is below `2^32`. -/
theorem lt32 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) :
    h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := view_of_decodeE hd
  exact (live_facts2 hok hv).2.2.2.2

set_option maxHeartbeats 4000000 in
theorem g_walk {k : Nat} (hk : XInfixAt codeG k) (n : Nat)
    (hrec : (goBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")) (x : RdArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (cur c : Nat) :
    (gcuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) (.walk cur c) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hbx, hbp, hlive,
    hdc, hcb, hb33, hn, hmod⟩, hcut⟩ := hpre
  subst hbx hbp
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  have hkid := kids_of_decodeE hlive hv
  have htag' : Store.fld (hdrAt x.img.us s.regs.rbx.toBitVec.toNat) 0 8 = tagOf (.e v) := htag
  have hj : s.regs.rbx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); omega
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  cases v with
  | app f a =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        5#32 := tagXu htag'
    obtain ⟨hf, ha, hdf', hda⟩ := hkid
    have hf : @LT.lt Nat instLTNat f s.regs.rbx.toBitVec.toNat := hf
    have ha : @LT.lt Nat instLTNat a s.regs.rbx.toBitVec.toNat := ha
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := hfl
    have hf32 := lt32 hok hdf'
    have ha32 := lt32 hok hda
    have han := unit_val hw2 ha32
    rw [split8 (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [han]; exact hda
      · rw [han]; omega
      · rw [han]; omega
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by omega)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨ba, hba, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [han, h12] at hba
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcut (.loop f s.regs.rbp.toBitVec.toNat)
        · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, ?_, rfl, hdf',
            hdc, by omega, hb33, hn, ?_⟩
          · exact unit_val hw1 hf32
          · rw [hmod, lbi_app hcut hv hf ha, hba, hbf, orB_false]
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
          xsep hm
        · omega
      ·
        have hbt := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        obtain ⟨bf, hbf⟩ := Option.isSome_iff_exists.mp
          (lbi_some (st := x.st) (w := t.regs.rsi.toBitVec.toNat) f s.regs.rbp.toBitVec.toNat hdf')
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by omega) ?_
        · rw [hmod, lbi_app_or hcut hv hf ha hbf hba, hbt]; rfl
        · rw [hrax, hbt]
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega), ← h14, ← h15]
          xsep hm
  | lam ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        6#32 := tagXu htag'
    have n5 := tagNe hX 5; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨h1, h2, hd1, hd2⟩ := hkid
    have h1 : @LT.lt Nat instLTNat ty s.regs.rbx.toBitVec.toNat := h1
    have h2 : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := h2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo := unit_val hw1 ht32
    have hhi := unit_val hw2 hb32
    rw [split8 (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; omega
      · rw [hlo]; omega
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by omega)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨bt, hbt, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [hlo, h12] at hbt
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcut (.loop b (s.regs.rbp.toBitVec.toNat + 1))
        · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hhi, ?_, hd2,
            by omega, by omega, hb33, hn, ?_⟩
          · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          · rw [hmod, lbi_lam hcut hv h1 h2, hbt, hbf]; rfl
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
          xsep hm
        · omega
      ·
        have hbt' := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by omega) ?_
        · rw [hmod, lbi_lam hcut hv h1 h2, hbt, hbt']; rfl
        · rw [hrax, hbt']
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega), ← h14, ← h15]
          xsep hm
  | forallE ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        7#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨h1, h2, hd1, hd2⟩ := hkid
    have h1 : @LT.lt Nat instLTNat ty s.regs.rbx.toBitVec.toNat := h1
    have h2 : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := h2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo := unit_val hw1 ht32
    have hhi := unit_val hw2 hb32
    rw [split8 (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; omega
      · rw [hlo]; omega
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by omega)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨bt, hbt, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [hlo, h12] at hbt
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcut (.loop b (s.regs.rbp.toBitVec.toNat + 1))
        · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hhi, ?_, hd2,
            by omega, by omega, hb33, hn, ?_⟩
          · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          · rw [hmod, lbi_forallE hcut hv h1 h2, hbt, hbf]; rfl
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
          xsep hm
        · omega
      ·
        have hbt' := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by omega) ?_
        · rw [hmod, lbi_forallE hcut hv h1 h2, hbt, hbt']; rfl
        · rw [hrax, hbt']
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega), ← h14, ← h15]
          xsep hm
  | letE ty vv b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        8#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n11 := tagNe hX 11
    obtain ⟨h1, h2, h3, hd1, hd2, hd3⟩ := hkid
    have h1 : @LT.lt Nat instLTNat ty s.regs.rbx.toBitVec.toNat := h1
    have h2 : @LT.lt Nat instLTNat vv s.regs.rbx.toBitVec.toNat := h2
    have h3 : @LT.lt Nat instLTNat b s.regs.rbx.toBitVec.toNat := h3
    obtain ⟨hw1, hw3⟩ : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2) = pack ty vv ∧
        u64At x.img.us (s.regs.rbx.toBitVec.toNat + 6) = pack b 0 := hfl
    have ht32 := lt32 hok hd1
    have hv32 := lt32 hok hd2
    have hb32 := lt32 hok hd3
    obtain ⟨hu2, hu3⟩ := u64At_pack hw1 ht32 hv32
    obtain ⟨hu6, -⟩ := u64At_pack hw3 hb32 (by omega)
    have hlo := unit_val hu2 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = vv :=
      unit_val hu3 hv32
    have hlo3 := unit_val hu6 hb32
    rw [split8 (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; omega
      · rw [hlo]; omega
    case hacc =>
      simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_⟩
      have h32' := StackArea.below (n := 32) hsa (by omega)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
        at h32'
      exact h32'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨bt, hbt, hrax⟩ := hres
      simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
      rw [hlo, h12] at hbt
      xrun hk
      ·
        have hbf := b_of_z hrax ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with x (frame := F')
        case hd => decide
        case hmem =>
          simp only [goBelow, goC, readC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero]
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          simp only [goBelow, goC, readC, goNeed, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨⟨hok, hlim, ?_, ?_⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi]; omega
          · rw [hhi]; omega
        case hacc =>
          simp only [goBelow, goC, readC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_⟩
          have h32' := StackArea.below (n := 32) hsa (by omega)
          rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
            at h32'
          exact h32'
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
            hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
        case hend =>
          intro ra' a' s'' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goBelow, goC, readC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨bv, hbv, hrax'⟩ := hres
          simp only [goBelow, goC, readC, RdCells, sepConj_assoc]
          rw [hhi, h12] at hbv
          xrun hk
          ·
            have hbvf := b_of_z hrax' ‹BitVec.setWidth 32 s''.regs.rax.toBitVec = 0#32›
            xcut (.loop b (s.regs.rbp.toBitVec.toNat + 1))
            · refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hlo3, ?_, hd3,
                by omega, by omega, hb33, hn, ?_⟩
              · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              · rw [hmod, lbi_letE hcut hv h1 h2 h3, hbt, hbf, hbv, hbvf]; rfl
            · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
              xsep hm
            · omega
          ·
            have hbvt := b_of_nz hrax' ‹(BitVec.setWidth 32 s''.regs.rax.toBitVec == 0#32) = false›
            xend
            refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by omega) ?_
            · rw [hmod, lbi_letE hcut hv h1 h2 h3, hbt, hbf, hbv, hbvt]; rfl
            · rw [hrax', hbvt]
            · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega), ← h14, ← h15]
              xsep hm
      ·
        have hbt' := b_of_nz hrax ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        xend
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept true ?_ ?_ (by omega) ?_
        · rw [hmod, lbi_letE hcut hv h1 h2 h3, hbt, hbt']; rfl
        · rw [hrax, hbt']
        · rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega), ← h14, ← h15]
          xsep hm
  | proj sn i e =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        11#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8
    obtain ⟨hs, he, hde⟩ := hkid
    have hs : @LT.lt Nat instLTNat sn s.regs.rbx.toBitVec.toNat := hs
    have he : @LT.lt Nat instLTNat e s.regs.rbx.toBitVec.toNat := he
    obtain ⟨hw1, -⟩ : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2) = pack sn e ∧ _ := hfl
    have he32 := lt32 hok hde
    have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = e :=
      unit_val (u64At_pack hw1 (by omega) he32).2 he32
    xrun hk
    xcut (.loop e s.regs.rbp.toBitVec.toNat)
    · refine ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hok, hlim, hg, hrB, hrS, hsa, hr40, hw40, hhi, rfl, hde,
        hdc, by omega, hb33, hn, ?_⟩
      rw [hmod, lbi_proj hcut hv he]
    · xsep hm
    · omega
  | bvar j =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        1#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    have hw1' : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2) = BitVec.ofNat 64 j := hfl
    have hj16 := bvar_fits hok hv
    xrun hk
    ·
      have hlt := bvar_below hw1' hj16
        ‹(u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2)).ult s.regs.rbp.toBitVec = true›
      xend
      refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false ?_ rfl (by omega) ?_
      · have e : decide (s.regs.rbp.toBitVec.toNat ≤ j) = false := by simp only [decide_eq_false_iff_not]; omega
        rw [hmod, lbi_bvar hcut hv, e, Bool.false_and]
      · rw [h14, h15] at hm; exact hm
    ·
      have hge := ‹(u64At x.img.us (s.regs.rbx.toBitVec.toNat + 2)).ult s.regs.rbp.toBitVec = false›
      xend
      refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept _ ?_ (setb_val _) (by omega) ?_
      · rw [hmod, lbi_bvar hcut hv, ← h12, bvar_ans hw1' hj16 hge]
      · rw [h14, h15] at hm; exact hm
  | fvar _ _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        2#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by omega) ?_
    rw [h14, h15] at hm; exact hm
  | sort _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        3#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by omega) ?_
    rw [h14, h15] at hm; exact hm
  | const _ _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        4#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by omega) ?_
    rw [h14, h15] at hm; exact hm
  | natLit _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        9#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by omega) ?_
    rw [h14, h15] at hm; exact hm
  | strLit _ =>
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        10#32 := tagXu htag'
    have n5 := tagNe hX 5; have n6 := tagNe hX 6; have n7 := tagNe hX 7; have n1 := tagNe hX 1; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept false
      (by rw [hmod, lbi_leaf hcut hv trivial]) rfl (by omega) ?_
    rw [h14, h15] at hm; exact hm

theorem meets_below {k : Nat} (hk : XInfixAt codeG k) :
    ∀ n, (goBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (gcuts (n + 1) x R ra t).runs_label
      (fun | .entry => g_entry hk (n + 1) x R ra t | .loop cur c => g_loop hk (n + 1) x R ra t cur c
           | .walk cur c => g_walk hk n hrec x R ra t cur c) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩ hmem

theorem goC_meets_code {k : Nat} (hk : XInfixAt codeG k) :
    goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk (t.regs.rdx.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

/-- **A tail jump as an exit of a region**: the exit at a contract's entry, with the state in the contract's call
form (return cell on top, `d` bytes reserved), runs to every outcome the caller's continuation accepts. -/
theorem exitS_tail {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α} {R : SepProp}
    {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Contract.Meets.use hc hcall hargs hacc hstk fun st hst => Eventually.done _ (hout m st hm hst)

omit [XHost] in
/-- Clearing the low four bits after a shift by 38 is a shift by 42 scaled back by 16. -/
theorem mask16_shr (x : BitVec 64) :
    x >>> 38 &&& 18446744073709551600#64 = (x >>> 42) <<< 4 := by
  have hm : ∀ j : Fin 64, (18446744073709551600#64).getLsbD j.val = decide (4 ≤ j.val) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hm ⟨i, hi⟩]
  by_cases h4 : 4 ≤ i
  · have e : 42 + (i - 4) = 38 + i := by omega
    simp [h4, hi, e]
  · simp [h4, hi]

omit [XHost] in
/-- **The probe's offset is the model's slot times the slot's size.** No wrap: the model's slot is below
`2 ^ 22`, so `16 *` it is below `2 ^ 26`. Written as `8 * (2 * slot)` rather than `16 * slot` because that is
the shape a word-list read wants: the word index of a slot's first word is `2 * slot`. -/
theorem lbv_off_of_key (K : BitVec 64) :
    (11400714819323198485#64 * K) >>> 38 &&& 18446744073709551600#64
      = BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 K.toNat)) := by
  rw [mask16_shr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [ConLecheX86.Model.hcTop, ConLecheX86.Model.hcBin, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hmod : (11400714819323198485 : Nat) % 2 ^ 64 = 11400714819323198485 :=
    Nat.mod_eq_of_lt (by decide)
  rw [hmod, Nat.mul_comm K.toNat 11400714819323198485]
  omega

theorem lbvOK_setSlot {li : LbvImg} {st : Store} (hok : li.OK st) {j : Nat} {kw vw : BitVec 64}
    (hnew : ∀ e c w a, (⟨li.base, (li.ws.set (2 * j) kw).set (2 * j + 1) vw⟩ : LbvImg).claim j
        = some (e, c, w, a) → w ≠ 0 → lbvSlot e c = j →
      (st.nodes[e]?).isSome ∧ a ≤ 1 ∧ looseBVarInS st w e c = some (decide (a ≠ 0))) :
    (⟨li.base, (li.ws.set (2 * j) kw).set (2 * j + 1) vw⟩ : LbvImg).OK st := by
  intro i hi e c w a hcl hw hsl
  by_cases hij : i = j
  · subst hij; exact hnew e c w a hcl hw hsl
  · refine hok i hi e c w a ?_ hw hsl
    simp only [LbvImg.claim] at hcl ⊢
    rwa [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hcl

/-- The length companion of `lbvOK_setSlot`: `lbvReadC.post` asks for `lbvWords` words beside `OK`, and two
`List.set`s change no length. -/
theorem lbv_length_setSlot {li : LbvImg} {kw vw : BitVec 64} {j : Nat} (hlen : li.ws.length = lbvWords) :
    ((li.ws.set (2 * j) kw).set (2 * j + 1) vw).length = lbvWords := by
  rw [List.length_set, List.length_set]; exact hlen

theorem lbv_post_intro {need : Store → MachineData → Prop} {model : Store → MachineData → Option Bool}
    {x : LbvArgs} {t s : MachineData} (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st) :
    RdCells x.toRdArgs t ∗ x.li.cells t.regs.r14.toBitVec ⊢ (lbvReadC need model).post x t s := by
  simp only [lbvReadC]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro x.li.ws)
  exact SepProp.pure_intro ⟨hlen, hliok⟩

theorem lbv_out_of_rd {need need' : Store → MachineData → Prop} {model model' : Store → MachineData → Option Bool}
    {x : LbvArgs} {R : SepProp} {ra : Int64} {t s' : MachineData} {st : MachineState}
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hsp : s'.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s') (hk : Kept t s')
    (hans : ∀ b, model x.st s'.noMem = some b → model' x.st t.noMem = some b)
    (h : (readC need model).Outcome 0 x.toRdArgs (x.li.cells t.regs.r14.toBitVec ∗ R) ra s' st) :
    (lbvReadC need' model').Outcome 0 x R ra t st := by
  obtain ⟨hb, hp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hb', hp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13, h14'.trans h14,
      h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', ?_⟩
    · rw [hrsp, hsp]
    ·
      rw [hsp] at hm
      refine Std.ExtHashMap.sep_mono (fun _ hh => hh) (fun _ hh =>
        Std.ExtHashMap.sep_mono (fun _ hh' => hh') (fun m' hh' => ?_) hh) hm
      simp only [readC, RdCells, MachineData.noMem] at hh'
      rw [hsp, h14, h15, ← SepProp.sepConj_assoc] at hh'
      exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (lbv_post_intro hlen hliok)) hh'
    · obtain ⟨b, hb, hr⟩ := hres
      exact ⟨b, hans b hb, hr⟩
  · refine Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, ?_⟩
    rw [← SepProp.sepConj_assoc] at hm
    exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem lbv_out {need need' : Store → MachineData → Prop} {model model' : Store → MachineData → Option Bool}
    {x : LbvArgs} {R : SepProp} {ra : Int64} {t s' : MachineData} {st : MachineState}
    (hsp : s'.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s') (hk : Kept t s')
    (hans : ∀ b, model x.st s'.noMem = some b → model' x.st t.noMem = some b)
    (h : (lbvReadC need model).Outcome 0 x R ra s' st) : (lbvReadC need' model').Outcome 0 x R ra t st := by
  obtain ⟨hb, hp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hb', hp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13, h14'.trans h14,
      h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', ?_⟩
    · rw [hrsp, hsp]
    · simp only [lbvReadC, RdCells, MachineData.noMem] at hm ⊢
      rw [hsp, h14, h15] at hm
      exact hm
    · obtain ⟨b, hb, hr⟩ := hres
      exact ⟨b, hans b hb, hr⟩
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩

theorem lbv_exh {need : Store → MachineData → Prop} {model : Store → MachineData → Option Bool} {x : LbvArgs}
    {R : SepProp} {ra : Int64} {t s : MachineData}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : s.dmem ⊨ anyHeap ∗ R) :
    (lbvReadC need model).Outcome 0 x R ra t ⟨s, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

theorem m_ret {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hb : goModel x.st t = some b) (hres : st.regs.rax.toBitVec.toNat = b.toNat)
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          x.li.cells t.regs.r14.toBitVec) ∗ R)) :
    (goMBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; bv_omega, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, b, hb, hres⟩
  show st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
      ((goMBelow n).post x t.noMem st.noMem ∗ R)
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_left ?_)) hm
  show RdCells x.toRdArgs t ∗ x.li.cells t.regs.r14.toBitVec
      ⊢ (lbvReadC goMNeed goModel).post x t.noMem st.noMem
  exact lbv_post_intro (need := goMNeed) (model := goModel) (t := t) (s := st.noMem) hlen hliok

omit [XHost] in
theorem mmiss_lbrCut {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (c : Nat)
    (hsat : BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) = 65535#32) :
    ConLecheX86.Model.lbrCut st h c = false := by
  have hl := lbr_fld hok hv
  have h' := congrArg BitVec.toNat hsat
  rw [rng32u, hl] at h'
  unfold ConLecheX86.Model.lbrCut ConLecheX86.Model.satLbr
  rw [h']; simp

omit [XHost] in
theorem mmiss_lbrCut' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : BitVec 64}
    (hne : (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) == 65535#32) = false)
    (hbelow : c.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (img.us.getD h 0#32 >>> 16)))) = true) :
    ConLecheX86.Model.lbrCut st h c.toNat = false := by
  have hl := lbr_fld hok hv
  have hn := ne_65535 hne
  rw [rng32u, hl] at hn
  have hc := hbelow
  simp only [BitVec.ult, decide_eq_true_eq, rng64u] at hc
  rw [hl] at hc
  unfold ConLecheX86.Model.lbrCut
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; omega

omit [XHost] in
/-- The tag field from the byte the dispatch compared. `tag32u` is the same read as a field; the comparison the
stepper leaves is on the 32-bit widening of the byte, so this is that equation with the widening removed. The
walk uses the same step at its four tag arms. -/
theorem mmiss_tag {us : List (BitVec 32)} {j : Nat} {k : Nat} (hlt : k < 2 ^ 8)
    (htag : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 k) :
    Store.fld (hdrAt us j) 0 8 = k := by
  have h := congrArg BitVec.toNat htag
  rw [tag32u, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
/-- `mmiss_tag` against the node the view gives: the spine fact `Store.fld W 0 8 = tagOf (.e v)` turns the
dispatch's byte comparison into a statement about the node itself. -/
theorem tagE_of_eq {us : List (BitVec 32)} {j : Nat} {v : NodeE} {k : Nat}
    (hfld : Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (htag : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 k)
    (hlt : k < 2 ^ 8 := by decide) :
    tagOf (.e v) = k := by
  rw [← hfld]; exact mmiss_tag hlt htag

omit [XHost] in
/-- The same for a comparison the dispatch did NOT take. -/
theorem tagE_ne_of_ne {us : List (BitVec 32)} {j : Nat} {v : NodeE} {k : Nat}
    (hfld : Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (htag : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) == BitVec.ofNat 32 k) = false)
    (hlt : k < 2 ^ 32 := by decide) :
    tagOf (.e v) ≠ k := by
  rw [← hfld]
  intro he
  have hx : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [tag32u, he, BitVec.toNat_ofNat]
    omega
  rw [hx] at htag
  exact absurd htag (by simp)

omit [XHost] in
theorem tagE_bvar {v : NodeE} (h : tagOf (.e v) = 1) : ∃ j, v = .bvar j := by
  cases v with
  | bvar j => exact ⟨j, rfl⟩
  | _ => simp [tagOf] at h

omit [XHost] in
theorem tagE_nowalk {v : NodeE} (h1 : tagOf (.e v) ≠ 1) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6)
    (h7 : tagOf (.e v) ≠ 7) (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) : NoWalk v := by
  cases v <;> first
    | trivial
    | exact absurd rfl h1
    | exact absurd rfl h5
    | exact absurd rfl h6
    | exact absurd rfl h7
    | exact absurd rfl h8
    | exact absurd rfl h11

omit [XHost] in
theorem lbv_key_toNat {di dx : BitVec 64} (hdi : di >>> 32 = 0#64) (hdx : dx.toNat < 2 ^ 32) :
    (di <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 dx)).toNat = dx.toNat + 2 ^ 32 * di.toNat := by
  have hd : di.toNat < 2 ^ 32 := by
    have h := congrArg BitVec.toNat hdi
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h
    omega
  have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 dx)).toNat = dx.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : di.toNat * 2 ^ 32 < 2 ^ 64), Nat.mul_comm di.toNat (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt hdx]
  omega

omit [XHost] in
/-- A word list split after its first `xs`. -/
theorem words64_append (a : BitVec 64) (xs ys : List (BitVec 64)) :
    (a ↦₆₄* (xs ++ ys)) = (a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys) := by
  induction xs generalizing a with
  | nil =>
    rw [List.nil_append, pointsToWords64_nil, SepProp.emp_sepConj, List.length_nil, Nat.mul_zero,
      show a + BitVec.ofNat 64 0 = a by simp]
  | cons x xs ih =>
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, ih, sepConj_assoc]
    have e : a + 8#64 + BitVec.ofNat 64 (8 * xs.length) = a + BitVec.ofNat 64 (8 * (x :: xs).length) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat,
        List.length_cons, show 8 + 8 * xs.length = 8 * (xs.length + 1) by omega]
    rw [e]

omit [XHost] in
theorem words_slot (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) (h : J + 1 < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take J) ∗ ((a + BitVec.ofNat 64 (8 * J)) ↦₆₄ ws[J]) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 8#64) ↦₃₂ (ws[J + 1]).extractLsb' 0 32) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 12#64) ↦₃₂ (ws[J + 1]).extractLsb' 32 32) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 16#64) ↦₆₄* ws.drop (J + 1 + 1)) := by
  have hs : ws = ws.take J ++ (ws[J] :: ws[J + 1] :: ws.drop (J + 1 + 1)) := by
    rw [← List.drop_eq_getElem_cons (by omega), ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  conv => lhs; rw [hs]
  rw [words64_append, pointsToWords64_cons, pointsToWords64_cons, List.length_take,
    Nat.min_eq_left (by omega), pointsTo64_halves (a + BitVec.ofNat 64 (8 * J) + 8#64) ws[J + 1], sepConj_assoc]
  have e1 : a + BitVec.ofNat 64 (8 * J) + 8#64 + 4#64 = a + BitVec.ofNat 64 (8 * J) + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have e2 : a + BitVec.ofNat 64 (8 * J) + 8#64 + 8#64 = a + BitVec.ofNat 64 (8 * J) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e1, e2]

/-- **A memo hit returns the slot's answer.** The probe found the key word at `[0]` of slot `J` equal to the key
and the width at `[8]` equal to `esi`, and returns the word at `[12]`. `claim J` decodes exactly those words, so
`LbvImg.OK` in its reading direction gives the answer word `a ≤ 1` with
`looseBVarInS st w e c = some (a ≠ 0)` -- the model's value on the argument registers, since the key splits back
into `edx` and `rdi` (`lbv_key_toNat`) and the width is `esi` below `2 ^ 32`. The table is not written, so `m_ret`
hands it back as lent.

The three reads are stated as the stepper leaves them (`BitVec.ofNat 64 (8 * (2 * J))` the slot's byte offset,
`lbv_off_of_key`), so the call site passes its own hypotheses unchanged. -/
theorem m_hit {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {J : Nat}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi) (hdx : s.regs.rdx = t.regs.rdx)
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hdi32 : s.regs.rdi.toBitVec >>> 32 = 0#64) (hdx32 : s.regs.rdx.toBitVec.toNat < 2 ^ 32)
    (hsipos : 0 < s.regs.rsi.toBitVec.toNat) (hsi32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32)
    (hJ : J = ConLecheX86.Model.hcTop 22
      (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat)
    (hj1 : 2 * J + 1 < x.li.ws.length)
    (hkey : x.li.ws.getD ((BitVec.ofNat 64 (8 * (2 * J))).toNat / 8) 0#64
      = s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
    (hwid : BitVec.setWidth 32 (x.li.ws.getD ((BitVec.ofNat 64 (8 * (2 * J)) + 8#64).toNat / 8) 0#64)
      = BitVec.setWidth 32 s.regs.rsi.toBitVec)
    (hrax : st.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32
      (x.li.ws.getD (((BitVec.ofNat 64 (8 * (2 * J))).toNat + 12) / 8) 0#64 >>>
        (8 * (((BitVec.ofNat 64 (8 * (2 * J))).toNat + 12) % 8)))))
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          x.li.cells s.regs.r14.toBitVec) ∗ R)) :
    (goMBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hJ22 : J < 2 ^ 22 := by
    have h := hj1
    rw [hlen] at h; simp only [lbvWords, lbvSlots] at h; omega
  have e0 : (BitVec.ofNat 64 (8 * (2 * J))).toNat / 8 = 2 * J := by
    rw [BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 (8 * (2 * J)) + 8#64).toNat / 8 = 2 * J + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e2 : ((BitVec.ofNat 64 (8 * (2 * J))).toNat + 12) / 8 = 2 * J + 1 := by
    rw [BitVec.toNat_ofNat]; omega
  have e3 : 8 * (((BitVec.ofNat 64 (8 * (2 * J))).toNat + 12) % 8) = 32 := by
    rw [BitVec.toNat_ofNat]; omega
  rw [e0] at hkey
  rw [e1] at hwid
  rw [e2, e3] at hrax
  have hk0 : 2 * J < x.li.ws.length := by omega
  have g0 : x.li.ws.getD (2 * J) 0#64 = x.li.ws[2 * J] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0, Option.getD_some]
  have g1 : x.li.ws.getD (2 * J + 1) 0#64 = x.li.ws[2 * J + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
  rw [g0] at hkey
  rw [g1] at hwid hrax
  have hcl : x.li.claim J = some ((x.li.ws[2 * J]).toNat % 2 ^ 32, (x.li.ws[2 * J]).toNat / 2 ^ 32,
      (x.li.ws[2 * J + 1]).toNat % 2 ^ 32, (x.li.ws[2 * J + 1]).toNat / 2 ^ 32) := by
    simp only [LbvImg.claim, List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hj1]
  have hK := lbv_key_toNat hdi32 hdx32
  rw [← hkey] at hK
  have hwn : (x.li.ws[2 * J + 1]).toNat % 2 ^ 32 = s.regs.rsi.toBitVec.toNat := by
    have h := congrArg BitVec.toNat hwid
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h
    omega
  have hsl : lbvSlot ((x.li.ws[2 * J]).toNat % 2 ^ 32) ((x.li.ws[2 * J]).toNat / 2 ^ 32) = J := by
    unfold lbvSlot
    rw [Nat.mod_add_div, hkey]
    exact hJ.symm
  obtain ⟨_, ha1, hans⟩ := hliok J (by simp only [lbvSlots]; omega) _ _ _ _ hcl (by omega) hsl
  have he : (x.li.ws[2 * J]).toNat % 2 ^ 32 = s.regs.rdx.toBitVec.toNat := by omega
  have hc : (x.li.ws[2 * J]).toNat / 2 ^ 32 = s.regs.rdi.toBitVec.toNat := by omega
  rw [he, hc, hwn] at hans
  have hraxn : st.regs.rax.toBitVec.toNat = (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 := by
    rw [hrax, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have := (x.li.ws[2 * J + 1]).isLt
    omega
  have hrsp' : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp, hsp]
  refine m_ret (decide ((x.li.ws[2 * J + 1]).toNat / 2 ^ 32 ≠ 0)) hrsp' hdf hsaved hkept ?_ ?_ hlen hliok ?_
  · unfold goModel
    rw [← hsi, ← hdi, ← hdx]
    exact hans
  · rw [hraxn]
    rcases Nat.lt_or_ge ((x.li.ws[2 * J + 1]).toNat / 2 ^ 32) 1 with h | h
    · rw [show (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 = 0 by omega]; rfl
    · rw [show (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 = 1 by omega]; rfl
  · rw [hsp, h14, h15] at hm
    exact hm

theorem m_esc {N : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t s1 : MachineData}
    {T : MachineState → Prop}
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go"))
    (hT : ∀ st, (goMBelow N).Outcome 0 x R ra t st → T st)
    (hsp : s1.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s1) (hkept : Kept t s1)
    (hal : s1.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s1.df = false)
    (hdi : s1.regs.rdi = t.regs.rdi) (hsi : s1.regs.rsi = t.regs.rsi) (hdx : s1.regs.rdx = t.regs.rdx)
    (hok : StoreImgOK2 x.st x.img) (hlim : x.lo.toNat + 64 ≤ x.lim.toNat)
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hlive : (x.st.decodeE s1.regs.rdx.toBitVec.toNat).isSome = true)
    (hbd : s1.regs.rdi.toBitVec.toNat + s1.regs.rdx.toBitVec.toNat < 2 ^ 33)
    (hrB : RdOK s1.regs.r15.toBitVec (4 * x.img.us.length)) (hrS : RdOK (s1.regs.r14.toBitVec + 56#64) 8)
    (hsa : StackArea x.lo s1.regs.rsp.toBitVec) (hstk : StackAt 0 s1.regs.rsp.toBitVec) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "has_loose_bvar_in_go") s1
      ((s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 s1.regs.r15.toBitVec x.img.us) ∗ ((s1.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          x.li.cells s1.regs.r14.toBitVec) ∗ R)).Satisfies := by
  refine exitS_tail hgo (x := x.toRdArgs) (R := x.li.cells t.regs.r14.toBitVec ∗ R) (ra := ra)
    (by decide) ?_ hal hdf ⟨hok, hlim, hlive, hbd⟩ ⟨hrB, hrS, hsa⟩ hstk ?_
  · simp only [goC, readC, RdCells, MachineData.noMem]
    rw [memRegion_zero, SepProp.emp_sepConj, hsaved.2.2.2.2.1, hsp, SepProp.sepConj_assoc]
    exact SepProp.entails_refl _
  · intro m st _ ho
    refine hT st (lbv_out_of_rd (need' := goMNeed) (model' := goModel) hlen hliok hsp hsaved hkept ?_ ho)
    intro b hb
    simp only [goModel] at hb ⊢
    rw [← hsi, ← hdi, ← hdx]
    exact hb

/-- **A memo hit, in the cell form** of the probe-load reshape: the three reads come from the
slot's own cells (`words_slot`), so the key is `ws[2 * J]` itself, the width the low half of `ws[2 * J + 1]` and
the answer its high half. Same argument as `m_hit` from the slot's `claim` on. -/
theorem m_hit2 {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {J : Nat}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi) (hdx : s.regs.rdx = t.regs.rdx)
    (hlen : x.li.ws.length = lbvWords) (hliok : x.li.OK x.st)
    (hdi32 : s.regs.rdi.toBitVec >>> 32 = 0#64) (hdx32 : s.regs.rdx.toBitVec.toNat < 2 ^ 32)
    (hsipos : 0 < s.regs.rsi.toBitVec.toNat) (hsi32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32)
    (hJ : J = ConLecheX86.Model.hcTop 22
      (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat)
    (hj1 : 2 * J + 1 < x.li.ws.length)
    (hkey : x.li.ws[2 * J]'(by omega)
      = s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
    (hwid : BitVec.extractLsb' 0 32 (x.li.ws[2 * J + 1]'hj1) = BitVec.setWidth 32 s.regs.rsi.toBitVec)
    (hrax : st.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (x.li.ws[2 * J + 1]'hj1)))
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          x.li.cells s.regs.r14.toBitVec) ∗ R)) :
    (goMBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hJ22 : J < 2 ^ 22 := by
    have h := hj1
    rw [hlen] at h; simp only [lbvWords, lbvSlots] at h; omega
  have hk0 : 2 * J < x.li.ws.length := by omega
  have hcl : x.li.claim J = some ((x.li.ws[2 * J]).toNat % 2 ^ 32, (x.li.ws[2 * J]).toNat / 2 ^ 32,
      (x.li.ws[2 * J + 1]).toNat % 2 ^ 32, (x.li.ws[2 * J + 1]).toNat / 2 ^ 32) := by
    simp only [LbvImg.claim, List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hj1]
  have hK := lbv_key_toNat hdi32 hdx32
  rw [← hkey] at hK
  have hwn : (x.li.ws[2 * J + 1]).toNat % 2 ^ 32 = s.regs.rsi.toBitVec.toNat := by
    have h := congrArg BitVec.toNat hwid
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth] at h
    omega
  have hsl : lbvSlot ((x.li.ws[2 * J]).toNat % 2 ^ 32) ((x.li.ws[2 * J]).toNat / 2 ^ 32) = J := by
    unfold lbvSlot
    rw [Nat.mod_add_div, hkey]
    exact hJ.symm
  obtain ⟨_, ha1, hans⟩ := hliok J (by simp only [lbvSlots]; omega) _ _ _ _ hcl (by omega) hsl
  have he : (x.li.ws[2 * J]).toNat % 2 ^ 32 = s.regs.rdx.toBitVec.toNat := by omega
  have hc : (x.li.ws[2 * J]).toNat / 2 ^ 32 = s.regs.rdi.toBitVec.toNat := by omega
  rw [he, hc, hwn] at hans
  have hraxn : st.regs.rax.toBitVec.toNat = (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 := by
    rw [hrax, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := (x.li.ws[2 * J + 1]).isLt
    omega
  have hrsp' : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp, hsp]
  refine m_ret (decide ((x.li.ws[2 * J + 1]).toNat / 2 ^ 32 ≠ 0)) hrsp' hdf hsaved hkept ?_ ?_ hlen hliok ?_
  · unfold goModel
    rw [← hsi, ← hdi, ← hdx]
    exact hans
  · rw [hraxn]
    rcases Nat.lt_or_ge ((x.li.ws[2 * J + 1]).toNat / 2 ^ 32) 1 with h | h
    · rw [show (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 = 0 by omega]; rfl
    · rw [show (x.li.ws[2 * J + 1]).toNat / 2 ^ 32 = 1 by omega]; rfl
  · rw [hsp, h14, h15] at hm
    exact hm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem m_entry {k : Nat} (hk : XInfixAt codeM k) (n : Nat)
    (hrec : (goMBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m"))
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (mcuts (n + 1) x R ra t).Region ((goMBelow (n + 1)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx,
    ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk⟩ := hpre
  simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, MachineData.noMem]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  have hfacts := live_facts2 hok hv
  have hj : s.regs.rdx.toBitVec.toNat < x.img.us.length := by
    have := hfacts.2.2.2.1
    have := Node.units_pos (Node.e v)
    omega
  have hret : RdOK s.regs.rsp.toBitVec 8 := by simpa using hstk.1
  have hlb : RdOK (s.regs.r14.toBitVec + 1488#64) 8 := hlacc.1
  have hlr : RdOK x.li.base (8 * lbvWords) := hlacc.2.1
  have hlw : WrOK x.li.base (8 * lbvWords) := hlacc.2.2
  have hslot : 2 * ConLecheX86.Model.hcTop 22
      (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat
      < x.li.ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt
      ((s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat
        * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    omega
  have hslot1 : 2 * ConLecheX86.Model.hcTop 22
      (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1
      < x.li.ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt
      ((s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat
        * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    omega
  have hsplit : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) = 1#32 ∧
      s.regs.rdx.toBitVec.toNat + 4 ≤ x.img.us.length) ∨ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) ≠ 1#32 := by
    have htl : tagOf (.e v) < 256 := by cases v <;> simp only [tagOf] <;> omega
    by_cases hb : ∃ j, v = .bvar j
    · obtain ⟨j, rfl⟩ := hb
      left
      refine ⟨tagXu hfacts.1, ?_⟩
      have := hfacts.2.2.2.1
      simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at this
      omega
    · right
      rw [tagXu hfacts.1 htl]
      intro he
      apply hb
      apply tagE_bvar
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
  rcases hsplit with ⟨hX, hU4⟩ | hX1 <;> (xstep 1; xrun hk)
  all_goals try exact hret
  all_goals try
    (xend
     exact m_out_exh (n := n + 1) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm))
  all_goals try
    (rw [lbv_off_of_key]
     generalize hJ : ConLecheX86.Model.hcTop 22
       (s.regs.rdi.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = J
       at hslot hslot1 ⊢)
  all_goals try
    (have _ := hJ
     have hJ22 : J < 2 ^ 22 := by
       rw [hlen] at hslot1; simp only [lbvWords, lbvSlots] at hslot1; omega
     have hrA : RdOK (x.li.base + BitVec.ofNat 64 (8 * (2 * J))) 16 := by
       apply hlr.within
       rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
       simp only [lbvWords, lbvSlots]
       omega)
  all_goals try (have _ := hrA; rw [words_slot x.li.base x.li.ws (2 * J) hslot1])
  all_goals try
    (have _ := hrA
     generalize hA : x.li.base + BitVec.ofNat 64 (8 * (2 * J)) = A at hrA ⊢
     clear hlr hlw)
  all_goals try (have _ := hrA; xrun hk)
  all_goals try (xrun hk)
  all_goals try exact hret
  all_goals try (have _ := hrA; subst hA)
  all_goals try (have _ := hrA; subst hJ)
  all_goals try (have _ := hrA; rw [← words_slot x.li.base x.li.ws _ hslot1])
  all_goals try (xcut .miss)
  all_goals try omega
  all_goals try exact hm
  all_goals try
    (simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, MachineData.noMem]
     rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
     exact hm)
  all_goals try
    (simp only [MMiss]
     refine ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx,
       ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩,
       ⟨hrB, hrS, hsa, hlacc⟩, hstk, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  all_goals try (simp only [lbvKeyOf, lbvSlotAddr]; rw [hdi, hdx])
  all_goals try (rw [lbv_off_of_key])
  all_goals try (rw [← hdi]; assumption)
  all_goals try
    (rw [← hsp]
     have hgl := ‹s.regs.rsp.toBitVec.ult x.lim = false›
     simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hgl
     exact hgl)
  all_goals try
    (rw [← hdx, ← hdi]
     exact mmiss_lbrCut hok hv _ ‹BitVec.setWidth 32 (BitVec.setWidth 16
       (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32 >>> 16)) = 65535#32›)
  all_goals try
    (rw [← hdx, ← hdi]
     exact mmiss_lbrCut' hok hv (c := s.regs.rdi.toBitVec) (by assumption) (by assumption))
  all_goals try
    (rw [← hdx]
     first
     | exact Or.inl (mmiss_tag (by decide) (by assumption))
     | exact Or.inr (Or.inl (mmiss_tag (by decide) (by assumption)))
     | exact Or.inr (Or.inr (Or.inl (mmiss_tag (by decide) (by assumption))))
     | exact Or.inr (Or.inr (Or.inr (Or.inl (mmiss_tag (by decide) (by assumption)))))
     | exact Or.inr (Or.inr (Or.inr (Or.inr (mmiss_tag (by decide) (by assumption))))))
  all_goals try (first | rfl | assumption | bv_omega)
  all_goals
    first
    | (fail_if_success (have : (s.regs.rdi.toBitVec >>> 32 == 0#64) = false := by assumption))
    | (exact m_esc (N := n + 1) hgo (fun _ h => Or.inl h) hsp hsaved hkept hal hdf hdi hsi hdx hok hlim hlen
        hliok hlive hbd hrB hrS hsa hstk)
  all_goals
    first
    | (fail_if_success (have : s.regs.rdi.toBitVec >>> 32 = 0#64 := by assumption))
    | (xend
       exact m_hit2 (s := s) hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hdf hsaved hkept hdi hsi hdx hlen hliok
         (by assumption) hfacts.2.2.2.2 hsipos hsi32 rfl hslot1 (by assumption) (by assumption) rfl hm)
  all_goals
    first
    | (fail_if_success (have : s.regs.rdi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 16 (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32 >>> 16)))) = false := by assumption))
    | (have hl := lbr_fld hok hv
       have h := ne_65535 ‹(BitVec.setWidth 32 (BitVec.setWidth 16
         (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32 >>> 16)) == 65535#32) = false›
       rw [rng32u, hl] at h
       have h' := ‹s.regs.rdi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
         (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32 >>> 16)))) = false›
       simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, rng64u] at h'
       rw [hl] at h'
       have hb : x.st.lbr s.regs.rdx.toBitVec.toNat < 2 ^ 16 := by
         rw [← hl]; unfold Store.fld; exact Nat.mod_lt _ (by decide)
       have hc : ConLecheX86.Model.lbrCut x.st s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat = true := by
         unfold ConLecheX86.Model.lbrCut ConLecheX86.Model.satLbr
         simp only [Bool.and_eq_true, decide_eq_true_eq]
         omega
       xend
       refine m_ret false (by rw [hsp]) hdf hsaved hkept ?_ rfl hlen hliok ?_
       · simp only [goModel]
         rw [← hsi, ← hdx, ← hdi]
         exact lbi_cut hc
       · rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
         simp only [LbvImg.cells, sLbvBase]
         first | exact hm | xsep hm)
  all_goals
    first
    | (fail_if_success (have : BitVec.setWidth 32 (BitVec.setWidth 8
        (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) = 1#32 := by assumption))
    | (have htag0 : Store.fld (hdrAt x.img.us s.regs.rdx.toBitVec.toNat) 0 8 = tagOf (.e v) := hfacts.1
       obtain ⟨j, rfl⟩ := tagE_bvar (tagE_of_eq htag0 (by assumption))
       have hcut : ConLecheX86.Model.lbrCut x.st s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat = false := by
         first
         | exact mmiss_lbrCut hok hv _ (by assumption)
         | exact mmiss_lbrCut' hok hv (c := s.regs.rdi.toBitVec) (by assumption) (by assumption)
       have hj16 := bvar_fits hok hv
       have hw1' : u64At x.img.us (s.regs.rdx.toBitVec.toNat + 2) = BitVec.ofNat 64 j := by
         first
         | exact hfacts.2.1
         | exact hfacts.2.1.1
         | assumption
       xend
       first
       | (refine m_ret false (by rw [hsp]) hdf hsaved hkept ?_ rfl hlen hliok ?_
          · have hlt := bvar_below hw1' hj16 (by assumption)
            have e : decide (s.regs.rdi.toBitVec.toNat ≤ j) = false := by
              simp only [decide_eq_false_iff_not]; omega
            simp only [goModel]
            rw [← hsi, ← hdx, ← hdi, lbi_bvar hcut hv, e, Bool.false_and]
          ·
            rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
            simp only [LbvImg.cells, sLbvBase]
            first | exact hm | xsep hm)
       | (refine m_ret _ (by rw [hsp]) hdf hsaved hkept ?_ (setb_val _) hlen hliok ?_
          · simp only [goModel]
            rw [← hsi, ← hdx, ← hdi, lbi_bvar hcut hv, bvar_ans hw1' hj16 (by assumption)]
          ·
            rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
            simp only [LbvImg.cells, sLbvBase]
            first | exact hm | xsep hm))
  all_goals
    first
    | (fail_if_success (first
        | (have : (BitVec.setWidth 32 (BitVec.setWidth 8
            (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) == 1#32) = false := by assumption)
        | (have : BitVec.setWidth 32 (BitVec.setWidth 8
            (x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32)) ≠ 1#32 := by assumption)))
    | (have htag0 : Store.fld (hdrAt x.img.us s.regs.rdx.toBitVec.toNat) 0 8 = tagOf (.e v) := hfacts.1
       have n1 : tagOf (.e v) ≠ 1 := by
         first
         | exact tagE_ne_of_ne (k := 1) htag0 (by assumption)
         | exact tagE_ne_of_ne' (k := 1) htag0 (by assumption)
       have n5 : tagOf (.e v) ≠ 5 := tagE_ne_of_ne (k := 5) htag0 (by assumption)
       have n6 : tagOf (.e v) ≠ 6 := tagE_ne_of_ne (k := 6) htag0 (by assumption)
       have n7 : tagOf (.e v) ≠ 7 := tagE_ne_of_ne (k := 7) htag0 (by assumption)
       have n8 : tagOf (.e v) ≠ 8 := tagE_ne_of_ne (k := 8) htag0 (by assumption)
       have n11 : tagOf (.e v) ≠ 11 := tagE_ne_of_ne (k := 11) htag0 (by assumption)
       have hc : ConLecheX86.Model.lbrCut x.st s.regs.rdx.toBitVec.toNat s.regs.rdi.toBitVec.toNat = false := by
         first
         | exact mmiss_lbrCut hok hv _ (by assumption)
         | exact mmiss_lbrCut' hok hv (c := s.regs.rdi.toBitVec) (by assumption) (by assumption)
       xend
       refine m_ret false (by rw [hsp]) hdf hsaved hkept ?_ rfl hlen hliok ?_
       · simp only [goModel]
         rw [← hsi, ← hdx, ← hdi]
         exact lbi_leaf hc hv (tagE_nowalk n1 n5 n6 n7 n8 n11)
       · rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
         simp only [LbvImg.cells, sLbvBase]
         first | exact hm | xsep hm)
  all_goals try (rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2] at hm ⊢; exact hm)
  all_goals try (xsep hm)

omit [XHost] in
theorem split40 {lo T : BitVec 64} (h : lo.toNat + 40 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
      memRegion lo ((T - 40#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e32 : (T - 32#64).toNat = T.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : T - 24#64 - 8#64 = T - 32#64 := by bv_omega
  have e2 : T - 32#64 - 8#64 = T - 40#64 := by bv_omega
  rw [split24 (by omega), split8 (r := T - 24#64) (by omega), e1, split8 (r := T - 32#64) (by omega), e2]

omit [XHost] in
/-- `words_slot` read backwards at the written slot: the second word is `lo + 2 ^ 32 * hi`. -/
theorem words_slot_set (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) (h : J + 1 < ws.length)
    (K : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₆₄* ws.take J) ∗ ((a + BitVec.ofNat 64 (8 * J)) ↦₆₄ K) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 8#64) ↦₃₂ lo) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 12#64) ↦₃₂ hi) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 16#64) ↦₆₄* ws.drop (J + 1 + 1))) =
      (a ↦₆₄* ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)))) := by
  have hl : J + 1 < ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat))).length := by
    simp only [List.length_set]; omega
  rw [words_slot a _ J hl]
  have hlo : (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)).extractLsb' 0 32 = lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    have := lo.isLt; have := hi.isLt
    omega
  have hhi : (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)).extractLsb' 32 32 = hi := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := lo.isLt; have := hi.isLt
    omega
  have ht : ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat))).take J = ws.take J := by
    have h1 : (ws.take J).length ≤ J := by simp only [List.length_take]; omega
    rw [List.take_set, List.take_set, List.set_eq_of_length_le h1,
      List.set_eq_of_length_le (show (ws.take J).length ≤ J + 1 by omega)]
  have hd : ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat))).drop (J + 1 + 1) =
      ws.drop (J + 1 + 1) := by
    rw [List.drop_set, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), List.drop_set, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  simp only [List.getElem_set_self, List.getElem_set_ne (show J + 1 ≠ J by omega), hlo, hhi, ht, hd]

omit [XHost] in
/-- The key word as a number: the handle in the low half, the window base in the high half. -/
theorem key_toNat (t : MachineData) (hdi32 : t.regs.rdi.toBitVec >>> 32 = 0#64)
    (hdx32 : t.regs.rdx.toBitVec.toNat < 2 ^ 32) :
    (lbvKeyOf t).toNat = t.regs.rdx.toBitVec.toNat + 2 ^ 32 * t.regs.rdi.toBitVec.toNat := by
  have hdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by
    have e := congrArg BitVec.toNat hdi32
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at e
    have := Nat.lt_of_div_eq_zero (by decide : 0 < 2 ^ 32) e
    omega
  simp only [lbvKeyOf, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have e1 : t.regs.rdi.toBitVec.toNat * 2 ^ 32 % 2 ^ 64 = t.regs.rdi.toBitVec.toNat * 2 ^ 32 := by
    apply Nat.mod_eq_of_lt; omega
  have e2 : t.regs.rdx.toBitVec.toNat % 2 ^ 32 % 2 ^ 64 = t.regs.rdx.toBitVec.toNat := by omega
  rw [e1, e2, X86WP.Heap.lor_eq_add' 32 (by rw [Nat.mul_mod_left]) hdx32]
  omega

/-- `m_ret` with the table handed back as `ws'`: the miss writes one slot, so the words it returns are the
written ones, and the witness of `post`'s existential is those. -/
theorem m_ret_new {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool)
    (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hb : goModel x.st t = some b) (hres : st.regs.rax.toBitVec.toNat = b.toNat)
    (hlen : ws'.length = lbvWords) (hliok : LbvImg.OK ⟨x.li.base, ws'⟩ x.st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          LbvImg.cells ⟨x.li.base, ws'⟩ t.regs.r14.toBitVec) ∗ R)) :
    (goMBelow n).Outcome 0 x R ra t ⟨st, ra⟩ :=
  m_ret (n := n) (x := { x with li := ⟨x.li.base, ws'⟩ }) b hrsp hdf hsaved hkept hb hres hlen hliok hm

inductive OCut | out (ws : List (BitVec 64)) (b : Bool)

def OPre (x : LbvArgs) (t : MachineData) (ws : List (BitVec 64)) (b : Bool) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.r12 = t.regs.rsi ∧ s.regs.r13 = t.regs.r13 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rax.toBitVec.toNat = b.toNat ∧ goModel x.st t = some b ∧
  ws.length = lbvWords ∧ LbvImg.OK ⟨x.li.base, ws⟩ x.st ∧ RdOK s.regs.rsp.toBitVec 48

def ocuts (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts OCut where
  lab
    | .out _ _ => "has_loose_bvar_in_go_m__out"
  pre
    | .out ws b => fun s => OPre x t ws b s
  mem
    | .out ws _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ lbvKeyOf t) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄
          (x.li.base + BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat)))) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          ((s.regs.r14.toBitVec + 1488#64) ↦₆₄ x.li.base) ∗ (x.li.base ↦₆₄* ws)) ∗ R)
  meas
    | _ => fun _ => 0

theorem m_out {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LbvArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hdi32 : t.regs.rdi.toBitVec >>> 32 = 0#64) (hdx32 : t.regs.rdx.toBitVec.toNat < 2 ^ 32)
    (hsi32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32) (hlive : (x.st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) (hlw : WrOK x.li.base (8 * lbvWords))
    (ws : List (BitVec 64)) (b : Bool) :
    (ocuts x R ra t).Region ((goMBelow (n + 1)).Outcome 0 x R ra t) (.out ws b) := by
  xenter hk
  obtain ⟨hT, h12, h13, h14, h15, hdf, hkept, hrax, hb, hlen, hok, hrd⟩ := hpre
  have hslot : 2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat < ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt ((lbvKeyOf t).toNat * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    omega
  have hslot1 : 2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat + 1 < ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt ((lbvKeyOf t).toNat * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    omega
  generalize hJ : ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat = J at hslot hslot1 ⊢
  clear hJ
  have hJ22 : J < 2 ^ 22 := by
    rw [hlen] at hslot1; simp only [lbvWords, lbvSlots] at hslot1; omega
  have hwA : WrOK (x.li.base + BitVec.ofNat 64 (8 * (2 * J))) 16 := by
    apply hlw.within
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    simp only [lbvWords, lbvSlots]
    omega
  rw [words_slot x.li.base ws (2 * J) hslot1]
  generalize hA : x.li.base + BitVec.ofNat 64 (8 * (2 * J)) = A at hwA ⊢
  clear hlw
  xrun hk
  subst hA
  refine exit_end (fun m hm => ?_)
  have hK := key_toNat t hdi32 hdx32
  have hdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by
    have e := congrArg BitVec.toNat hdi32
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at e
    have := Nat.lt_of_div_eq_zero (by decide : 0 < 2 ^ 32) e
    omega
  have hbl : b.toNat ≤ 1 := by cases b <;> decide
  have hlo32 : (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat = t.regs.rsi.toBitVec.toNat := by
    rw [h12, BitVec.toNat_setWidth]; omega
  have hhi32 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, hrax]; omega
  refine m_ret_new (n := n + 1) b ((ws.set (2 * J) (lbvKeyOf t)).set (2 * J + 1)
    (BitVec.ofNat 64 ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
      2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat))) ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept hb
    hrax (lbv_length_setSlot (li := ⟨x.li.base, ws⟩) hlen) (lbvOK_setSlot (li := ⟨x.li.base, ws⟩) hok ?_) ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hT]; bv_omega
  · intro e c w a hcl _ _
    have e0 : ((ws.set (2 * J) (lbvKeyOf t)).set (2 * J + 1) (BitVec.ofNat 64
        ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
          2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat)))[2 * J]? = some (lbvKeyOf t) := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hslot]
    have e1 : ((ws.set (2 * J) (lbvKeyOf t)).set (2 * J + 1) (BitVec.ofNat 64
        ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
          2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat)))[2 * J + 1]? = some (BitVec.ofNat 64
        ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
          2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat)) := by
      rw [List.getElem?_set_self (by rw [List.length_set]; exact hslot1)]
    simp only [LbvImg.claim, e0, e1, Option.some.injEq, Prod.mk.injEq] at hcl
    obtain ⟨he, hc, hw, ha⟩ := hcl
    rw [BitVec.toNat_ofNat, hlo32, hhi32] at hw ha
    rw [hK] at he hc
    have he' : e = t.regs.rdx.toBitVec.toNat := by omega
    have hc' : c = t.regs.rdi.toBitVec.toNat := by omega
    have hw' : w = t.regs.rsi.toBitVec.toNat := by omega
    have ha' : a = b.toNat := by omega
    subst he' hc' hw' ha'
    obtain ⟨v, hv⟩ := view_of_decodeE hlive
    obtain ⟨ent, hent, _⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
    refine ⟨by rw [hent]; rfl, hbl, ?_⟩
    have hb' : looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat
        t.regs.rdi.toBitVec.toNat = some b := hb
    rw [hb']
    cases b <;> rfl
  · show m ⊨ _
    simp only [LbvImg.cells, sLbvBase]
    rw [hT, ← h14, ← h15, split40 (lo := x.lo) (T := s.regs.rsp.toBitVec + 40#64) (by rw [← hT]; omega)]
    have a8 : s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 := by bv_omega
    have a16 : s.regs.rsp.toBitVec + 40#64 - 16#64 = s.regs.rsp.toBitVec + 24#64 := by bv_omega
    have a24 : s.regs.rsp.toBitVec + 40#64 - 24#64 = s.regs.rsp.toBitVec + 16#64 := by bv_omega
    have a32 : s.regs.rsp.toBitVec + 40#64 - 32#64 = s.regs.rsp.toBitVec + 8#64 := by bv_omega
    rw [a8, a16, a24, a32, BitVec.add_sub_cancel,
      ← words_slot_set x.li.base ws (2 * J) hslot1 (lbvKeyOf t) (BitVec.setWidth 32 s.regs.r12.toBitVec)
        (BitVec.setWidth 32 s.regs.rax.toBitVec)]
    xsep hm

theorem m_to_out {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LbvArgs) (R : SepProp) (ra : Int64)
    (t s st : MachineData) (ws : List (BitVec 64)) (b : Bool)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hsi : s.regs.rsi = t.regs.rsi)
    (hdi32 : t.regs.rdi.toBitVec >>> 32 = 0#64) (hdx32 : t.regs.rdx.toBitVec.toNat < 2 ^ 32)
    (hsi32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32) (hlive : (x.st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) (hlw : WrOK x.li.base (8 * lbvWords))
    (hrcx : s.regs.rcx.toBitVec = lbvKeyOf t) (hr9 : s.regs.r9.toBitVec = lbvSlotAddr x t)
    (hr48 : RdOK (s.regs.rsp.toBitVec - 48#64) (48 + 8))
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64) (h12 : st.regs.r12 = s.regs.rsi)
    (h13 : st.regs.r13 = s.regs.r13) (h14 : st.regs.r14 = s.regs.r14) (h15 : st.regs.r15 = s.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec.toNat = b.toNat)
    (hb : goModel x.st t = some b) (hlen : ws.length = lbvWords) (hok : LbvImg.OK ⟨x.li.base, ws⟩ x.st)
    (hm : st.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat) ∗
        ((s.regs.r14.toBitVec + 1488#64) ↦₆₄ x.li.base) ∗ (x.li.base ↦₆₄* ws) ∗
        ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r9.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    Runs (Kraken.Labels.label! "has_loose_bvar_in_go_m__out") st
      ((mcuts (n + 1) x R ra t).Tgt ((goMBelow (n + 1)).Outcome 0 x R ra t) 1) := by
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  refine Runs.mono (Cuts.runs_label (ocuts x R ra t)
    (fun i => by cases i with | out ws b => exact m_out hk n x R ra t hdi32 hdx32 hsi32 hlive hlo hlw ws b)
    (.out ws b) rfl ?_ ?_) (fun st h => Or.inl h)
  · refine ⟨?_, by rw [h12, hsi], by rw [h13, hsaved.2.2.2.1], by rw [h14, hsaved.2.2.2.2.1],
      by rw [h15, hsaved.2.2.2.2.2], hdf, hkept, hrax, hb, hlen, hok, ?_⟩
    · rw [hrsp, hT]; bv_omega
    · rw [hrsp]
      refine hr48.within ?_
      rw [show s.regs.rsp.toBitVec - 40#64 - (s.regs.rsp.toBitVec - 48#64) = 8#64 by bv_omega]
      decide
  · show st.dmem ⊨ _
    have hlo' : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
      rw [← hT]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have a40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by bv_omega
    have a32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have a24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have a16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have a8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    have a48 : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
    rw [hrsp, h14, h15, a40, a32, a24, a16, a8, split8 hlo', a48,
      show x.li.base + BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat)) =
        s.regs.r9.toBitVec from hr9.symm, ← hrcx, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1]
    xsep hm

/-- A callee's `post` opened in a continuation: the words it hands back, with the two facts on them. -/
theorem wpS_post_open {β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : β → Prop} {P : β → SepProp}
    (h : ∀ w, φ w → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (P w ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ w, ⌜φ w⌝ ∗ P w) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists] at hm
  obtain ⟨hh, ⟨w, hx⟩, hk⟩ := hm
  have hx : (A ∗ B ∗ ((⌜φ w⌝ ∗ P w) ∗ F)).holds hh := hx
  have e : (A ∗ B ∗ ((⌜φ w⌝ ∗ P w) ∗ F)) = ⌜φ w⌝ ∗ (A ∗ B ∗ (P w ∗ F)) := by
    rw [sepConj_assoc, sepConj_left_comm B, sepConj_left_comm A]
  rw [e, pure_sepConj] at hx
  exact h w hx.1 m ⟨hh, hx.2, hk⟩

set_option maxHeartbeats 4000000 in
theorem m_miss {k : Nat} (hk : XInfixAt codeM k) (n : Nat)
    (hrec : (goMBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (mcuts (n + 1) x R ra t).Region ((goMBelow (n + 1)).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx,
    ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk, hdi32, hrcx, hr9, hg, hcut, htagM⟩ := hpre
  have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hg
  simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, MachineData.noMem]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hsp, split40 (by omega)]
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hsa (by omega)
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  have hj : s.regs.rdx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); omega
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = s.regs.rdx.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  rw [← hdx, ← hdi] at hcut
  rw [← hdx] at htagM
  have hkid := kids_of_decodeE hlive hv
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [split8 (r := s.regs.rsp.toBitVec - 40#64) (lo := x.lo)
    (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
  have hdx32t : t.regs.rdx.toBitVec.toNat < 2 ^ 32 := by rw [← hdx]; exact h32
  have hsi32t : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [← hsi]; exact hsi32
  have hlivet : (x.st.decodeE t.regs.rdx.toBitVec.toNat).isSome := by rw [← hdx]; exact hlive
  have hlo48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hdi1 : (s.regs.rdi.toBitVec + 1#64).toNat = s.regs.rdi.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have htag' : Store.fld (hdrAt x.img.us s.regs.rdx.toBitVec.toNat) 0 8 = tagOf (.e v) := htag
  have e48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
  cases v with
  | app f a =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 5#32 := by
      rw [hbx]; exact tagXu htag

    obtain ⟨hcf, hca, hdf', hda⟩ := hkid
    have hcf : @LT.lt Nat instLTNat f s.regs.rdx.toBitVec.toNat := hcf
    have hca : @LT.lt Nat instLTNat a s.regs.rdx.toBitVec.toNat := hca
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := hfl
    have hf32 := lt32 hok hdf'
    have ha32 := lt32 hok hda
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1) 0#32)).toNat = f := by
      rw [hbx]; exact unit_val hw1 hf32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = a := by
      rw [hbx]; exact unit_val hw2 ha32
    obtain ⟨bf0, hbf0⟩ := Option.isSome_iff_exists.mp
      (lbi_some (st := x.st) (w := s.regs.rsi.toBitVec.toNat) f s.regs.rdi.toBitVec.toNat hdf')
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hhi]; exact hda
      · rw [hhi]; omega
      · rw [hhi]; omega
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by omega)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hhi] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_app_or hcut hv hcf hca hbf0 hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hlo]; exact hdf'
          · rw [hlo]; omega
          · rw [hlo]; omega
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by omega)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hlo] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          refine exit_runs (fun m hm => ?_)
          refine m_to_out hk n x R ra t s _ ws2 b2 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
            hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
          iterate 6 (· rfl)
          · exact hkept
          · exact hrax2
          · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
              some b2
            rw [← hsi, ← hdx, ← hdi, lbi_app_or hcut hv hcf hca hb2 hb1, hbf1]
            all_goals rfl
          · xsep hm
  | lam ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 6#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨hc1, hc2, hd1, hd2⟩ := hkid
    have hc1 : @LT.lt Nat instLTNat ty s.regs.rdx.toBitVec.toNat := hc1
    have hc2 : @LT.lt Nat instLTNat b s.regs.rdx.toBitVec.toNat := hc2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1) 0#32)).toNat = ty := by
      rw [hbx]; exact unit_val hw1 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = b := by
      rw [hbx]; exact unit_val hw2 hb32
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; omega
      · rw [hlo]; omega
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by omega)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hlo] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_lam hcut hv hc1 hc2, hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi, hdi1]; omega
          · rw [hhi]; omega
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by omega)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hhi, hdi1] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          refine exit_runs (fun m hm => ?_)
          refine m_to_out hk n x R ra t s _ ws2 b2 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
            hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
          iterate 6 (· rfl)
          · exact hkept
          · exact hrax2
          · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
              some b2
            rw [← hsi, ← hdx, ← hdi, lbi_lam hcut hv hc1 hc2, hb1, hbf1, hb2]
            all_goals rfl
          · xsep hm
  | forallE ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 7#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨hc1, hc2, hd1, hd2⟩ := hkid
    have hc1 : @LT.lt Nat instLTNat ty s.regs.rdx.toBitVec.toNat := hc1
    have hc2 : @LT.lt Nat instLTNat b s.regs.rdx.toBitVec.toNat := hc2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1) 0#32)).toNat = ty := by
      rw [hbx]; exact unit_val hw1 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = b := by
      rw [hbx]; exact unit_val hw2 hb32
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; omega
      · rw [hlo]; omega
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by omega)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hlo] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_forallE hcut hv hc1 hc2, hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi, hdi1]; omega
          · rw [hhi]; omega
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by omega)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hhi, hdi1] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          refine exit_runs (fun m hm => ?_)
          refine m_to_out hk n x R ra t s _ ws2 b2 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
            hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
          iterate 6 (· rfl)
          · exact hkept
          · exact hrax2
          · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
              some b2
            rw [← hsi, ← hdx, ← hdi, lbi_forallE hcut hv hc1 hc2, hb1, hbf1, hb2]
            all_goals rfl
          · xsep hm
  | letE ty vv b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 8#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5
    obtain ⟨hc1, hc2, hc3, hd1, hd2, hd3⟩ := hkid
    have hc1 : @LT.lt Nat instLTNat ty s.regs.rdx.toBitVec.toNat := hc1
    have hc2 : @LT.lt Nat instLTNat vv s.regs.rdx.toBitVec.toNat := hc2
    have hc3 : @LT.lt Nat instLTNat b s.regs.rdx.toBitVec.toNat := hc3
    obtain ⟨hw1, hw3⟩ : u64At x.img.us (s.regs.rdx.toBitVec.toNat + 2) = pack ty vv ∧
        u64At x.img.us (s.regs.rdx.toBitVec.toNat + 6) = pack b 0 := hfl
    have ht32 := lt32 hok hd1
    have hv32 := lt32 hok hd2
    have hb32 := lt32 hok hd3
    obtain ⟨hu2, hu3⟩ := u64At_pack hw1 ht32 hv32
    obtain ⟨hu6, -⟩ := u64At_pack hw3 hb32 (by omega)
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = ty := by
      rw [hbx]; exact unit_val hu2 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3) 0#32)).toNat = vv := by
      rw [hbx]; exact unit_val hu3 hv32
    have hlo3 : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 6) 0#32)).toNat = b := by
      rw [hbx]; exact unit_val hu6 hb32
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; omega
      · rw [hlo]; omega
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by omega)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hlo] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_letE hcut hv hc1 hc2 hc3, hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi]; omega
          · rw [hhi]; omega
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by omega)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hhi] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          · have hbt2 := b_of_nz hrax2 ‹(BitVec.setWidth 32 s''.regs.rax.toBitVec == 0#32) = false›
            refine exit_runs (fun m hm => ?_)
            refine m_to_out hk n x R ra t s _ ws2 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
              hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
            iterate 6 (· rfl)
            · exact hkept
            · rw [hrax2, hbt2]
            · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
                some true
              rw [← hsi, ← hdx, ← hdi, lbi_letE hcut hv hc1 hc2 hc3, hb1, hbf1, hb2, hbt2]
              all_goals rfl
            · xsep hm
          · have hbf2 := b_of_z hrax2 ‹BitVec.setWidth 32 s''.regs.rax.toBitVec = 0#32›
            xcallHe hrec with ({ x with li := ⟨x.li.base, ws2⟩ } : LbvArgs) (frame := F'')
            case hd => decide
            case hmem =>
              simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
                MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [e48, memRegion_zero]
              xent
            case hal =>
              show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            case hdf => rfl
            case hargs =>
              simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64]
              refine ⟨⟨hok, hlim, hl2, hbase, hok2, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
              · rw [hlo3]; exact hd3
              · rw [hlo3, hdi1]; omega
              · rw [hlo3]; omega
            case hacc =>
              simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              refine ⟨hrB, hrS, ?_, hlacc⟩
              have h48 := StackArea.below (n := 48) hsa (by omega)
              rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
              exact h48
            case hstk =>
              show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
              rw [e48]
              refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
            case hend =>
              intro ra' a' se hends hm'
              exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                any_of (by xent) hm'⟩))
            case hret =>
              intro s''' hres
              simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64] at hres
              obtain ⟨b3, hb3, hrax3⟩ := hres
              simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
              refine wpS_post_open (fun ws3 hw3 => ?_)
              obtain ⟨hl3, hok3⟩ := hw3
              rw [hlo3, hdi1] at hb3
              xrun hk stops ["has_loose_bvar_in_go_m__out"]
              refine exit_runs (fun m hm => ?_)
              refine m_to_out hk n x R ra t s _ ws3 b3 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
                hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl3 hok3 ?_
              iterate 6 (· rfl)
              · exact hkept
              · exact hrax3
              · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
                  some b3
                rw [← hsi, ← hdx, ← hdi, lbi_letE hcut hv hc1 hc2 hc3, hb1, hbf1, hb2, hbf2, hb3]
                all_goals rfl
              · xsep hm
  | proj sn i e =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 11#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5; have n8 := tagNe hX 8
    obtain ⟨hcs, hce, hde⟩ := hkid
    have hcs : @LT.lt Nat instLTNat sn s.regs.rdx.toBitVec.toNat := hcs
    have hce : @LT.lt Nat instLTNat e s.regs.rdx.toBitVec.toNat := hce
    obtain ⟨hw1, -⟩ : u64At x.img.us (s.regs.rdx.toBitVec.toNat + 2) = pack sn e ∧ _ := hfl
    have he32 := lt32 hok hde
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3) 0#32)).toNat = e := by
      rw [hbx]; exact unit_val (u64At_pack hw1 (by omega) he32).2 he32
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hhi]; exact hde
      · rw [hhi]; omega
      · rw [hhi]; omega
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by omega)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hhi] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      refine exit_runs (fun m hm => ?_)
      refine m_to_out hk n x R ra t s _ ws1 b1 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
        hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
      iterate 6 (· rfl)
      · exact hkept
      · exact hrax1
      · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
          some b1
        rw [← hsi, ← hdx, ← hdi, lbi_proj hcut hv hce, hb1]
        all_goals rfl
      ·
        simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm
        rw [e48, memRegion_zero] at hm
        xsep hm
  | bvar _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals omega
  | fvar _ _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals omega
  | sort _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals omega
  | const _ _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals omega
  | natLit _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals omega
  | strLit _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals omega

theorem meetsM_below {k : Nat} (hk : XInfixAt codeM k)
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")) :
    ∀ n, (goMBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meetsM_below hk hgo n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (mcuts (n + 1) x R ra t).runs_label
      (fun | .entry => m_entry hk n hrec hgo x R ra t | .miss => m_miss hk n hrec x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩
      hmem

theorem goMC_meets_code {k : Nat} (hk : XInfixAt codeM k)
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")) :
    goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m") := by
  intro x R ra t hcall hargs hacc hstk
  exact meetsM_below hk hgo (t.regs.rdx.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

theorem goMC_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k) :
    goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m") :=
  goMC_meets_code (code_eq_text ▸ hk).append_right
    (goC_meets_code (code_eq_text ▸ hk).append_left.append_right)

omit [XHost] in
/-- `movq %rdi, %rcx; orq %rsi, %rcx; shrq $32, %rcx` found zero: both below `2^32`. -/
theorem or_shr {a b : BitVec 64} (h : (a ||| b) >>> 32 = 0#64) : a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1
  have ha : a.toNat ≤ a.toNat ||| b.toNat := Nat.left_le_or
  have hb : b.toNat ≤ a.toNat ||| b.toNat := Nat.right_le_or
  omega

inductive ECut | entry

def ecuts {α : Type} (c : Contract α) (l : String) (x : α) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ECut where
  lab
    | .entry => l
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ c.args x s ∧ c.acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (c.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 2000000 in
theorem i_entry {k : Nat} (hk : XInfixAt codeI k) (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go"))
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ecuts hasLooseBVarInC "has_loose_bvar_in" x R ra t).Region (hasLooseBVarInC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx, ⟨hok, hlim, hlen, hbase, hliok, hlive⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk⟩ := hpre
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by
    have h := hstk.1
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by bv_omega] at h
  xrun hk
  ·
    xend
    refine lbv_exh (R := R) ?_ ?_ ?_ ?_ ?_
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · exact hdf
    · exact hkept
    · exact any_of (by xent) hm
  ·
    have hne : t.regs.rsi.toBitVec.toNat ≠ 0 := by
      intro h0
      have h := ‹(s.regs.rsi.toBitVec == 0#64) = false›
      rw [hsi, show t.regs.rsi.toBitVec = 0#64 from BitVec.eq_of_toNat_eq h0] at h
      exact absurd h (by decide)
    obtain ⟨hd32, hw32⟩ := or_shr ‹(s.regs.rdi.toBitVec ||| s.regs.rsi.toBitVec) >>> 32 = 0#64›
    have he32 := lt32 hok hlive
    have hsipos : 0 < s.regs.rsi.toBitVec.toNat := by
      rw [hsi]; exact Nat.pos_of_ne_zero hne
    obtain ⟨vg, hvg⟩ := view_of_decodeE hlive
    have hwsg := (live_facts2 hok hvg).2.2.2.1
    have hjg : s.regs.rdx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e vg); omega
    rw [show hasLooseBVarInC.pre x t.noMem
          = (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗
              (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
                memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗
            x.li.cells t.regs.r14.toBitVec) from rfl]
    rw [← hsaved.2.2.2.2.2]
    xstep 1
    xrun hk
    ·
      refine exitS_tail hgm (x := x) (R := R) (ra := ra) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_
      · simp only [hasLooseBVarInC, goMC, lbvReadC, LbvCells, RdCells, MachineData.noMem]
        rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsp, memRegion_zero, SepProp.emp_sepConj]
        exact SepProp.entails_refl _
      · refine ⟨hok, hlim, hlen, hbase, hliok, ⟨hlive, ?_⟩, hsipos, ?_⟩
        · simp only [MachineData.noMem]; omega
        · simp only [MachineData.noMem]; omega
      · exact ⟨hrB, hrS, hsa, hlacc⟩
      · exact hstk
      · intro m st _ ho
        refine Or.inl (lbv_out ?_ ?_ ?_ ?_ ho)
        · exact hsp
        · exact hsaved
        · exact hkept
        intro b hb
        simp only [goModel] at hb ⊢
        simp only [hne, ↓reduceIte]
        rw [← hsi, ← hdi, ← hdx]
        exact hb
    refine exitS_tail hgo (x := x.toRdArgs) (R := x.li.cells t.regs.r14.toBitVec ∗ R) (ra := ra)
      (by decide) ?_ hal hdf ?_ ?_ ?_ ?_
    · simp only [hasLooseBVarInC, goC, lbvReadC, readC, LbvCells, RdCells, MachineData.noMem]
      rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsp, memRegion_zero, SepProp.emp_sepConj,
        SepProp.sepConj_assoc]
      exact SepProp.entails_refl _
    · refine ⟨hok, hlim, hlive, ?_⟩
      simp only [MachineData.noMem]
      omega
    · exact ⟨hrB, hrS, hsa⟩
    · exact hstk
    · intro m st _ ho
      refine Or.inl (lbv_out_of_rd hlen hliok ?_ ?_ ?_ ?_ ho)
      · exact hsp
      · exact hsaved
      · exact hkept
      intro b hb
      simp only [goModel, MachineData.noMem] at hb ⊢
      simp only [hne, ↓reduceIte]
      rw [← hsi, ← hdi, ← hdx]
      exact hb
  ·
    have h0 : t.regs.rsi.toBitVec.toNat = 0 := by
      rw [← hsi, ‹s.regs.rsi.toBitVec = 0#64›]; rfl
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, false, by simp only [hasLooseBVarInC, lbvReadC, MachineData.noMem, h0, ite_true], rfl⟩
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]; rfl
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
        (hasLooseBVarInC.post x t.noMem _ ∗ R)
      rw [memRegion_zero, SepProp.emp_sepConj, ← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
        (SepProp.sepConj_mono_left ?_)) hm
      exact lbv_post_intro hlen hliok

set_option maxHeartbeats 2000000 in
theorem h_entry {k : Nat} (hk : XInfixAt codeH k)
    (hin : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ecuts hasLooseBVarC "has_loose_bvar" x R ra t).Region (hasLooseBVarC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx, ⟨hok, hlim, hlen, hbase, hliok, hlive⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk⟩ := hpre
  xrun hk
  refine exitS_tail hin (x := x) (R := R) (ra := ra) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_
  · simp only [hasLooseBVarC, hasLooseBVarInC, lbvReadC, LbvCells, RdCells, MachineData.noMem]
    rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsp, memRegion_zero, SepProp.emp_sepConj]
    exact SepProp.entails_refl _
  · exact ⟨hok, hlim, hlen, hbase, hliok, hlive⟩
  · exact ⟨hrB, hrS, hsa, hlacc⟩
  · exact hstk
  · intro m st _ ho
    refine Or.inl (lbv_out ?_ ?_ ?_ ?_ ho)
    · exact hsp
    · exact hsaved
    · exact hkept
    intro b hb
    simp only [MachineData.noMem] at hb ⊢
    rw [lbb_eq_lbi, ← hsi, ← hdi]
    exact hb

/-! ## The three functions meet their contracts -/

theorem in_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  have hgo := goC_meets_code hk.append_left.append_right
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ecuts hasLooseBVarInC "has_loose_bvar_in" x R ra t).runs_label
    (fun | .entry => i_entry hk.append_left.append_left.append_right hgo hgm x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩ hmem

theorem b_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar") := by
  have hin := in_meets_code hk hgm
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ecuts hasLooseBVarC "has_loose_bvar" x R ra t).runs_label
    (fun | .entry => h_entry hk.append_left.append_left.append_left hin x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩ hmem

theorem has_loose_bvar_in_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  in_meets_code (code_eq_text ▸ hk) hgm

/-- **`has_loose_bvar` meets its contract**: as `has_loose_bvar_in_meets`, with `i` in `rdi`, `e` in `rsi` and the
answer `looseBVarBS st e i` (the tail jump to `has_loose_bvar_in` with the window 1; `lbb_eq_lbi`), and gated on
the memo walk's contract for the same reason. -/
theorem has_loose_bvar_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar") :=
  b_meets_code (code_eq_text ▸ hk) hgm

end ConLecheX86.F2.Prove.F5.HLB
