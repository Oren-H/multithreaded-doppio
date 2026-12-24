import ConLecheX86.F2.Again.Open
import ConLecheX86.F2.Again.Exits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs bytesOf textImage SliceOk)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK boot_of_ult wr_from wr_at wbase_aligned addr_zero)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Walk.Fold (region56 wpS_pureL)
open ConLecheX86.Isa

namespace ConLecheX86.F2.Again

/-- `cl_fold` to its return; behind the call of `cl_mark` it is `foldRest`. -/
def foldMain : Program := ⸨prog|
cl_fold:
  movq %r8, %rax
  negq %rax
  andl $2097151, %eax
  leaq 2097152(%rax), %r11
  cmpq %r11, %r9
  jb cl_fold__noclaim
  leaq (%r8,%rax), %r10
  leaq 0(%r10), %r11
  cmpq %r11, 4088(%r11)
  jne cl_fold__noclaim
  cmpq %r10, 512(%r11)
  jne cl_fold__noclaim
  movq 1208(%r11), %r10
  addq %rax, %r10
  cmpq %r9, %r10
  jne cl_fold__noclaim
  cmpq %rdi, 1408(%r11)
  jne cl_fold__noclaim
  cmpq %rsi, 520(%r11)
  jne cl_fold__noclaim
  movq %rsp, 0(%r11)
  movq %rbx, 8(%r11)
  movq %rbp, 16(%r11)
  movq %r12, 24(%r11)
  movq %r13, 32(%r11)
  movq %r14, 40(%r11)
  movq %r15, 48(%r11)
  movq %r11, %r14
  movq $0, 4088(%r14)
  movq 2144(%r14), %r15
  movq 1216(%r14), %rsp
  callq cl_mark
  callq drv_fold
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

def foldNo : Program := ⸨prog|
cl_fold__noclaim:
  movl $3, %eax
  retq⸩

def codeFold : Program := foldMain ++ foldNo

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The state block's named words while the fold runs: the saved registers and what the two entries left. -/
def BlockWords (x : CallArgs) (w : Saved) (top B : BitVec 64) : SepProp :=
  ExitCells (Wof x) w ∗ ((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗ ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 512#64) ↦₆₄ Wof x) ∗
    ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗ ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size)

/-- **What stands behind the copy**: the heap with the view (`Whole`), the heap of the named words, and the block's words `ws` as the two hold them. -/
structure Marked1 {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) (w : Saved) (hT hE : Heap) (ws : List (BitVec 64)) : Prop where
  whole : Whole P x hT
  boot : BootOK x
  words : (BlockWords x w (P.top x) (P.B x)).holds hE
  disj : hT.Disjoint hE
  len : ws.length = 512
  block : exactly (hT.union hE) ⊢ (Wof x ↦₆₄* ws) ∗ anyHeap

/-- The frame of the first fold: all but the view's heap, the return cell below the stack's top and the lent table. -/
def FirstFrame (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra : BitVec 64) (hE : Heap) (ws : List (BitVec 64)) (R : SepProp) : SepProp :=
  exactly hE ∗ ((Wof x + 57737216#64) ↦₆₄* ws) ∗ Flag (Wof x) (ws.getD 273 0#64) ∗ RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ R)

/-- **The state at the first fold's start**, the entry of `cap_tiers`; `k`: the place of what stands behind the call. -/
def AtFirst {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) (w : Saved) (ra : BitVec 64) (R : SepProp) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cap_tiers" ∧ GoRegsAt P x st.data ∧ ∃ k, XInfixAt foldRest k ∧ ∃ (hT hE : Heap) (ws : List (BitVec 64)), Marked1 P x w hT hE ws ∧
    st.data.dmem ⊨ (exactly hT ∗ ((P.top x - 8#64) ↦₆₄ (Host.addrOf k).toBitVec) ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ FirstFrame code ro k0 k1 x w ra hE ws R

/-! ## The block's words, out of the two heaps -/

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem sub_of_seven {S y : BitVec 64} (h : InRegion S 56 y) : InRegion S 8 y ∨ InRegion (S + 8#64) 8 y ∨ InRegion (S + 16#64) 8 y ∨ InRegion (S + 24#64) 8 y ∨ InRegion (S + 32#64) 8 y ∨
    InRegion (S + 40#64) 8 y ∨ InRegion (S + 48#64) 8 y := by
  unfold InRegion at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The addresses of the named words. -/
def BlockAt (S y : BitVec 64) : Prop :=
  (InRegion S 8 y ∨ InRegion (S + 8#64) 8 y ∨ InRegion (S + 16#64) 8 y ∨ InRegion (S + 24#64) 8 y ∨ InRegion (S + 32#64) 8 y ∨ InRegion (S + 40#64) 8 y ∨ InRegion (S + 48#64) 8 y) ∨
    InRegion (S + 1216#64) 8 y ∨ InRegion (S + 2144#64) 8 y ∨ InRegion (S + 4088#64) 8 y ∨ InRegion (S + 512#64) 8 y ∨ InRegion (S + 1208#64) 8 y ∨ InRegion (S + 1408#64) 8 y ∨ InRegion (S + 520#64) 8 y

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem owns_block (x : CallArgs) (w : Saved) (top B : BitVec 64) : Loose.Owns (BlockWords x w top B) (BlockAt (Wof x)) := by
  unfold BlockWords ExitCells BlockAt
  exact Loose.owns_sepConj (Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <|
      Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) (Loose.owns_word64 _ _)) <|
    Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <|
    Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) (Loose.owns_word64 _ _)

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- A stretch that zero bytes give lies among them. -/
theorem in_zeros {A p y : BitVec 64} {n : Nat} {H : SepProp} (h : ConLecheX86.Prove.F9.ClCheck.zbytes A n ⊢ memRegion p 8 ∗ H) (hn : n ≤ 2 ^ 64) (hy : InRegion p 8 y) : InRegion A n y := by
  have hz : (A ↦ₛ List.replicate n 0#8).holds (Heap.bytesK .rw A (List.replicate n 0#8)) :=
    pointsToBytes_holds.mpr ⟨by rw [List.length_replicate]; exact hn, rfl⟩
  obtain ⟨h1, h2, -, hu, hr, -⟩ := h _ hz
  have e1 := ((Loose.owns_region p 8) h1 hr).1 y
  have e2 := ((Loose.owns_bytes A (List.replicate n 0#8)) _ hz).1 y
  rw [List.length_replicate] at e2
  refine e2.mpr ?_
  rw [hu]
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (e1.mp hy)
  show (h1.phys y).or (h2.phys y) ≠ none
  rw [hc]; exact Option.some_ne_none _

/-- The return cell below the stack's top lies behind the first 2 MiB of the region. -/
theorem top_behind {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) {x : CallArgs} (hb : BootOK x) (hel : P.ElOK x) (hl : Lof x ≤ 2 ^ 64) {y : BitVec 64} (hy : InRegion (P.top x - 8#64) 8 y) :
    InRegion (Wof x + 2097152#64) (Lof x - 2097152) y :=
  in_zeros (P.hole x hb hel) (Nat.le_trans (Nat.sub_le _ _) hl) hy

/-- **The two heaps hold the whole block, as 512 words.** -/
theorem block_words {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} {hT hE : Heap} (hW : Whole P x hT) (hb : BootOK x) (hs : SliceOk x.work x.wlen) {w : Saved}
    (hw : (BlockWords x w (P.top x) (P.B x)).holds hE) (hd : hT.Disjoint hE) :
    ∃ ws : List (BitVec 64), ws.length = 512 ∧ exactly (hT.union hE) = (Wof x ↦₆₄* ws) ∗ exactly (without (hT.union hE) (Wof x) 4096) := by
  refine exactly_words (k := 512) (by lia) fun y hy => ?_
  have hb' : (padOf x.work).toNat + 2097152 ≤ x.wlen := hb
  have hs' : x.work.toNat + x.wlen ≤ 2 ^ 64 := hs
  have hL : Lof x = x.wlen - (padOf x.work).toNat := rfl
  have hWn : (Wof x).toNat = x.work.toNat + (padOf x.work).toNat := by show (x.work + padOf x.work).toNat = _; rw [BitVec.toNat_add]; lia
  have hy' : (y - Wof x).toNat < 4096 := hy
  have hyn : y.toNat = (Wof x).toNat + (y - Wof x).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hreg : InRegion x.work x.wlen y := by unfold InRegion; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have inE : BlockAt (Wof x) y → ∃ b, (hT.union hE).phys y = some (.rw b) := fun h => by
    obtain ⟨h1, h2, -⟩ := (owns_block x w (P.top x) (P.B x)) hE hw
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((h1 y).mp h)
    rcases c with b | b
    · refine ⟨b, ?_⟩
      show (hT.phys y).or (hE.phys y) = _
      rcases hd.1 y with e | e | ⟨b', -, e⟩
      · rw [e, Option.none_or, hc]
      · rw [e] at hc; cases hc
      · rw [e] at hc; cases hc
    · exact absurd hc (h2 y b)
  rcases hW.own y hreg with hn | ⟨b, hbT⟩
  · unfold Named at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h | h
    · exact inE (Or.inl (sub_of_seven h))
    · exact inE (Or.inr (Or.inl h))
    · exact inE (Or.inr (Or.inr (Or.inl h)))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · exfalso
      have := top_behind P hb hW.el (by lia) h
      unfold InRegion at this
      have h3 : (y - (Wof x + 2097152#64)).toNat = 2 ^ 64 + (y - Wof x).toNat - 2097152 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    · exfalso; unfold InRegion at h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exfalso; unfold InRegion at h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · refine ⟨b, ?_⟩
    show (hT.phys y).or (hE.phys y) = _
    rw [hbT]; rfl

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The two facts in front. -/
theorem pull (φ ψ : Prop) (r X E C T O R : SepProp) : r ∗ ((⌜φ⌝ ∗ (X ∗ ((E ∗ (⌜ψ⌝ ∗ C)) ∗ (T ∗ O)))) ∗ R) ⊢ ⌜φ ∧ ψ⌝ ∗ (r ∗ (E ∗ C ∗ X ∗ T ∗ O) ∗ R) := by
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ⌜φ⌝ ∗ (⌜ψ⌝ ∗ (r ∗ (E ∗ C ∗ X ∗ T ∗ O) ∗ R)))) ?_
  exact pure_elim fun h1 => pure_elim fun h2 => pure_intro ⟨h1, h2⟩

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- Named words beside an exact heap, as an exact heap of their own. -/
theorem exact_beside (A : SepProp) (hT : Heap) : exactly hT ∗ A ⊢ ∃∗ hE : Heap, ⌜A.holds hE ∧ hT.Disjoint hE⌝ ∗ (exactly hT ∗ exactly hE) := by
  rintro g ⟨a, b, hd, rfl, rfl, hb⟩
  refine ⟨b, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨hb, hd⟩, _, _, hd, rfl, rfl, rfl⟩

/-- The copy and the flag with their contents. A name of its own, so that no proof compares the two addresses by computing. -/
def AgainAt (S v : BitVec 64) (ws : List (BitVec 64)) : SepProp := ((S + 57737216#64) ↦₆₄* ws) ∗ Flag S v

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The places of the copy and of the flag, their contents named. -/
theorem again_open (S : BitVec 64) : AgainPlace S ⊢ ∃∗ y : BitVec 64 × List (BitVec 64), ⌜y.2.length = 512⌝ ∗ AgainAt S y.1 y.2 := by
  unfold AgainPlace AgainAt
  refine entails_trans (sepConj_mono_left (Restart.region_words 512 (S + 57737216#64) (by lia))) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun ws => ?_
  rw [sepConj_sepExists]
  refine sepExists_elim fun v => entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepExists_intro (P := fun y : BitVec 64 × List (BitVec 64) =>
    ⌜y.2.length = 512⌝ ∗ (((S + 57737216#64) ↦₆₄* y.2) ∗ Flag S y.1)) (v, ws))

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
set_option maxRecDepth 100000 in
/-- The words as the walk leaves them, put together as `BlockWords`. -/
theorem block_regroup (x : CallArgs) (w : Saved) (top B : BitVec 64) (r M C F T O R X : SepProp) :
    ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 48#64) ↦₆₄ w.r15) ∗ ((Wof x + 40#64) ↦₆₄ w.r14) ∗ ((Wof x + 32#64) ↦₆₄ w.r13) ∗ ((Wof x + 24#64) ↦₆₄ w.r12) ∗ ((Wof x + 16#64) ↦₆₄ w.rbp) ∗
      ((Wof x + 8#64) ↦₆₄ w.rbx) ∗ (Wof x ↦₆₄ w.ersp) ∗ r ∗ (((Wof x + 512#64) ↦₆₄ Wof x) ∗ ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗
        ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗ ((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗ M ∗ (C ∗ F) ∗ X ∗ T ∗ O) ∗ R =
      M ∗ ((X ∗ BlockWords x w top B) ∗ (C ∗ F) ∗ (T ∗ O ∗ r ∗ R)) := by
  unfold BlockWords ExitCells
  ac_rfl

/-- The saved registers of the entry's caller. -/
def savedOf (t : MachineData) : Saved :=
  ⟨t.regs.rsp.toBitVec, t.regs.rbx.toBitVec, t.regs.rbp.toBitVec, t.regs.r12.toBitVec, t.regs.r13.toBitVec, t.regs.r14.toBitVec, t.regs.r15.toBitVec⟩

inductive FCut | entry

/-- The cuts of `cl_fold` up to its first fold. -/
def fcuts {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (Inv : CallArgs → List (BitVec 8) → Prop) (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "cl_fold"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ (clFoldC code ro k0 k1 Inv).args x s ∧ (clFoldC code ro k0 k1 Inv).acc x s ∧
        Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (callPreFold code ro k0 k1 Inv x ∗ R))
  meas
    | .entry => fun _ => 0

/-- Where the runs from `cl_fold` come: back to the caller at a guard, or to the first fold. -/
def HeadPost {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (Inv : CallArgs → List (BitVec 8) → Prop) (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (clFoldC code ro k0 k1 Inv).Outcome 0 x R ra t st ∨ AtFirst P x (savedOf t) ra.toBitVec R st

set_option maxHeartbeats 4000000 in
theorem fr_entry {k : Nat} (hk : XInfixAt codeFold k) {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (Inv : CallArgs → List (BitVec 8) → Prop)
    (hI : ∀ x w s, CallAccFold code ro k0 k1 x s → Inv x w → pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ JAgain P x ∗ anyHeap)
    (htbl : ∀ a, RO2 code ro k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 a)
    {km : Nat} (hmark : XInfixAt codeMark km) (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts P Inv x R ra t).Region (HeadPost P Inv x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hcin, hapart⟩, hacc, hal⟩ := hpre
  obtain ⟨hrP, hrW, hwW, hrR, hwR, hrImg⟩ := hacc
  xrun hk
  · rename_i hge
    obtain ⟨hdi, hsi, -, -, hw8, hr9, hsI, hsP, hsW, -⟩ := hcin
    have hboot8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat + 2097152 ≤ s.regs.r9.toBitVec.toNat := boot_of_ult _ _ hge
    have hboot : (padOf x.work).toNat + 2097152 ≤ x.wlen := by
      rw [← hw8, ← hr9]; exact hboot8
    have hsav : savedOf s = savedOf t := by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsaved
      unfold savedOf
      rw [hsp, b1, b2, b3, b4, b5, b6]
    have hbootR : (padOf s.regs.r8.toBitVec).toNat + 2097152 ≤ x.wlen := by rw [hw8]; exact hboot
    have hwF := wr_from s.regs.r8.toBitVec (hw8 ▸ hwW : WrOK s.regs.r8.toBitVec x.wlen) (by rw [hw8]; lia)
    have hWofP : Wof x = s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec := by show x.work + padOf x.work = _; rw [← hw8]
    have hent : (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ callPreFold code ro k0 k1 Inv x ∗ R ⊢
        ∃∗ y : Heap × BitVec 64 × List (BitVec 64), ⌜Whole P x y.1 ∧ y.2.2.length = 512⌝ ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
        memRegion (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 8#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 16#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 24#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 32#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 40#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 48#64) 8 ∗
        memRegion (P.top x - 8#64) 8 ∗ AgainAt (Wof x) y.2.1 y.2.2 ∗
        exactly y.1 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x) ∗ R)) := by
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (open_fold P x Inv (fun w hw => hI x w s ⟨hrP, hrW, hwW, hrR, hwR, hrImg⟩ hw) (htbl x)))) ?_
      rw [sepExists_sepConj, sepConj_sepExists]
      refine sepExists_elim fun hT => ?_
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (again_open (Wof x)))))))) ?_
      simp only [sepExists_sepConj, sepConj_sepExists]
      refine sepExists_elim fun y => entails_trans ?_ (sepExists_intro (hT, y))
      refine entails_trans (pull _ _ _ _ _ _ _ _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_)))
      unfold ExtraCells
      rw [hWofP]
      dsimp only
      refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (region56 (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)))))) ?_
      exact Entails.of_eq (by ac_rfl)
    refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => Satisfies.mono hent hm) ?_
    refine Restart.wpS_openEx (fun y hy => ?_)
    obtain ⟨hT, fl, old⟩ := y
    obtain ⟨hW, hold⟩ := hy
    dsimp only at hW hold ⊢
    unfold AgainAt Flag
    generalize hC : Wof x + 57737216#64 = C
    generalize hFl : Wof x + 57741312#64 = Fl
    xrun hk
    ·
      have h14e : s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) = Wof x := hWofP.symm
      simp only [h14e]
      refine wpS_conseq (M' := Satisfies (∃∗ hE : Heap, ⌜(BlockWords x (savedOf s) (P.top x) (P.B x)).holds hE ∧ hT.Disjoint hE⌝ ∗ (memRegion (P.top x - 8#64) 8 ∗ ((exactly hT ∗ exactly hE) ∗
        ((C ↦₆₄* old) ∗ (Fl ↦₆₄ fl)) ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))))) (fun m hm => Satisfies.mono ?_ hm) ?_
      · refine entails_trans (Entails.of_eq (block_regroup x (savedOf s) (P.top x) (P.B x) _ _ _ _ _ _ _ _)) ?_
        · refine entails_trans (sepConj_mono_right (sepConj_mono_left (exact_beside _ hT))) ?_
          simp only [sepExists_sepConj, sepConj_sepExists]
          refine sepExists_elim fun hE => entails_trans ?_ (sepExists_intro hE)
          exact Entails.of_eq (by ac_rfl)
      refine Restart.wpS_openEx (fun hE hy => ?_)
      obtain ⟨hw, hd⟩ := hy
      obtain ⟨ws, hl, he⟩ := block_words hW hboot hsW hw hd
      rw [← exactly_union hd, he]
      have hb' : (padOf x.work).toNat + 2097152 ≤ x.wlen := hboot
      have hS : WrOK (Wof x) 4096 := by rw [hWofP]; exact hwF.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hw8]; lia)
      have hstk := P.stk x hboot hW.el hsW hwW
      refine wpS_call_at (F := MarkArgs.pre ⟨Wof x, ws, old, fl⟩ ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) ?_ hstk.2.2.2 hstk.2.2.1 hdf ?_
      · show _ ⊢ memRegion (P.top x - 8#64) 8 ∗ (((Wof x ↦₆₄* ws) ∗ ((Wof x + 57737216#64) ↦₆₄* old) ∗ ((Wof x + 57741312#64) ↦₆₄ fl)) ∗ _)
        rw [hC, hFl]
        exact Entails.of_eq (by ac_rfl)
      · intro j hj m hm
        have hm' : m ⊨ MarkArgs.pre ⟨Wof x, ws, old, fl⟩ ∗ (((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
            (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) :=
          Satisfies.mono (Entails.of_eq (by ac_rfl)) (show m ⊨ ((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (MarkArgs.pre ⟨Wof x, ws, old, fl⟩ ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
            (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) from hm)
        refine Runs.mono (mark_runs (x := ⟨Wof x, ws, old, fl⟩) (R := ((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
          (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) hmark ?_ ?_ ?_) ?_
        · exact ⟨hl, hold, rfl, RdOK.of_wr hS, wrOK_inside hwW (fun y hy => hW.inside y (by unfold Named; simp only [hy, true_or, or_true])) (by lia),
            wrOK_inside hwW (fun y hy => hW.inside y (by unfold Named; simp only [hy, or_true])) (by lia)⟩
        · exact hdf
        · exact hm'
        rintro ⟨s3, pc⟩ ⟨hpc, hsp3, ⟨-, -, -, -, g14, g15⟩, hdf3, hm3⟩
        dsimp only at hpc hsp3 g14 g15 hdf3 hm3
        refine Or.inl (Or.inr ⟨hpc, ⟨congrArg (·.toBitVec) g14, congrArg (·.toBitVec) g15, congrArg (·.toBitVec) hsp3, hdf3⟩, j, hj, hT, hE, ws, ⟨hW, hboot, ?_, hd, hl, ?_⟩, Satisfies.mono ?_ hm3⟩)
        · rw [← hsav]; exact hw
        · rw [he]; exact sepConj_mono_right (entails_anyHeap _)
        · unfold MarkArgs.post FirstFrame Flag
          rw [← hsav]
          show ((Wof x ↦₆₄* ws) ∗ ((Wof x + 57737216#64) ↦₆₄* ws) ∗ ((Wof x + 57741312#64) ↦₆₄ ws.getD 273 0#64)) ∗ _ ⊢
            (exactly hT ∗ ((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ (exactly hE ∗ ((Wof x + 57737216#64) ↦₆₄* ws) ∗
              ((Wof x + 57741312#64) ↦₆₄ ws.getD 273 0#64) ∗ RO2 code ro k0 k1 x ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))
          rw [hC, hFl]
          show ((Wof x ↦₆₄* ws) ∗ (C ↦₆₄* ws) ∗ (Fl ↦₆₄ ws.getD 273 0#64)) ∗ (((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (exactly (without (hT.union hE) (Wof x) 4096) ∗
            (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) ⊢ _
          refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((Wof x ↦₆₄* ws) ∗ exactly (without (hT.union hE) (Wof x) 4096)) ∗ (((P.top x - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ (C ↦₆₄* ws) ∗
            (Fl ↦₆₄ ws.getD 273 0#64) ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 x ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))) ?_
          rw [← he, exactly_union hd]
          exact Entails.of_eq (by ac_rfl)
    all_goals
      xend
      refine Or.inl (Or.inl ⟨rfl, ⟨congrArg (fun r => r.toBitVec + 8#64) hsp, hdf, hsaved, ?_⟩, hkept, show (3#64 : BitVec 64).toNat < 4 by decide,
        fun h => absurd h (show (3#64 : BitVec 64) ≠ 0#64 by decide)⟩)
      apply sysv_ret_mem (by lia)
      rw [memRegion_zero, emp_sepConj, ← hsp]
      refine Satisfies.mono ?_ hm
      exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_anyHeap _) (entails_refl _))
  ·
    xend
    refine Or.inl (Or.inl ⟨rfl, ⟨congrArg (fun r => r.toBitVec + 8#64) hsp, hdf, hsaved, ?_⟩, hkept, show (3#64 : BitVec 64).toNat < 4 by decide,
      fun h => absurd h (show (3#64 : BitVec 64) ≠ 0#64 by decide)⟩)
    apply sysv_ret_mem (by lia)
    rw [memRegion_zero, emp_sepConj, ← hsp]
    refine Satisfies.mono ?_ hm
    exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_anyHeap _) (entails_refl _))

end ConLecheX86.F2.Again
