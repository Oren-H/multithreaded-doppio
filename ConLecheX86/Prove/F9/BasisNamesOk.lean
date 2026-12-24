import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.Prove.F9.BasisReserved
import ConLecheX86.Prove.F9.PinListLink
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.BasisNamesSpec
import ConLecheX86.Prove.F9.PinListSpec
import ConLecheX86.Prove.F9.Exh

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreCells StoreImg StoreImgOK)
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt BlockAt declTag u32At)
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 end_mem exit_tail outcome_tail ends_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.BasisNames

variable [XHost]

/-! ## `basis_hit_at` with the member bounds asked only when the counts agree -/

section HitW

open ConLecheX86.Prove.F9.BasisHitAt
open ConLecheX86.Prove.F9.BlkMember (memW nTC rd_word ult_ofNat ne_ofNat eq_ofNat hdr_fields)

/-- **`hitC` with the member bounds under the counts' agreement**: `basis_hit_at` reads no member when the block's
count is not `c` (it answers 0 after the header), so a caller need not show that the walk of `c` members stays in
BLOCK for a block of another size. Same cells, result and access facts as `hitC`. -/
def hitW : Contract BasisHitAt.Args :=
  { hitC with
    args := fun x t => t.regs.rdi.toBitVec = x.bb + BitVec.ofNat 64 (8 * x.o) ∧
      t.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * x.b) ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 x.c ∧
      x.o < x.bw.length ∧ (nTot x.bw x.o = x.c → ∀ i, i < x.c → memW x.bw x.o i + 4 ≤ x.bw.length) ∧
      x.bw.length < 2 ^ 60 ∧ (∀ i, i < x.c → x.b + 32 * i + 2 ≤ x.hs.length) ∧ x.hs.length < 2 ^ 60 ∧
      x.c < 2 ^ 32 }

/-- The cut table of `basis_hit_at` under `hitW`: the entry asks `hitW.args`; the loop is `BasisHitAt`'s. -/
def wcuts (x : BasisHitAt.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts BasisHitAt.Cut where
  lab | .entry => "basis_hit_at" | .loop => "basis_hit_at__m"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        BasisHitAt.Untouched t s ∧ hitW.args x s ∧ hitC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => (BasisHitAt.cuts x R ra t).pre .loop
  mem
    | c => (BasisHitAt.cuts x R ra t).mem c
  meas
    | c => (BasisHitAt.cuts x R ra t).meas c

/-- The loop's region under `wcuts`: `BasisHitAt`'s proved regions, run to the end from the loop cut. -/
theorem w_loop {k : Nat} (hk : XInfixAt BasisHitAt.code k) (x : BasisHitAt.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) : (wcuts x R ra t).Region (hitC.Outcome 0 x R ra t) .loop := by
  intro s hpre m hmem
  have h := (BasisHitAt.cuts x R ra t).runs_at
    (fun | .entry => BasisHitAt.r_entry hk x R ra t | .loop => BasisHitAt.r_loop hk x R ra t) .loop
    (s := { s with dmem := m }) hpre hmem
  exact h.mono fun st hst => Or.inl hst

theorem w_entry {k : Nat} (hk : XInfixAt BasisHitAt.code k) (x : BasisHitAt.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) : (wcuts x R ra t).Region (hitC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, hdx, ho, hin, h60, hinH, hH60, hc32⟩, ⟨haccB, haccH⟩, hrS⟩ := hpre
  simp only [hitC] at hmem
  have hrd : X86WP.MemRd (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ hitC.pre x t.noMem ∗ R))
      s.regs.rdi.toBitVec .W64 (x.bw.getD x.o 0#64) :=
    rd_word (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.S + 8192#64) ↦₃₂* x.hs) ∗ R))
      (by simp only [hitC]; xent) hdi ho
  have hra : X86WP.RdOK s.regs.rdi.toBitVec 8 := by
    rw [hdi]; exact haccB.sub _ _ (by lia)
  xrun hk
  ·
    rename_i heq _
    rw [tot_fields, hdx] at heq
    have he := eq_ofNat (by lia) heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), ← nTot_eq] at he
    have hin' := hin he
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, ?_, he, hin', h60, hinH, hH60, hc32, haccB, haccH, hrS⟩, ?_, ?_, ?_, ?_⟩
      · exact hdr_fields _
      · show (0#64 : BitVec 64).toNat ≤ x.c; simp
      · show s.regs.rdi.toBitVec + 8#64 = x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o (0#64 : BitVec 64).toNat)
        rw [hdi, BitVec.add_assoc, show (0#64 : BitVec 64).toNat = 0 from rfl]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [memW, BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · show s.regs.rsi.toBitVec =
          x.S + BitVec.ofNat 64 (8192 + 4 * (x.b + 32 * (0#64 : BitVec 64).toNat))
        rw [hsi, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      · intro j hj; exact absurd hj (by simp)
    · exact hm
    · show x.c - (0#64 : BitVec 64).toNat < 2 ^ 64; lia
  ·
    rename_i hne _
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    rw [tot_fields, hdx] at hne
    have hne' : nTot x.bw x.o ≠ x.c := by
      intro e; apply hne; rw [← nTot_eq, e]
    xend
    rw [hsp] at hm
    refine hit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (0#64 : BitVec 64) = _
    rw [hitM_of_ne hne']; rfl

/-- **`basis_hit_at` meets `hitW`** on every host that holds its code, at every placement `k`. -/
theorem hitW_meets_code {k : Nat} (hk : XInfixAt BasisHitAt.code k) :
    hitW.Meets 0 (Kraken.Labels.label! "basis_hit_at") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (wcuts x R ra t).runs_label
    (fun | .entry => w_entry hk x R ra t | .loop => w_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end HitW

/-! ## The frame -/

section Main

open ConLecheX86.Prove.F9.BasisHitAt (nTot nTot_eq nTot_lt)
open ConLecheX86.Prove.F9.BlkMember (memW nTC rd_word rd_hi ult_ofNat ne_ofNat eq_ofNat hdr_fields)

omit [XHost] in
/-- The top 8 bytes of a stack grant of `n = k + 8` bytes below `r`, read from the bottom. -/
theorem region_peel (r : BitVec 64) (n k : Nat) (hn : n = k + 8) (hlt : n < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 n) n =
      memRegion (r - BitVec.ofNat 64 n) 8 ∗ memRegion (r - BitVec.ofNat 64 k) k := by
  subst hn
  rw [Nat.add_comm k 8, memRegion_split _ 8 k (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The 48 bytes of the frame (four pushes, the pad, a call's return cell) as six words. -/
theorem region48 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 48) 48 =
      memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗
        memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [region_peel r 48 40 rfl (by lia), region_peel r 40 32 rfl (by lia), region_peel r 32 24 rfl (by lia),
    region_peel r 24 16 rfl (by lia), region_peel r 16 8 rfl (by lia)]

omit [XHost] in
/-- The frame given back to the stack area. -/
theorem frame_close (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) {C1 C2 C3 C4 C5 C6 : SepProp}
    (h1 : C1 ⊢ memRegion (r - 8#64) 8) (h2 : C2 ⊢ memRegion (r - 16#64) 8) (h3 : C3 ⊢ memRegion (r - 24#64) 8)
    (h4 : C4 ⊢ memRegion (r - 32#64) 8) (h5 : C5 ⊢ memRegion (r - 40#64) 8) (h6 : C6 ⊢ memRegion (r - 48#64) 8) :
    C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ memRegion lo ((r - 48#64).toNat - lo.toNat) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 48 h, region48, show (BitVec.ofNat 64 48 : BitVec 64) = 48#64 from rfl]
  refine entails_trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono h4
    (sepConj_mono h5 (sepConj_mono_left h6)))))) ?_
  xent

/-! ## The model's reads, as `basis_hit_at` and the walk read them -/

omit [XHost] in
theorem memW_link (ws : List (BitVec 64)) (o : Nat) :
    ∀ i, PinList.memW ws o (nTC ws o) i = memW ws o i
  | 0 => rfl
  | i + 1 => by
    have ih := memW_link ws o i
    simp only [PinList.memW, memW, ih, PinList.hi32, u32At]
    have hb := (ws.getD (memW ws o i + 2) 0#64).isLt
    by_cases hi : i < nTC ws o
    · simp only [hi, ite_true, show ¬ nTC ws o ≤ i by lia, ite_false]
    · simp only [hi, ite_false, show nTC ws o ≤ i by lia, ite_true]
      simp only [Nat.reduceDiv, Nat.add_zero, Nat.reduceMod, Nat.reduceMul]
      lia

omit [XHost] in
theorem hitM_link (ws : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) (r0 c : Nat) :
    PinList.hitM ws o hs r0 c = BasisHitAt.hitM ws o hs (recBase r0) c := by
  unfold PinList.hitM BasisHitAt.hitM
  have e1 : PinList.cntT (PinList.hdrW ws o) + PinList.cntC (PinList.hdrW ws o) = nTC ws o := rfl
  have e2 : nTC ws o + PinList.cntR (PinList.hdrW ws o) = nTot ws o := rfl
  simp only [e1, e2, memW_link]
  congr 1
  congr 1
  funext i
  simp only [PinList.lo32, PinList.sl, u32At, BasisHitAt.nameW, BasisHitAt.pinName, BasisHitAt.recBase_add, Nat.zero_div, Nat.add_zero,
    Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

omit [XHost] in
theorem sw32 (w : BitVec 64) : w.setWidth 32 = BitVec.ofNat 32 (w.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  lia

omit [XHost] in
/-- The walk of `basisNamesM`'s last arm is `NotRes` over the members. -/
theorem walk_link (ws : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) :
    ((List.range (PinList.cntT (PinList.hdrW ws o) + PinList.cntC (PinList.hdrW ws o) +
        PinList.cntR (PinList.hdrW ws o))).all fun i =>
      !PinList.reservedM hs (PinList.lo32 ws (PinList.memW ws o
        (PinList.cntT (PinList.hdrW ws o) + PinList.cntC (PinList.hdrW ws o)) i + 1))) =
    (List.range (nTot ws o)).all fun j =>
      !(hs.take 16).contains ((ws.getD (memW ws o j + 1) 0#64).setWidth 32) := by
  have e1 : PinList.cntT (PinList.hdrW ws o) + PinList.cntC (PinList.hdrW ws o) = nTC ws o := rfl
  have e2 : nTC ws o + PinList.cntR (PinList.hdrW ws o) = nTot ws o := rfl
  simp only [e1, e2, memW_link]
  congr 1
  funext j
  simp only [PinList.reservedM, PinList.lo32, u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero,
    Nat.pow_zero, Nat.div_one]
  rw [sw32]

omit [XHost] in
/-- The header's count is the block's length. -/
theorem nTot_block {ws : List (BitVec 64)} {top o : Nat} {block : List ConLecheX86.Model.CInfoH}
    (hb : BlockAt ws top o block) : nTot ws o = block.length := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, -⟩ := hb
  rw [nTot_eq, hhdr, hlen]
  lia

/-! ## Reads inside a word list, at the current memory -/

theorem rd_q {Q F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : Q ⊢ (a ↦₆₄* ws) ∗ F)
    (hj : j < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) ea .W64 (ws.getD j 0#64) := by
  have := MemRd.of_words64_word (w := .W64) (o := 0) h (by decide) hj
  simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at this
  rw [hea]; exact this

theorem rd_l {Q F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : Q ⊢ (a ↦₆₄* ws) ∗ F)
    (hj : j < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) ea .W32 ((ws.getD j 0#64).setWidth 32) := by
  have := MemRd.of_words64_word (w := .W32) (o := 0) h (by decide) hj
  simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at this
  rw [hea]; exact this

theorem rd_b {Q F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : Q ⊢ (a ↦₆₄* ws) ∗ F)
    (hj : j < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) ea .W8 ((ws.getD j 0#64).setWidth 8) := by
  have := MemRd.of_words64_word (w := .W8) (o := 0) h (by decide) hj
  simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at this
  rw [hea]; exact this

/-- The three reads of a DECL record (kind byte, name half, BLOCK word) as facts of the memory at the current point
of a WP judgement. -/
theorem wpS_rec3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} (h : P ⊢ (a ↦₆₄* ws) ∗ F) {j : Nat}
    (hj : j + 3 < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) ea .W8 ((ws.getD j 0#64).setWidth 8) →
      X86WP.MemRd (SepProp.Satisfies P) (ea + 8#64) .W32 ((ws.getD (j + 1) 0#64).setWidth 32) →
      X86WP.MemRd (SepProp.Satisfies P) (ea + 24#64) .W64 (ws.getD (j + 3) 0#64) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  refine k (rd_b h (by lia) hea) (rd_l h (by lia) ?_) (rd_q h (by lia) ?_) <;>
  · rw [hea]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem rec_addr {rdi db : BitVec 64} {k : Nat} (hdi : rdi = BitVec.ofNat 64 k) (hk : k < 2 ^ 58) :
    db + rdi <<< 5 = db + BitVec.ofNat 64 (8 * (4 * k)) := by
  subst hdi
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  lia

/-! ## The returns -/

omit [XHost] in
/-- The loop frame's cells, from the loop's `rsp` to the entry's (`T = r + 40`). -/
theorem loop_addrs {r T : BitVec 64} (h : T = r + 40#64) :
    r + 40#64 = T ∧ r + 32#64 = T - 8#64 ∧ r + 24#64 = T - 16#64 ∧ r + 16#64 = T - 24#64 ∧
      r + 8#64 = T - 32#64 ∧ r - 8#64 = T - 48#64 ∧ r = T - 40#64 := by
  subst h
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sw3 (v : BitVec 64) : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 v)) = BitVec.setWidth 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

omit [XHost] in
theorem sub8 (T : BitVec 64) : T - 8 = T - 8#64 := rfl

theorem wpS_rdl {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hj : j < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) ea .W32 ((ws.getD j 0#64).setWidth 32) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_l h hj hea)

theorem wpS_rdh {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hj : j < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j) + 4#64)
    (k : X86WP.MemRd (SepProp.Satisfies P) ea .W32 ((ws.getD j 0#64 >>> 32).setWidth 32) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_hi h hea hj)

/-! ## The model, branch by branch -/

omit [XHost] in
theorem bnM_quot {st : Store} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {w0 w1 w3 : BitVec 64}
    (h : w0.toNat % 256 = 5) : PinList.basisNamesM st ws hs w0 w1 w3 = true := by
  unfold PinList.basisNamesM; simp [h]

omit [XHost] in
theorem bnM_ax {st : Store} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {w0 w1 w3 : BitVec 64}
    (h : w0.toNat % 256 = 1) : PinList.basisNamesM st ws hs w0 w1 w3 =
      (w1.toNat % 2 ^ 32 == PinList.sl hs 15 || !PinList.reservedM hs (w1.toNat % 2 ^ 32)) := by
  unfold PinList.basisNamesM; simp [h]

omit [XHost] in
theorem bnM_plain {st : Store} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {w0 w1 w3 : BitVec 64}
    (h : w0.toNat % 256 = 2 ∨ w0.toNat % 256 = 3 ∨ w0.toNat % 256 = 4) :
    PinList.basisNamesM st ws hs w0 w1 w3 = !PinList.reservedM hs (w1.toNat % 2 ^ 32) := by
  unfold PinList.basisNamesM
  rcases h with h | h | h <;> simp [h]

omit [XHost] in
theorem sub_40_8 (T : BitVec 64) : T - 40#64 - 8 = T - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem stk0 {r : BitVec 64} (h : WrOK r 8) : StackAt 0 r :=
  ⟨by simpa using RdOK.of_wr h, by simpa using h⟩

omit [XHost] in
theorem toNat_sub40 {T : BitVec 64} (h : 40 ≤ T.toNat) : (T - 40#64).toNat = T.toNat - 40 := by
  have hT := T.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem nm_eq (w : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 w)) = BitVec.ofNat 32 (w.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem name15 (w : BitVec 64) (hs : List (BitVec 32)) :
    (BitVec.setWidth 32 w == hs.getD 15 0#32) = (w.toNat % 2 ^ 32 == PinList.sl hs 15) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, PinList.sl, ← BitVec.toNat_setWidth]
  exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩

omit [XHost] in
theorem ce_rdi (q : MachineData) (ra : Int64) : (X86WP.Mech.callEntry q ra).regs.rdi = q.regs.rdi := rfl

omit [XHost] in
theorem ac_rax (q q' : MachineData) : (afterCall q q').regs.rax = q'.regs.rax := rfl

omit [XHost] in
theorem xor_res (c : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (if c then (1#64 : BitVec 64) else 0#64) ^^^ 1#32) =
      if !c then 1#64 else 0#64 := by
  cases c <;> decide

omit [XHost] in
theorem hit_of_nz {v : BitVec 64} {b : Bool} (hv : v = if b then 1#64 else 0#64)
    (hz : (BitVec.setWidth 32 v == 0#32) = false) : b = true := by
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hv; subst hv; exact absurd hz (by decide)
  · rfl

omit [XHost] in
theorem nohit_of_z {v : BitVec 64} {b : Bool} (hv : v = if b then 1#64 else 0#64)
    (hz : BitVec.setWidth 32 v = 0#32) : b = false := by
  cases b
  · rfl
  · simp only [ite_true] at hv; subst hv; exact absurd hz (by decide)

theorem wpS_rdq {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hj : j < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) ea .W64 (ws.getD j 0#64) → X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_q h hj hea)

omit [XHost] in
/-- The member count the code stores at `(%rsp)`: the header's three 16-bit counts summed. -/
theorem cnt_val (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16))) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 w)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 32))) =
    BitVec.ofNat 64 (w.toNat % 2 ^ 16 + w.toNat / 2 ^ 16 % 2 ^ 16 + w.toNat / 2 ^ 32 % 2 ^ 16) := by
  have hi : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 32))) =
      BitVec.ofNat 64 (w.toNat / 2 ^ 32 % 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  rw [hdr_fields, hi, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- The IND arm of the model, in `basis_hit_at`'s and the walk's reads. -/
theorem bnM_ind {st : Store} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {w0 w1 w3 : BitVec 64}
    (h : w0.toNat % 256 = 6) : PinList.basisNamesM st ws hs w0 w1 w3 =
      if BasisHitAt.hitM ws w3.toNat hs 128 3 then PinList.pinListM st ws w3.toNat hs 0 3
      else if BasisHitAt.hitM ws w3.toNat hs 224 4 then PinList.pinListM st ws w3.toNat hs 3 4
      else if BasisHitAt.hitM ws w3.toNat hs 352 2 then PinList.pinListM st ws w3.toNat hs 7 2
      else if BasisHitAt.hitM ws w3.toNat hs 416 2 then PinList.pinListM st ws w3.toNat hs 9 2
      else (List.range (nTot ws w3.toNat)).all fun j =>
        !(hs.take 16).contains ((ws.getD (memW ws w3.toNat j + 1) 0#64).setWidth 32) := by
  unfold PinList.basisNamesM
  simp only []
  rw [if_pos h, walk_link, hitM_link ws _ hs 0 3, hitM_link ws _ hs 3 4, hitM_link ws _ hs 7 2,
    hitM_link ws _ hs 9 2]
  rfl

inductive Cut | entry | loop

/-! ## The theorems -/

end Main

end ConLecheX86.Prove.F9.BasisNames
