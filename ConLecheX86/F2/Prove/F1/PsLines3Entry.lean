import ConLecheX86.F2.Prove.F1.PsLines2Entry
import ConLecheX86.F2.Prove.F1.PsLines3Cuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- The loop's words before the entry: 152 bytes of anything. -/
theorem lpRaw_split (S : BitVec 64) : memRegion (S + 2425088#64) 152 = (memRegion (S + 2425088#64) 4 ∗ memRegion (S + 2425092#64) 4 ∗ memRegion (S + 2425096#64) 8 ∗ memRegion (S + 2425104#64) 8 ∗ memRegion (S + 2425112#64) 8 ∗ memRegion (S + 2425120#64) 8 ∗ memRegion (S + 2425128#64) 8 ∗ memRegion (S + 2425136#64) 8 ∗ memRegion (S + 2425144#64) 8 ∗ memRegion (S + 2425152#64) 8 ∗ memRegion (S + 2425160#64) 8 ∗ memRegion (S + 2425168#64) 8 ∗ memRegion (S + 2425176#64) 8 ∗ memRegion (S + 2425184#64) 8 ∗ memRegion (S + 2425192#64) 8 ∗ memRegion (S + 2425200#64) 8 ∗ memRegion (S + 2425208#64) 8 ∗ memRegion (S + 2425216#64) 8 ∗ memRegion (S + 2425224#64) 8 ∗ memRegion (S + 2425232#64) 8) := by
  have h (a : BitVec 64) (i j n : Nat) (hn : n = i + j) (hj : n ≤ 1000) : memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
    subst hn; exact memRegion_split a i j (by omega)
  rw [h _ 4 148 152 rfl (by decide), h _ 4 144 148 rfl (by decide), h _ 8 136 144 rfl (by decide), h _ 8 128 136 rfl (by decide), h _ 8 120 128 rfl (by decide), h _ 8 112 120 rfl (by decide), h _ 8 104 112 rfl (by decide), h _ 8 96 104 rfl (by decide), h _ 8 88 96 rfl (by decide), h _ 8 80 88 rfl (by decide), h _ 8 72 80 rfl (by decide), h _ 8 64 72 rfl (by decide), h _ 8 56 64 rfl (by decide), h _ 8 48 56 rfl (by decide), h _ 8 40 48 rfl (by decide), h _ 8 32 40 rfl (by decide), h _ 8 24 32 rfl (by decide), h _ 8 16 24 rfl (by decide), h _ 8 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc]
  rfl

theorem wpS_open8 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (a : BitVec 64) (F : SepProp) (hP : P ⊢ memRegion a 8 ∗ F)
    (h : ∀ v : BitVec 64, wpS p Q E s (Satisfies ((a ↦₆₄ v) ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [memRegion_eight, sepExists_sepConj] at h1
  obtain ⟨h1, ⟨v, hv⟩, h2⟩ := h1
  exact h v m ⟨h1, hv, h2⟩

inductive ENCut where
  | entry

/-- The entry's cut: what the contract gives, and beside the reader's memory the 152 bytes of the loop's words. -/
def encuts (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ENCut where
  lab
    | .entry => "ps_lines"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).args x s ∧
        (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).acc x s ∧
        StackAt (dc + 80) s.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗
          ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).pre x t.noMem ∗ (memRegion (t.regs.r14.toBitVec + 2425088#64) 152 ∗ R)))
  meas
    | .entry => fun _ => 1

/-- The loop's words as the entry leaves them. -/
theorem lp_entry (S : BitVec 64) (v : BitVec 64) : LpWords S 99#32 v = (((S + 2425088#64) ↦₃₂ 99#32) ∗ memRegion (S + 2425092#64) 4 ∗
    ((S + 2425120#64) ↦₆₄ v) ∗ ((S + 2425096#64) ↦₆₄ 72057594037927936#64) ∗ ((S + 2425104#64) ↦₆₄ 4179340454199820288#64) ∗ ((S + 2425112#64) ↦₆₄ 17726449608306982912#64) ∗ ((S + 2425128#64) ↦₆₄ 8536140394893047414#64) ∗ ((S + 2425136#64) ↦₆₄ 9259542123273814144#64) ∗ ((S + 2425144#64) ↦₆₄ 71777214294589695#64) ∗ ((S + 2425152#64) ↦₆₄ 281470681808895#64) ∗ ((S + 2425160#64) ↦₆₄ 42949672960001#64) ∗ ((S + 2425168#64) ↦₆₄ 2481606957173770877#64) ∗ ((S + 2425176#64) ↦₆₄ 4189024344361564986#64) ∗ ((S + 2425184#64) ↦₆₄ 3472339232258138668#64) ∗ ((S + 2425192#64) ↦₆₄ 3472328338946549282#64) ∗ ((S + 2425200#64) ↦₆₄ 3472328296394550886#64) ∗ ((S + 2425208#64) ↦₆₄ 3472328296228332142#64) ∗ ((S + 2425216#64) ↦₆₄ 3472328296227682850#64) ∗ ((S + 2425224#64) ↦₆₄ 3472328296227680314#64) ∗ ((S + 2425232#64) ↦₆₄ 3472328296227680304#64)) := by
  unfold LpWords
  rw [show [tailW 2, tailW 3, tailW 4, tailW 5, tailW 6, tailW 7, tailW 8] = [3472339232258138668#64, 3472328338946549282#64, 3472328296394550886#64, 3472328296228332142#64, 3472328296227682850#64, 3472328296227680314#64, 3472328296227680304#64] by decide]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  ac_rfl

/-- An access inside the loop's words, from the access to all of them. -/
theorem lp_wr {S : BitVec 64} (h : WrOK (S + 2425088#64) 152) (o n : Nat) (h1 : 2425088 ≤ o) (h2 : o + n ≤ 2425240) :
    WrOK (S + BitVec.ofNat 64 o) n := by
  refine h.within ?_
  rw [show S + BitVec.ofNat 64 o - (S + 2425088#64) = BitVec.ofNat 64 (o - 2425088) by bv_omega, BitVec.toNat_ofNat]
  omega

theorem lp_inv0 (S : BitVec 64) (v : BitVec 64) : LpWords S 99#32 v ⊢ LpInv S := by
  refine entails_trans ?_ (sepExists_intro (P := fun w => ∃∗ v : BitVec 64, ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧
    w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v) 99#32)
  refine entails_trans ?_ (sepExists_intro (P := fun v => ⌜(99#32 : BitVec 32) = 99#32 ∨ ∃ m : Nat, 6 ≤ m ∧ m ≤ 8 ∧
    (99#32 : BitVec 32) = BitVec.ofInt 32 ((m : Int) - 8) ∧ v = tailW m⌝ ∗ LpWords S 99#32 v) v)
  exact pure_intro (Or.inl rfl)

theorem lp_mem0 {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {m : DataMem} {v : BitVec 64}
    (hm : m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec 99#32 v ∗ R) ra t q g r) : m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g r := by
  simp only [LoopMem, ← sepConj_assoc] at hm ⊢
  exact Satisfies.mono (sepConj_mono_left (sepConj_mono_right (lp_inv0 _ v))) hm

/-- A run from `ps_lines__next` before line `j` reaches `T`. -/
def NextH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (s : MachineData), LoopRegs LG room dc x t j p q g s → LoopCnt x j q g →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__next") s T

set_option maxHeartbeats 4000000 in
/-- The block's run: every store at its cell, the rest in a frame. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hPart14 : WrOK (t.regs.r14.toBitVec + 2425088#64) 152)
    {T : MachineState → Prop} (hnext : NextH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t 0 x.p x.q T) :
    (encuts room dc x R ra t).Region (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hLA, hok⟩, ⟨hrL, hrN, hacc⟩, ⟨hsr, hsw⟩, hdc⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hwT : RdTabAcc s.regs.r14.toBitVec := hacc.2.2.2.2
  have w1 : WrOK (s.regs.r14.toBitVec + 2097152#64) 8 := rdTab_wr hwT 2097152 8 (by decide) (by decide)
  have w2 : WrOK (s.regs.r14.toBitVec + 2162688#64) 8 := rdTab_wr hwT 2162688 8 (by decide) (by decide)
  have w3 : WrOK (s.regs.r14.toBitVec + 2359296#64) 8 := rdTab_wr hwT 2359296 8 (by decide) (by decide)
  have w4 : WrOK (s.regs.r14.toBitVec + 2424832#64) 8 := rdTab_wr hwT 2424832 8 (by decide) (by decide)
  have w5 : WrOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_wr hwT 2424840 8 (by decide) (by decide)
  have w6 : WrOK (s.regs.r14.toBitVec + 2424848#64) 4 := rdTab_wr hwT 2424848 4 (by decide) (by decide)
  have w7 : WrOK (s.regs.r14.toBitVec + 2424888#64) 8 := rdTab_wr hwT 2424888 8 (by decide) (by decide)
  have hW14' : WrOK (s.regs.r14.toBitVec + 2425088#64) 152 := by rw [h14]; exact hPart14
  have u88 : WrOK (s.regs.r14.toBitVec + 2425088#64) 4 := lp_wr hW14' 2425088 4 (by decide) (by decide)
  have u96 : WrOK (s.regs.r14.toBitVec + 2425096#64) 8 := lp_wr hW14' 2425096 8 (by decide) (by decide)
  have u104 : WrOK (s.regs.r14.toBitVec + 2425104#64) 8 := lp_wr hW14' 2425104 8 (by decide) (by decide)
  have u112 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hW14' 2425112 8 (by decide) (by decide)
  have u128 : WrOK (s.regs.r14.toBitVec + 2425128#64) 8 := lp_wr hW14' 2425128 8 (by decide) (by decide)
  have u136 : WrOK (s.regs.r14.toBitVec + 2425136#64) 8 := lp_wr hW14' 2425136 8 (by decide) (by decide)
  have u144 : WrOK (s.regs.r14.toBitVec + 2425144#64) 8 := lp_wr hW14' 2425144 8 (by decide) (by decide)
  have u152 : WrOK (s.regs.r14.toBitVec + 2425152#64) 8 := lp_wr hW14' 2425152 8 (by decide) (by decide)
  have u160 : WrOK (s.regs.r14.toBitVec + 2425160#64) 8 := lp_wr hW14' 2425160 8 (by decide) (by decide)
  have u168 : WrOK (s.regs.r14.toBitVec + 2425168#64) 8 := lp_wr hW14' 2425168 8 (by decide) (by decide)
  have u176 : WrOK (s.regs.r14.toBitVec + 2425176#64) 8 := lp_wr hW14' 2425176 8 (by decide) (by decide)
  have u184 : WrOK (s.regs.r14.toBitVec + 2425184#64) 8 := lp_wr hW14' 2425184 8 (by decide) (by decide)
  have u192 : WrOK (s.regs.r14.toBitVec + 2425192#64) 8 := lp_wr hW14' 2425192 8 (by decide) (by decide)
  have u200 : WrOK (s.regs.r14.toBitVec + 2425200#64) 8 := lp_wr hW14' 2425200 8 (by decide) (by decide)
  have u208 : WrOK (s.regs.r14.toBitVec + 2425208#64) 8 := lp_wr hW14' 2425208 8 (by decide) (by decide)
  have u216 : WrOK (s.regs.r14.toBitVec + 2425216#64) 8 := lp_wr hW14' 2425216 8 (by decide) (by decide)
  have u224 : WrOK (s.regs.r14.toBitVec + 2425224#64) 8 := lp_wr hW14' 2425224 8 (by decide) (by decide)
  have u232 : WrOK (s.regs.r14.toBitVec + 2425232#64) 8 := lp_wr hW14' 2425232 8 (by decide) (by decide)
  clear hW14' hPart14
  refine wpS_rdTab s.regs.r14.toBitVec ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗ (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW x.q) ∗ (memRegion (s.regs.r14.toBitVec + 2425088#64) 152 ∗ R)) ?_ ?_
  · simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, MachineData.noMem]
    rw [PCells_withTab, ← h14, ← h15]
    show _ ∗ _ ∗ ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ _) ∗ (_ ∗ R) ⊢ _
    xent
  intro z1 z2 vn vm vl w v hz1 hz2 l1 l2 l3
  rw [grant_entry2 _ _ (by omega), lpRaw_split]
  generalize hF : RdK s.regs.r14.toBitVec z1 z2 vn vm vl w v = K
  refine wpS_open8 (s.regs.r14.toBitVec + 2425120#64) (RdW s.regs.r14.toBitVec ∗ K ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 52#64) 4 ∗
    memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 dc) dc) ∗
    (memRegion (s.regs.r14.toBitVec + 2425088#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425092#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425096#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425104#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425112#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425128#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425136#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425144#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425152#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425160#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425168#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425176#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425184#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425192#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425200#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425208#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425216#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425224#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425232#64) 8) ∗
    ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCells V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW x.q) ∗ R)) (by xent) ?_
  intro v0
  generalize hG : ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W s.regs.r15.toBitVec s.regs.r14.toBitVec (toW x.q) ∗ R) = G
  generalize hJ : memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 dc) dc = J
  refine wpS_open4 (s.regs.rsp.toBitVec - 52#64) (RdW s.regs.r14.toBitVec ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 56#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ ((s.regs.r14.toBitVec + 2425120#64) ↦₆₄ v0) ∗ memRegion (s.regs.r14.toBitVec + 2425088#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425092#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425096#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425104#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425112#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425128#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425136#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425144#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425152#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425160#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425168#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425176#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425184#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425192#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425200#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425208#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425216#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425224#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425232#64) 8 ∗ (K ∗ J ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ G)) (by xent) ?_
  intro w20
  unfold RdW
  generalize hH : (K ∗ J ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ G) = H
  clear hmem hwT
  have hR : ∀ (s' : MachineData) (lim : BitVec 64), (lim = 0#64 ∨ lim = 8#64) →
      s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
      Kept t s' → s'.regs.rbx = s.regs.rdi → s'.regs.rbp.toBitVec = ieW 255#8 → s'.regs.r12.toBitVec = 0#64 → s'.regs.r13.toBitVec = 0#64 →
      LoopRegs LG room dc x t 0 x.p x.q (gFresh vn vm vl w20 w v lim) s' := by
    intro s' lim hl e1 e2 e3 e4 e5 e6 e7 e8 e9
    refine ⟨⟨by rw [e1, ← hsp]; bv_omega, by rw [e1]; bv_omega, e2.trans h14, e3.trans h15, e4, e5, e7, Nat.zero_le _, rfl, hok,
      by rw [← h14, ← h15]; exact hacc, Grow2.refl _, (withTab W).keep_refl _, ConLecheX86.Prove.Twin.IdKeep.refl' _, hLA, hrL, hrN,
      by rw [← hsp]; exact ⟨hsr, hsw⟩, hdc, gFresh_ok _ _ l1 l2 l3 _ _ _ hl⟩, ?_, ?_, ?_⟩
    · rw [e6, hdi, off_zero]; simp
    · intro h; exact absurd e8 h
    · rw [e8, e9]; exact PredSt.reset _
  have hM : ∀ (m' : DataMem) (lim : BitVec 64), (m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ 18446526518288327212#64) ∗
      ((s.regs.rsp.toBitVec - 64#64) ↦₆₄ 18391049847271730301#64) ∗ ((s.regs.rsp.toBitVec - 56#64) ↦₃₂ 0#32) ∗
      ((s.regs.rsp.toBitVec - 52#64) ↦₃₂ w20) ∗ ((s.regs.rsp.toBitVec - 48#64) ↦₆₄ 0#64) ∗
      ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ J ∗ G ∗
      (((s.regs.r14.toBitVec + 2425088#64) ↦₃₂ 99#32) ∗ memRegion (s.regs.r14.toBitVec + 2425092#64) 4 ∗ ((s.regs.r14.toBitVec + 2425120#64) ↦₆₄ v0) ∗ ((s.regs.r14.toBitVec + 2425096#64) ↦₆₄ 72057594037927936#64) ∗ ((s.regs.r14.toBitVec + 2425104#64) ↦₆₄ 4179340454199820288#64) ∗ ((s.regs.r14.toBitVec + 2425112#64) ↦₆₄ 17726449608306982912#64) ∗ ((s.regs.r14.toBitVec + 2425128#64) ↦₆₄ 8536140394893047414#64) ∗ ((s.regs.r14.toBitVec + 2425136#64) ↦₆₄ 9259542123273814144#64) ∗ ((s.regs.r14.toBitVec + 2425144#64) ↦₆₄ 71777214294589695#64) ∗ ((s.regs.r14.toBitVec + 2425152#64) ↦₆₄ 281470681808895#64) ∗ ((s.regs.r14.toBitVec + 2425160#64) ↦₆₄ 42949672960001#64) ∗ ((s.regs.r14.toBitVec + 2425168#64) ↦₆₄ 2481606957173770877#64) ∗ ((s.regs.r14.toBitVec + 2425176#64) ↦₆₄ 4189024344361564986#64) ∗ ((s.regs.r14.toBitVec + 2425184#64) ↦₆₄ 3472339232258138668#64) ∗ ((s.regs.r14.toBitVec + 2425192#64) ↦₆₄ 3472328338946549282#64) ∗ ((s.regs.r14.toBitVec + 2425200#64) ↦₆₄ 3472328296394550886#64) ∗ ((s.regs.r14.toBitVec + 2425208#64) ↦₆₄ 3472328296228332142#64) ∗ ((s.regs.r14.toBitVec + 2425216#64) ↦₆₄ 3472328296227682850#64) ∗ ((s.regs.r14.toBitVec + 2425224#64) ↦₆₄ 3472328296227680314#64) ∗ ((s.regs.r14.toBitVec + 2425232#64) ↦₆₄ 3472328296227680304#64)) ∗
      ((s.regs.r14.toBitVec + 2097152#64) ↦₆₄ 1#64) ∗ ((s.regs.r14.toBitVec + 2162688#64) ↦₆₄ 1#64) ∗
      ((s.regs.r14.toBitVec + 2359296#64) ↦₆₄ 1#64) ∗
      ((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
      ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ ((s.regs.r14.toBitVec + 2424888#64) ↦₆₄ lim) ∗ K) →
      m' ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t x.q (gFresh vn vm vl w20 w v lim) (s.regs.rsp.toBitVec - 72#64) := by
    intro m' lim hm
    refine lp_mem0 (v := v0) ?_
    rw [loopMem_entry, ← h14, ← h15, lp_entry, fresh_cells _ hz1 hz2, hJ, hF, ← hbx, ← hbp, ← h12, ← h13, ← hsi,
      show (gFresh vn vm vl w20 w v lim).fn = 18446526518288327212#64 by show fnW _ _ = _; decide,
      show (gFresh vn vm vl w20 w v lim).ie = 18391049847271730301#64 by show ieW _ = _; decide]
    subst hG
    refine Satisfies.mono ?_ hm
    show _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ↦₃₂ 0#32) ∗ (_ ↦₃₂ w20) ∗ (_ ↦₆₄ 0#64) ∗ _
    xent
  subst hH
  xrun hk stops ["ps_lines__next"]
  · refine exit_end fun m hm => hnext (gFresh vn vm vl w20 w v 0#64) _ ?_ (CntOK.zero ..) ?_
    · exact hR _ 0#64 (Or.inl rfl) rfl rfl rfl hdf hkept rfl (show (18391049847271730301#64 : BitVec 64) = ieW 255#8 by decide) rfl rfl
    · exact hM _ _ (by xsep hm)
  · refine exit_end fun m hm => hnext (gFresh vn vm vl w20 w v 8#64) _ ?_ (CntOK.zero ..) ?_
    · exact hR _ 8#64 (Or.inr rfl) rfl rfl rfl hdf hkept rfl (show (18391049847271730301#64 : BitVec 64) = ieW 255#8 by decide) rfl rfl
    · exact hM _ _ (by xsep hm)

end ConLecheX86.F2.Prove.F1.PsLines2
