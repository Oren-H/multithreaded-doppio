import ConLecheX86.F2.Prove.F1.Gap.IdPack
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3BaseB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.PsView (LineAt)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

section
variable {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} {wi : GImg} {w16 w24 w32 : BitVec 64} {j κ : Nat} {aw : Width}
  {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {P : SepProp}

/-- What the frame holds beside the line and the maps: the store, the tables, the reader's cells, the saved words. -/
def FRest (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (wi : GImg) (w16 w24 : BitVec 64) (C32 : SepProp) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ C32 ∗ ((r + 24#64) ↦₆₄ w24) ∗ ((r + 16#64) ↦₆₄ w16) ∗ memRegion r 16 ∗ (W cap pre).ro ∗
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.q.img ∗ V.cells t.regs.r14.toBitVec x.q.vi ∗ (W cap pre).cells t.regs.r14.toBitVec wi.toLImg ∗ R

theorem fmem_rest {r : BitVec 64} : FMem V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 r =
    (memRegion (r - 8) 8 ∗ memRegion (r - 8 - BitVec.ofNat 64 dc) dc ∗ ((x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec wi.ids) ∗
      FRest x R ra t wi w16 w24 (memRegion (r + 32#64) 8) r) := by
  show FMem V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 r = (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗ _)
  unfold FMem FRest PCells qw
  ac_rfl

theorem fmem32_rest {r : BitVec 64} : FMem32 V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 w32 r =
    (memRegion (r - 8) 8 ∗ memRegion (r - 8 - BitVec.ofNat 64 dc) dc ∗ ((x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec wi.ids) ∗
      FRest x R ra t wi w16 w24 ((r + 32#64) ↦₆₄ w32) r) := by
  show FMem32 V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 w32 r = (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗ _)
  unfold FMem32 FRest PCells qw
  ac_rfl

/-- At a give-up the rest is any heap beside the caller's frame. -/
theorem frest_any {C32 : SepProp} {r : BitVec 64} : anyHeap ∗ FRest x R ra t wi w16 w24 C32 r ⊢ anyHeap ∗ R := by
  have e : anyHeap ∗ FRest x R ra t wi w16 w24 C32 r = (anyHeap ∗ (((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ C32 ∗ ((r + 24#64) ↦₆₄ w24) ∗ ((r + 16#64) ↦₆₄ w16) ∗ memRegion r 16 ∗ (W cap pre).ro ∗
      StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.q.img ∗ V.cells t.regs.r14.toBitVec x.q.vi ∗ (W cap pre).cells t.regs.r14.toBitVec wi.toLImg)) ∗ R := by
    unfold FRest; ac_rfl
  rw [e]
  exact sepConj_mono_left (entails_anyHeap _)

/-- The call of an operand, over the rest of the frame. -/
theorem wpS_op_rest (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id")) (hend : EndH R t T) (hE : ∀ a s', Runs a s' T → E a s') (hfr : FRegs V cap pre dc x t s)
    (hz : ZImg V cap pre x t wi) (hj : j ≤ x.L.length) (hnl : 0x0A#8 ∉ x.L.take j) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hdi : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 j)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 κ)
    (htgt : ∀ (P : SepProp) mm, Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "ps_id" : Int64).toBitVec) {C32 : SepProp}
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 dc) dc ∗ ((x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec wi.ids) ∗
      FRest x R ra t wi w16 w24 C32 s.regs.rsp.toBitVec)
    (hret : ∀ (s1 : MachineData) (n v : Nat), NumAt x.L j n v → s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (j + n) →
      Stands (renAt wi.ids.m κ) (renAt wi.ids.r κ) v s1.regs.rax.toBitVec.toNat →
      wpS rest Q E (afterCall s s1) (Satisfies (memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 dc) dc ∗
        ((x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec wi.ids) ∗ FRest x R ra t wi w16 w24 C32 s.regs.rsp.toBitVec))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  refine wpS_callHe (x := (⟨x.p, x.q.img, wi.ids, x.base, x.L, j, κ⟩ : IdPA)) (F := FRest x R ra t wi w16 w24 C32 s.regs.rsp.toBitVec) (htgt _) hid (by omega) ?_ hal hdf
    ⟨hdi, hLA, hnl, hj, h1, h3, hsi, hz.1.1, ?_⟩ ?_ ?_ ⟨hrL, ?_, hz.2.1.2.2.1⟩ (stk_call_r3 hsp hstk hdc)
  · show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 dc) dc ∗ ((x.base ↦ᵣ x.L) ∗ IdCells s.regs.r14.toBitVec wi.ids) ∗ _
    rw [h14']; exact hmem
  · rw [hz.2.2.2.1.cs]; exact hz.2.2.2.2
  · intro s1 ⟨n, v, hr, hst⟩
    have h := hret s1 n v hr.num hr.rdx hst
    show wpS rest Q E (afterCall s s1) (Satisfies (memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 dc) dc ∗
      ((x.base ↦ᵣ x.L) ∗ IdCells s.regs.r14.toBitVec wi.ids) ∗ _))
    rw [h14']; exact h
  · intro ra' a' s' he hm'
    exact hE _ _ (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans he h14 h15 hkept) (Satisfies.mono frest_any hm'))
  · show WrOK s.regs.r14.toBitVec 4096
    rw [h14']; exact hz.2.1.1.1

/-- **An operand**, the frame folded. -/
theorem wpS_op (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id")) (hend : EndH R t T) (hE : ∀ a s', Runs a s' T → E a s') (hfr : FRegs V cap pre dc x t s)
    (hz : ZImg V cap pre x t wi) (hj : j ≤ x.L.length) (hnl : 0x0A#8 ∉ x.L.take j) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hdi : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 j)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 κ)
    (htgt : ∀ (P : SepProp) mm, Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "ps_id" : Int64).toBitVec)
    (hmem : P ⊢ FMem V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 s.regs.rsp.toBitVec)
    (hret : ∀ (s1 : MachineData) (n v : Nat), NumAt x.L j n v → s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (j + n) →
      Stands (renAt wi.ids.m κ) (renAt wi.ids.r κ) v s1.regs.rax.toBitVec.toNat →
      wpS rest Q E (afterCall s s1) (Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 s.regs.rsp.toBitVec))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  rw [fmem_rest] at hmem hret
  exact wpS_op_rest hid hend hE hfr hz hj hnl h1 h3 hdi hsi htgt hmem hret

/-- **An operand**, the frame folded, the fuel word at slot 32. -/
theorem wpS_op32 (hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id")) (hend : EndH R t T) (hE : ∀ a s', Runs a s' T → E a s') (hfr : FRegs V cap pre dc x t s)
    (hz : ZImg V cap pre x t wi) (hj : j ≤ x.L.length) (hnl : 0x0A#8 ∉ x.L.take j) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hdi : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 j)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 κ)
    (htgt : ∀ (P : SepProp) mm, Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "ps_id" : Int64).toBitVec)
    (hmem : P ⊢ FMem32 V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 w32 s.regs.rsp.toBitVec)
    (hret : ∀ (s1 : MachineData) (n v : Nat), NumAt x.L j n v → s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (j + n) →
      Stands (renAt wi.ids.m κ) (renAt wi.ids.r κ) v s1.regs.rax.toBitVec.toNat →
      wpS rest Q E (afterCall s s1) (Satisfies (FMem32 V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 w32 s.regs.rsp.toBitVec))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  rw [fmem32_rest] at hmem hret
  exact wpS_op_rest hid hend hE hfr hz hj hnl h1 h3 hdi hsi htgt hmem hret

/-- The access facts are of the places alone. -/
theorem IdAcc.same {a b : GIds} (h : IdAcc a) (hs : IdSame a b) : IdAcc b := hs.acc h

/-- **The image facts behind the reading of the line's own number.** -/
theorem ZImg.own (hz : ZImg V cap pre x t wi) {i : GIds} (hs : IdSame wi.ids i) (hI : ImgOK x.p x.q.img i) : ZImg V cap pre x t ⟨wi.toLImg, i⟩ :=
  ⟨⟨hI, hz.1.2⟩, ⟨hz.2.1.1, hz.2.1.2.1, hz.2.1.2.2.1.same hs, hz.2.1.2.2.2⟩, hz.2.2.1, hz.2.2.2.1.trans hs, hz.2.2.2.2⟩

/-- **The line's own number**, the frame folded. -/
theorem wpS_own (hid : psIdOwnC.Meets dc (Kraken.Labels.label! "ps_id")) (hend : EndH R t T) (hE : ∀ a s', Runs a s' T → E a s') (hfr : FRegs V cap pre dc x t s)
    (hz : ZImg V cap pre x t wi) (hj : j ≤ x.L.length) (hnl : 0x0A#8 ∉ x.L.take j) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hdi : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 j)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (κ + 256))
    (htgt : ∀ (P : SepProp) mm, Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "ps_id" : Int64).toBitVec)
    (hmem : P ⊢ FMem V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 s.regs.rsp.toBitVec)
    (hret : ∀ (s1 : MachineData) (n v : Nat) (i : GIds), NumAt x.L j n v → s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (j + n) → IdSame wi.ids i →
      ZImg V cap pre x t ⟨wi.toLImg, i⟩ → (Own (farAt i.fs κ) v s1.regs.rax.toBitVec.toNat ∨ i.cap ≤ s1.regs.rax.toBitVec.toNat) →
      wpS rest Q E (afterCall s s1) (Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x ⟨wi.toLImg, i⟩) w16 w24 s.regs.rsp.toBitVec))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  rw [fmem_rest] at hmem
  have ha := hz.2.1.2.2.1
  refine wpS_callHe (x := (⟨x.p, x.q.img, wi.ids, x.base, x.L, j, κ⟩ : IdPA)) (F := FRest x R ra t wi w16 w24 (memRegion (s.regs.rsp.toBitVec + 32#64) 8) s.regs.rsp.toBitVec) (htgt _) hid
    (by omega) ?_ hal hdf ⟨hdi, hLA, hnl, hj, h1, h3, hsi, hz.1.1, ?_⟩ ?_ ?_ ⟨hrL, ?_, ha⟩ (stk_call_r3 hsp hstk hdc)
  · show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 dc) dc ∗ ((x.base ↦ᵣ x.L) ∗ IdCells s.regs.r14.toBitVec wi.ids) ∗ _
    rw [h14']; exact hmem
  · rw [hz.2.2.2.1.cs]; exact hz.2.2.2.2
  · intro s1 ⟨n, hr⟩
    show wpS rest Q E (afterCall s s1) (Satisfies (memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 dc) dc ∗ (∃∗ ids' : GIds,
      ⌜IdSame wi.ids ids' ∧ ImgOK x.p x.q.img ids' ∧ (Own (farAt ids'.fs κ) (numOf (x.L.drop j)) s1.regs.rax.toBitVec.toNat ∨ ids'.cap ≤ s1.regs.rax.toBitVec.toNat)⌝ ∗
        ((x.base ↦ᵣ x.L) ∗ IdCells s.regs.r14.toBitVec ids')) ∗ _))
    rw [h14']
    simp only [sepExists_sepConj, sepConj_sepExists]
    refine wpS_ex_r3 fun i => ?_
    intro m hm
    have hm1 : m ⊨ ⌜IdSame wi.ids i ∧ ImgOK x.p x.q.img i ∧ (Own (farAt i.fs κ) (numOf (x.L.drop j)) s1.regs.rax.toBitVec.toNat ∨ i.cap ≤ s1.regs.rax.toBitVec.toNat)⌝ ∗
        (memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 dc) dc ∗ ((x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec i) ∗
          FRest x R ra t wi w16 w24 (memRegion (s.regs.rsp.toBitVec + 32#64) 8) s.regs.rsp.toBitVec) :=
      Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
    rw [pure_sepConj] at hm1
    obtain ⟨hh, ⟨⟨a1, a2, a3⟩, hh1⟩, hh2⟩ := hm1
    have h := hret s1 n _ i hr.num hr.rdx a1 (hz.own a1 a2) a3
    rw [fmem_rest] at h
    exact h m ⟨hh, hh1, hh2⟩
  · intro ra' a' s' he hm'
    exact hE _ _ (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans he h14 h15 hkept) (Satisfies.mono frest_any hm'))
  · show WrOK s.regs.r14.toBitVec 4096
    rw [h14']; exact hz.2.1.1.1

end

end ConLecheX86.F2.Prove.F1.Gap.PgL
