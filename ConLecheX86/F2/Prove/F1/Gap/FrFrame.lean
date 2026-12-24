import ConLecheX86.F2.Prove.F1.Gap.FarArea
import ConLecheX86.F2.Prove.F1.FrParseHeadC16
import ConLecheX86.F2.Prove.F1.FrParseCopyC16
import ConLecheX86.F2.Prove.F1.FrParseCallsC16
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.Hand.Prove.F1.FrParseCode
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F1.PsLinesFast

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open ConLecheX86.Prove.F1.FrParseC16
open_if_ns ConLecheX86.F2.Prove.F1.FrParseC16
open ConLecheX86.F2.Prove.Twin

open ConLecheX86.Model.Renum
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR streamR_cons linesR_append)

namespace ConLecheX86.F2.Prove.F1.Gap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The parse state at a stream's start. -/
def Start (x : FrArgsG V W) : Prop := GapOK x.a.p x.m x.a.q.img x.a.q.ids false ∧ V.ok x.a.p.st x.a.q.img x.a.q.vi ∧ W.ok x.a.p x.a.q.wi

/-- The list and the area's rest behind it. -/
structure ListS where
  F : FarImg
  rest : List (BitVec 64)

/-- **The list as the head leaves it.** -/
structure ListAt (x : FrArgsG V W) (L : ListS) (e : Nat) : Prop where
  le : e ≤ 28
  size : 10 ≤ e ∨ e = 0
  free : AreaFree x.ws
  acc : WrOK x.far (8 * x.ws.length)
  fits : 2 * 2 ^ e ≤ x.ws.length
  ws : L.F.ws = x.ws.take (2 * 2 ^ e)
  rest : L.rest = x.ws.drop (2 * 2 ^ e)
  base : L.F.base = x.far
  mask : L.F.mask = BitVec.ofNat 64 (2 ^ e - 1)
  room : L.F.room = BitVec.ofNat 64 (2 ^ e) - BitVec.ofNat 64 (2 ^ e - 1) >>> 3
  cN : L.F.cN = 0#64
  cL : L.F.cL = 0#64
  cE : L.F.cE = 0#64

theorem ListAt.len {x : FrArgsG V W} {L : ListS} {e : Nat} (h : ListAt x L e) : L.F.ws.length = 2 * 2 ^ e := by
  rw [h.ws, List.length_take]; exact Nat.min_eq_left h.fits

/-- The word `S_SMALL`, the list's cells, the area's rest. -/
def ListPart (x : FrArgsG V W) (S : BitVec 64) (L : ListS) : SepProp :=
  ((S + 2184#64) ↦₆₄ x.sm) ∗ FarCells S L.F ∗ ((x.far + BitVec.ofNat 64 (8 * L.F.ws.length)) ↦₆₄* L.rest)

/-- The word `S_SMALL` and the whole area. -/
def AreaPart (x : FrArgsG V W) (S : BitVec 64) (c : BitVec 64 × BitVec 64 × BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 2184#64) ↦₆₄ x.sm) ∗ AreaCells S x.far c ws

/-- The registers and facts at every cut after the prologue's test (`n > 0`), for the entry state `t`: the frame
(`rsp` 40 below the entry's; r14, r15, DF, the machine constants kept), `rbx` = p, `rbp` = p + n, the arguments' and
access facts, the stack room for the calls. -/
def FrRegsG (dc : Nat) (x : FrArgsG V W) (t : MachineData) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = x.a.base ∧ s.regs.rbp.toBitVec = x.a.base + BitVec.ofNat 64 x.a.B.length ∧
  0 < x.a.B.length ∧ x.a.B.length < 2 ^ 64 ∧ Start x ∧
  RdOK x.a.base x.a.B.length ∧ RdOK (t.regs.r14.toBitVec + 744#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 2168#64) 8 ∧
  RdOK x.a.tb x.a.pb ∧ WrOK x.a.tb x.a.pb ∧
  RdOK PfNat.nilAddr 16 ∧ (PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.a.q ∧ ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec) ∧
  StackAt (dc + 48) t.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64

/-- The memory at every cut after the prologue, relative to the cut's `rsp` `r`: the return cell, the four saved
words, the 8 bytes of padding, the call's return slot and the callee's grant `dc`, the stream's lend, the words
`S_TAIL_BASE` and `S_PBUF_BYTES`, TAIL as `TL`, the 16 nil bytes, the text's read-only data, the parse state's cells (image `q`), the
caller's frame `R`. -/
def FrMemG (dc : Nat) (x : FrArgsG V W) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp) (q : PImg V W) (b : Bool)
    (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗
    ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ TL ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
    PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec q b) ∗ R)

theorem frmem_tl_fhG (dc : Nat) (x : FrArgsG V W) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp)
    (q : PImg V W) (b : Bool) (r : BitVec 64) :
    FrMemG dc x R ra t TL q b r = TL ∗ FrMemG dc x R ra t emp q b r := by
  simp only [FrMemG, emp_sepConj]
  simp only [sepConj_assoc, sepConj_left_comm _ TL]

theorem wr_tl_fcG {dc : Nat} {x : FrArgsG V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W} {b : Bool}
    {r : BitVec 64} {T : List (BitVec 8)} {a : BitVec 64} {off : Nat} (v : BitVec 8)
    (ha : a = x.a.tb + BitVec.ofNat 64 off) (hoff : off + 1 ≤ T.length) :
    X86WP.MemWr (Satisfies (FrMemG dc x R ra t (x.a.tb ↦ₛ T) q b r)) a .W8 v
      (Satisfies (FrMemG dc x R ra t (x.a.tb ↦ₛ replaceWindow T off 1 (bytesW .W8 v)) q b r)) := by
  subst ha
  have hw := MemWr.of_bytes_at (P := FrMemG dc x R ra t (x.a.tb ↦ₛ T) q b r) (a := x.a.tb) (bs := T) (off := off)
    (w := .W8) (v := v)
    (F := ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
      memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
      (((x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗
        ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
        PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec q b) ∗ R))
    (by simp only [FrMemG]; xent) (by simpa using hoff)
  intro m hm
  obtain ⟨h1, h2⟩ := hw m hm
  exact ⟨h1, Satisfies.mono (by simp only [FrMemG]; xent) h2⟩

/-- `FrMem` is monotone in TAIL's assertion. -/
theorem FrMem_mono_fkG {dc : Nat} {x : FrArgsG V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W} {b : Bool}
    {r : BitVec 64} {TL TL' : SepProp} (h : TL ⊢ TL') :
    FrMemG dc x R ra t TL q b r ⊢ FrMemG dc x R ra t TL' q b r := by
  simp only [FrMemG]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h))))))))))))

/-- A return of `fr_parse`: what the contract's outcome asks, from the memory at the cut's `rsp` `r`. -/
theorem fr_ret_fhG {room : Room} {dc : Nat} (hdc : dc + 56 < 2 ^ 64) {x : FrArgsG V W} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} (p' : PState) (m' r' : RenMap) (q' : PImg V W) (b' : Bool) (c' : BitVec 64 × BitVec 64 × BitVec 64) (ws' : List (BitVec 64))
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : streamR (applyLineMF2 room) (x.a.p, x.m) (splitLines (bytesU x.a.B)) = .ok (p', m') ∧
      (GapOK p' r' q'.img q'.ids b' ∧ V.ok p'.st q'.img q'.vi ∧ W.ok p' q'.wi) ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.a.q.img q'.img ∧ W.keep x.a.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeepW x.a.q.ids q'.ids ∧
      ws'.length = x.ws.length ∧ (b' = false → m' = r' ∧ c' = (0#64, 0#64, 0#64) ∧ AreaFree ws'))
    (hm : st.dmem ⊨ FrMemG dc x (AreaPart x t.regs.r14.toBitVec c' ws' ∗ R) ra t (memRegion x.a.tb x.a.pb) q' b' r) :
    (frParseG V W room).Outcome (dc + 48) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  rw [hr, grant_frame_fh r dc (by lia)]
  simp only [frParseG, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right p' (Entails.sepExists_right m' (Entails.sepExists_right r' (Entails.sepExists_right q' (Entails.sepExists_right b'
      (Entails.sepExists_right c' (Entails.sepExists_right ws' (SepProp.pure_intro hres))))))))))) ?_
  simp only [FrMemG, AreaPart] at hm
  refine Satisfies.mono ?_ hm
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))

/-- A give-up by a jump of `fr_parse` itself (`r14`, `r15`, DF and `Kept` as at the entry), from the memory at a
cut. -/
theorem fr_end_fhG {room : Room} {dc : Nat} {x : FrArgsG V W} {R : SepProp} {ra : Int64} {t st : MachineData}
    {TL A : SepProp} {q : PImg V W} {b : Bool} {r : BitVec 64}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ FrMemG dc x (A ∗ R) ra t TL q b r) :
    (frParseG V W room).Outcome (dc + 48) x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, ?_⟩
  simp only [FrMemG] at hm
  exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
    (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)))))))))

end ConLecheX86.F2.Prove.F1.Gap
