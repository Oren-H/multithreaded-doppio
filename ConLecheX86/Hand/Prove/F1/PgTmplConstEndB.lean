import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Hand.Prove.F1.PgTmplEnd2B
import ConLecheX86.Hand.Prove.F1.PgTmplTailDefsB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
/-- No LF among the first `c` bytes of a line: 64 bytes past `c` are still in `L`. -/
theorem room_ce {L : List (BitVec 8)} {c : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take c) : c + 64 < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := hL
  have := cur_le_r3 heL hno
  omega

/-- Slot 32 given up: `FMem32` with any word there is `FMem`. -/
theorem fmem_of_fmem32_ce {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t : MachineData}
    {q : PImg V (W cap pre)} {s16 s24 w32 r : BitVec 64} :
    FMem32 V cap pre dc x R ra t q s16 s24 w32 r ⊢ FMem V cap pre dc x R ra t q s16 s24 r := by
  unfold FMem32 FMem
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))))

/-- The rest of the block `hTConst` after its third `ps_nat`. -/
def restE_tc : Program := ⸨prog|
  cmpb $125, (%rdx)
  jne pg_line__rezero_f
  movq %rax, 8(%rbp)
  movq %rdx, %rbx
  movq $9, 0(%rbp)
  orl $3, %r12d
  cmpb $10, 1(%rbx)
  jne pg_line__end
  leaq 2(%rbx), %rdx
  movq %rdx, 16(%rsp)
  movq 8(%rbp), %rdi
  movq 24(%rbp), %rdx
  movq 32(%rbp), %rcx
  movq 16(%rbp), %rsi
  callq pa_const
  jmp pg_line__ret⸩

/-- The facts of the cut `tconst` that hold all through its region (the frame, the image facts of `wiZ wi`, `first`
false, rbx at the line, r12 = 0, rbp = LREC). -/
def HC_tc (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (wi : LImg) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ ZImg V cap pre x t (wiZ wi) ∧ x.fl = 0 ∧ s.regs.rbx.toBitVec = x.base ∧
    s.regs.r12.toBitVec = 0#64 ∧ s.regs.rbp.toBitVec = s.regs.r14.toBitVec + 1280#64

/-- The region's goal from a point of the block `hTConst`: the rest `p` of the block, from the state `s` with the
memory `M`, reaches the head's end `T` or a cut below the measure of `tconst`. -/
def G_tc (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length)) s'
      ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)

set_option maxHeartbeats 4000000 in
theorem pe_tc {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T)
    (hcall : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (hc : HC_tc dc x t wi s)
    {N I : Nat} {us : List Nat} {a b c : Nat} {f w2 : BitVec 64}
    (h0 : Win (bytesU x.L) 0 [123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58])
    (ha : 17 < a)
    (hN : parseValue (line (x.L.drop 17)) = some (.num (N : Int), line (x.L.drop a)))
    (hNs : skipWs (line (x.L.drop 17)) = line (x.L.drop 17))
    (h1 : Win (bytesU x.L) a [44, 34, 117, 115, 34, 58, 91]) (hab : a + 6 < b)
    (hU : parseValue (line (x.L.drop (a + 6))) = some (.arr (us.map NatList.numJ), line (x.L.drop b)))
    (h2 : Win (bytesU x.L) b [125, 44, 34, 105, 101, 34, 58]) (hbc : b + 7 < c)
    (hI : parseValue (line (x.L.drop (b + 7))) = some (.num (I : Int), line (x.L.drop c)))
    (hIs : skipWs (line (x.L.drop (b + 7))) = line (x.L.drop (b + 7)))
    (hnl : 0x0A#8 ∉ x.L.take c)
    (hN19 : N < 10 ^ 19) (hI19 : I < 10 ^ 19) (hus19 : ∀ v ∈ us, v < 10 ^ 19)
    (husl : us.length ≤ wi.c.LA.W.length) (hf : f.toNat ≤ wi.c.fuel.toNat)
    (hw2 : w2 = BitVec.ofNat 64 N) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 I)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 c) :
    G_tc k room dc x R ra t T restE_tc s
      (FMem32 V cap pre dc x R ra t (qw V cap pre x (wiSet (wiZ wi) [0#64, 0#64, w2, wi.c.LA.b,
        BitVec.ofNat 64 us.length, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] f (NatList.put wi.c.LA.W 0 us)
        us.length)) w16 w24 wi.c.fuel s.regs.rsp.toBitVec) := by
  subst hw2
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hroom : c + 64 < x.L.length := room_ce hlineat hnl
  have hWl : (NatList.put wi.c.LA.W 0 us).length = wi.c.LA.W.length := put_len_te _ 0 us (by omega)
  have hz2 : ZImg V cap pre x t (wiSet (wiZ wi) [0#64, 0#64, BitVec.ofNat 64 N, wi.c.LA.b,
      BitVec.ofNat 64 us.length, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] wi.c.fuel (NatList.put wi.c.LA.W 0 us)
      us.length) :=
    ⟨pok_set_te hzi.1 rfl hWl (by rw [hWl]; exact husl), pacc_set_te hzi.2.1 hWl,
      LKeepCB.transC hzi.2.2 ⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩⟩
  have hrdH : RdOK s.regs.rdx.toBitVec 1 := by rw [hdx]; exact hrL.sub c 1 (by omega)
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  unfold G_tc restE_tc
  simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiSet, wiZ]
  rw [← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
  refine wpS_rd_r3 (a := x.base) (L := x.L) c .W8 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun q4 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rzf (wiSet (wiZ wi) [0#64, 0#64, BitVec.ofNat 64 N, wi.c.LA.b, BitVec.ofNat 64 us.length, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64] f (NatList.put wi.c.LA.W 0 us) us.length) w16 w24 wi.c.fuel)
    · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩, hz2, hfirst, hbx,
        h12⟩
    · simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiSet, wiZ]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      simp only [LImg.xcap, hWl, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
        at hm ⊢
      xsep hm
  · have hcH : wordOfBytes Width.W8 (List.take 1 (List.drop c x.L)) = 125#8 := by
      assumption
    have hw3 : Win (bytesU x.L) c [125] :=
      win_cmp (L := x.L) (o := c) (n := 1) (w := .W8) (c := [125]) (by omega) rfl rfl hcH (by decide)
    have hb7 : x.L[c]? = some 0x7D#8 := byte_eq_r3 (by omega) hcH
    have hrdlf : RdOK (s.regs.rdx.toBitVec + 1#64) 1 := by
      rw [hdx, addr_add_r3]; exact hrL.sub (c + 1) 1 (by omega)
    refine wpS_rd_r3 (a := x.base) (L := x.L) (c + 1) .W8 (addr := s.regs.rdx.toBitVec + 1#64) (by xent)
      (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun q5 => ?_)
    xrun hk stops ["pg_line__end"]
    · refine exit_end fun m hm' => ?_
      refine hlend ⟨c, [("const", .obj [("name", .num (N : Int)), ("us", .arr (us.map NatList.numJ))]),
          ("ie", .num (I : Int))], some (.ie, I), .expr (.const N us), wiConst wi N I us f, w16, w24⟩ c _ ?_ ?_
      · refine tconst_end_tc ⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩
          hzi hfirst ?_ ?_ h0 ha hN hNs h1 hab hU h2 hbc hI hIs hw3 hnl hN19 hI19 hus19 husl hf
        · first
            | (show _ = 3#64; simp only [h12] <;> decide)
            | (simp only [h12] <;> decide)
            | (simp [h12])
        · show s.regs.rdx.toBitVec = _
          exact hdx
      · refine Satisfies.mono (fmem_of_fmem32_ce (w32 := wi.c.fuel)) ?_
        simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiConst]
        rw [← h14]
        simp only [pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
        simp only [LImg.xcap, hWl, hax, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero,
          Nat.zero_add] at hm' ⊢
        xsep hm'
    ·
      rename_i hlf0
      have hstk' := hstk
      obtain ⟨hsr, hsw⟩ := hstk'
      rw [hsp] at hsr hsw
      xrun hk stops ["pg_line__end"]
      have hlf : x.L[c + 1]'(by omega) = 0x0A#8 := lf_of_cmp0 (o := c + 1) rfl (by omega) hlf0
      refine wpS_at (fun s5 hs5 => ?_)
      have hE := tconst_end_tc (s := s5) (w16 := w16) (w24 := w24) (f := f)
        (by rw [hs5]; exact ⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩)
        hzi hfirst
        (by
          rw [hs5]
          first
            | (show _ = 3#64; simp only [h12] <;> decide)
            | (simp only [h12] <;> decide)
            | (simp [h12]))
        (by rw [hs5]; exact hdx) h0 ha hN hNs h1 hab hU h2 hbc hI hIs hw3 hnl hN19 hI19 hus19 husl hf
      subst hs5
      obtain ⟨hLA', hka, hws, -, -, -, -⟩ := hE
      have hdone := done_tail V cap pre (x := x) (g := ⟨c, [("const", .obj [("name", .num (N : Int)), ("us", .arr (us.map NatList.numJ))]), ("ie", .num (I : Int))], some (.ie, I), .expr (.const N us), wiConst wi N I us f, w16, w24⟩)
        (c1 := c) hka hws hb7 hnl (by omega) hlf hLA'.2.1.2.2.1 (show (9 : Nat) ≠ 0 by decide)
        (show (3 : Nat) = clsOf 9 by decide) (s16 := s.regs.rdx.toBitVec + 2#64) (by rw [hdx, addr_add_r3])
      refine wpS_mono (fun _ h => h) (fun a s' h => Runs.done (Or.inl h)) ?_
      refine wpS_conseq (M' := Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x (wiConst wi N I us f))
        (s.regs.rdx.toBitVec + 2#64) w24 s.regs.rsp.toBitVec)) (fun m hm => ?_) ?_
      · refine Satisfies.mono (fmem_of_fmem32_ce (w32 := wi.c.fuel)) ?_
        simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, wiConst]
        rw [← h14]
        simp only [pointsToWords64_cons, pointsToWords64_nil]
        xnormt
        rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
        simp only [LImg.xcap, hWl, hax, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero,
          Nat.zero_add] at hm ⊢
        xsep hm
      · exact hcall ⟨c, [("const", .obj [("name", .num (N : Int)), ("us", .arr (us.map NatList.numJ))]), ("ie", .num (I : Int))], some (.ie, I), .expr (.const N us), wiConst wi N I us f, s.regs.rdx.toBitVec + 2#64, w24⟩ _ _
          ⟨⟨hLA', hdone, rfl, by decide, hfirst, hax, rfl, rfl⟩, rfl⟩

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
