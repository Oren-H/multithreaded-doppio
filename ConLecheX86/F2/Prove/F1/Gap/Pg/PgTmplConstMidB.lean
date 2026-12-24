import ConLecheX86.Hand.Prove.F1.PgTmplConstMidB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplConstEndB
import ConLecheX86.F2.Prove.F1.Gap.Pg.CallId
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR2C16TB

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
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The rest of the block `hTConstG` after its call of `pi_natlist`. -/
def restN_tcG : Program := ⸨prog|
  cmpl $1763847293, (%rdx)
  jne pg_line__rezero_f
  cmpw $8805, 4(%rdx)
  jne pg_line__rezero_f
  cmpb $58, 6(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 7(%rdx)
  jb pg_line__rezero_f
  leaq 7(%rdx), %rdi
  movl $259, %esi
  callq ps_id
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

set_option maxHeartbeats 4000000 in
theorem pn_tc {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hown : psIdOwnC.Meets dc (Kraken.Labels.label! "ps_id"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (hend : EndH R t T)
    (hcall : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 9) cConst T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (hc : HC_tc dc x t wi s)
    {N nN : Nat} {us nus : List Nat} {a b : Nat} {f w2 : BitVec 64}
    (h0 : Win (bytesU x.L) 0 [123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58])
    (ha : 17 < a)
    (hN : parseValue (line (x.L.drop 17)) = some (.num (nN : Int), line (x.L.drop a)))
    (hNs : skipWs (line (x.L.drop 17)) = line (x.L.drop 17))
    (h1 : Win (bytesU x.L) a [44, 34, 117, 115, 34, 58, 91]) (hab : a + 6 < b)
    (hU : parseValue (line (x.L.drop (a + 6))) = some (.arr (nus.map NatList.numJ), line (x.L.drop b)))
    (hnl : 0x0A#8 ∉ x.L.take b)
    (hN64 : N < 2 ^ 64) (hus64 : ∀ v ∈ us, v < 2 ^ 64)
    (hstN : ConLecheX86.Model.Renum.Stands (renAt wi.ids.m 1) (renAt wi.ids.r 1) nN N) (hstU : StandsP wi.ids 2 nus us)
    (husl : us.length ≤ wi.c.LA.W.length) (hf : f.toNat ≤ wi.c.fuel.toNat)
    (hw2 : w2 = BitVec.ofNat 64 N)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 b) :
    G_tc k room dc x R ra t T restN_tcG s
      (FMem32 V cap pre dc x R ra t (qw V cap pre x (wiSet (wiZ wi) [0#64, 0#64, w2, wi.c.LA.b,
        BitVec.ofNat 64 us.length, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] f (NatList.put wi.c.LA.W 0 us)
        us.length)) w16 w24 wi.c.fuel s.regs.rsp.toBitVec) := by
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlineat, hrL, hstk, hdc⟩ := hfr'
  have hroom : b + 64 < x.L.length := room_ce hlineat hnl
  have hWl : (NatList.put wi.c.LA.W 0 us).length = wi.c.LA.W.length := put_len_te _ 0 us (by omega)
  have hz2 : ZImg V cap pre x t (wiSet (wiZ wi) [0#64, 0#64, w2, wi.c.LA.b,
      BitVec.ofNat 64 us.length, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] wi.c.fuel (NatList.put wi.c.LA.W 0 us)
      us.length) :=
    ⟨pok_set_te hzi.1 rfl hWl (by rw [hWl]; exact husl), pacc_set_te hzi.2.1 hWl,
      ⟨LKeepCB.transC hzi.2.2.1 ⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩, hzi.2.2.2⟩⟩
  have hrdD : RdOK s.regs.rdx.toBitVec 4 := by rw [hdx]; exact hrL.sub b 4 (by omega)
  have hrdE : RdOK (s.regs.rdx.toBitVec + 4#64) 2 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (b + 4) 2 (by omega)
  have hrdF : RdOK (s.regs.rdx.toBitVec + 6#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (b + 6) 1 (by omega)
  have hrdG : RdOK (s.regs.rdx.toBitVec + 7#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (b + 7) 1 (by omega)
  unfold G_tc restN_tcG
  simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiSet, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ]
  rw [← h14]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
  refine wpS_rd_r3 (a := x.base) (L := x.L) b .W32 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun q0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (b + 4) .W16 (addr := s.regs.rdx.toBitVec + 4#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun q1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (b + 6) .W8 (addr := s.regs.rdx.toBitVec + 6#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun q2 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (b + 7) .W8 (addr := s.regs.rdx.toBitVec + 7#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun q3 => ?_)
  xrun hk
  all_goals try (
    xcut (.rzf (wiSet (wiZ wi) [0#64, 0#64, w2, wi.c.LA.b, BitVec.ofNat 64 us.length, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64] f (NatList.put wi.c.LA.W 0 us) us.length) w16 w24 wi.c.fuel)
    · exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩, hz2, hfirst, hbx, h12⟩
    · simp only [FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiSet, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      simp only [LImg.xcap, hWl, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero, Nat.zero_add] at hm ⊢
      xsep hm)
  have hcD : wordOfBytes Width.W32 (List.take 4 (List.drop b x.L)) = 1763847293#32 := by assumption
  have hcE : wordOfBytes Width.W16 (List.take 2 (List.drop (b + 4) x.L)) = 8805#16 := by assumption
  have hcF : wordOfBytes Width.W8 (List.take 1 (List.drop (b + 6) x.L)) = 58#8 := by assumption
  have hwD : Win (bytesU x.L) b [125, 44, 34, 105] :=
    win_cmp (L := x.L) (o := b) (n := 4) (w := .W32) (c := [125, 44, 34, 105]) (by omega) rfl rfl hcD (by decide)
  have hwE : Win (bytesU x.L) (b + 4) [101, 34] :=
    win_cmp (L := x.L) (o := b + 4) (n := 2) (w := .W16) (c := [101, 34]) (by omega) rfl rfl hcE (by decide)
  have hwF : Win (bytesU x.L) (b + 6) [58] :=
    win_cmp (L := x.L) (o := b + 6) (n := 1) (w := .W8) (c := [58]) (by omega) rfl rfl hcF (by decide)
  have hw2' : Win (bytesU x.L) b [125, 44, 34, 105, 101, 34, 58] :=
    win_app (c := [125, 44, 34, 105, 101, 34]) (win_app (c := [125, 44, 34, 105]) hwD hwE) hwF
  have hnlB7 : 0x0A#8 ∉ x.L.take (b + 7) := nolf_win_tc hnl hw2' (by decide)
  clear q0 q1 q2 q3
  xcallHe hown with (⟨x.p, x.q.img, wi.ids, x.base, x.L, b + 7, 3⟩ : IdPA) (frame := Fc3)
  case hd => omega
  case hmem =>
    simp only [psIdOwnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => first | exact hdf | rfl
  case hargs =>
    exact ⟨by show s.regs.rdx.toBitVec + 7#64 = _; rw [hdx, addr_add_r3], hlineat, hnlB7, by show b + 7 ≤ x.L.length; omega, by show 1 ≤ 3; decide, by show 3 ≤ 3; decide,
      rfl, hzi.1.1, KeepG.has hzi.2.2⟩
  case hacc => exact ⟨hrL, by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hzi.2.1.1.1, hzi.2.1.2.2.1⟩
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s3 hres3
    obtain ⟨n3, hr3⟩ := hres3
    have hI := hr3.num
    have hn3 := hI.pos
    simp only [psIdOwnC]
    refine wpS_open1_r2 (fun i hi => ?_)
    obtain ⟨hs, hok, hon⟩ := hi
    refine wpS_conseq ?hM (pe_tc hk room dc x R ra t hlend hend hcall ⟨wi.toLImg, i⟩ w16 w24 (I := s3.regs.rax.toBitVec.toNat) ?hc h0 ha hN hNs h1 hab hU hw2'
      (by show b + 7 < b + 7 + n3; omega) hI.value hI.ws hI.nolf hN64 (BitVec.isLt _) hus64 ?hsN ?hsU hon husl hf hw2 (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl) hr3.rdx)
    case hc => exact ⟨⟨hsp, hal, h14, h15, (by first | rfl | exact hdf), hkept, hlineat, hrL, hstk, hdc⟩, hzi.own (wi := wiZ wi) hs hok,
      hfirst, hbx, h12, hbp⟩
    case hsN => show ConLecheX86.Model.Renum.Stands (renAt i.m 1) (renAt i.r 1) nN N; rw [hs.m, hs.r]; exact hstN
    case hsU =>
      show ConLecheX86.Model.Renum.StandsL (renAt i.m 2) (renAt i.r 2) nus us
      rw [hs.m, hs.r]; exact hstU
    case hM =>
      intro m hm
      simp only [afterCall, FMem32, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiSet,
        ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiZ]
      rw [← h14]
      simp only [pointsToWords64_cons, pointsToWords64_nil]
      xnormt
      rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
      simp only [LImg.xcap, hWl, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
        at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.F1.Gap.PgL
