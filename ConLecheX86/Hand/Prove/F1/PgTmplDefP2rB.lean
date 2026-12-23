import ConLecheX86.Hand.Prove.F1.PgTmplDefDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplThmB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- An exit on a memory that implies another, pointwise. -/
theorem exitS_ent_td {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {A B : SepProp}
    (hAB : ∀ m, Satisfies A m → Satisfies B m) (h : ExitS E a s (Satisfies B)) : ExitS E a s (Satisfies A) :=
  fun m hm => h m (hAB m hm)

/-- **The block `pg_line__t_def_lp`**: from a state `s` at the label (the line
`{"def":{"all":as,"hints":H` read, `rdx` after it at `b`; LREC all zero but words 7, 8 = `w7`, `w8`, the hints'
code and height; LISTBUF with `as` put at 0 and its top 0, the fuel word `f`, slot 32 = the fuel word at the head),
every run reaches the head's end or a cut below `tdef`'s measure. -/
def Plp_def : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (_hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {as : List Nat} {a b : Nat} {Hj : Json} {H : HintsRec} {f w7 w8 : BitVec 64},
    Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] → 14 < a →
    parseValue (line (x.L.drop 14)) = some (.arr (as.map NatList.numJ), line (x.L.drop a)) →
    Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58] → a + 9 < b →
    parseValue (line (x.L.drop (a + 9))) = some (Hj, line (x.L.drop b)) →
    skipWs (line (x.L.drop (a + 9))) = line (x.L.drop (a + 9)) → Hj.hints? = some H →
    0x0A#8 ∉ x.L.take b → hHeight H < 10 ^ 19 →
    as.length ≤ wi.c.LA.W.length → f.toNat ≤ wi.c.fuel.toNat →
    w7.toNat = hCode H → w8.toNat = hHeight H → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 b →
    ExitS (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
      (Kraken.Labels.label! "pg_line__t_def_lp") s
      (Satisfies (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi
        (lrD_td 0#64 0#64 0#64 0#64 0#64 0#64 w7 w8 0#64 0#64) f (NatList.put (wiZ wi).c.LA.W 0 as) 0)) w16 w24
        (wiZ wi).c.fuel s.regs.rsp.toBitVec))

/-! ## The block `hTDefLp` in the code -/

/-- The left part of a placed fragment `a ++ b` is placed at the same index. -/
theorem xinfix_l_td {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) : XInfixAt a k :=
  ⟨(List.IsInfixAt.append h.1).1, XFrag.append_left h.2⟩

/-- The right part of a placed fragment `a ++ b` is placed after the left part. -/
theorem xinfix_r_td {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) : XInfixAt b (k + a.length) :=
  ⟨(List.IsInfixAt.append h.1).2, XFrag.append_right h.2⟩

set_option maxRecDepth 20000 in
/-- The block `hTDefLp` is placed in the head's code after the blocks before it. -/
theorem lp_infix_td {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) :
    XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefLp (k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTThm.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDef.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length) := by
  unfold ConLecheX86.Hand.Prove.F1.PgTmplCode.code at hk
  iterate 51 replace hk := xinfix_l_td hk
  have h := xinfix_r_td hk
  simp only [List.length_append] at h
  rw [show k + (ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTThm.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDef.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length) =
      k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTThm.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDef.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length
      by omega] at h
  exact h

/-- The label `pg_line__t_def_lp` is the address right after the block `hTDefHr`. -/
theorem lp_label_td {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) :
    Kraken.Labels.label! "pg_line__t_def_lp" =
      Host.addrOf (k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTThm.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDef.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length) := by
  have h := Host.label_eq_addrOf_infix (i := 0) (l := "pg_line__t_def_lp") (lp_infix_td hk) rfl
  rw [Nat.add_zero] at h
  exact h

/-- A WP goal on the block `hTDefLp`, from the same goal on its instructions written out. -/
theorem wpS_lp_td {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} (h : wpS ⸨prog|
pg_line__t_def_lp:
  movabsq $5795118379701117484, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  movabsq $4189037517031498064, %rcx
  cmpq %rcx, 7(%rdx)
  jne pg_line__rezero_f
  cmpb $91, 15(%rdx)
  jne pg_line__rezero_f
  leaq 15(%rdx), %rdi
  leaq 24(%rbp), %rsi
  callq pi_natlist
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 16(%rbp)
  movabsq $8751731466283721260, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpl $574235257, 7(%rdx)
  jne pg_line__rezero_f
  leaq 11(%rdx), %rdi
  leaq 72(%rbp), %rsi
  callq ps_str
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩ Q E s M) :
    wpS ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefLp Q E s M := h

set_option maxHeartbeats 4000000 in
/-- **The block `pg_line__t_def_lp`** from part 3 (`P3_def`). -/
theorem plp_def_of (p3 : P3_def (V := V) (cap := cap) (pre := pre)) : Plp_def (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hstr hlist x R ra t T hlend hend wi w16 w24 s hc as a b Hj H f w7 w8
    h0 ha hA h1 hab hH hHs hHv hnl hh19 hasl hf hw7 hw8 hdx
  intro m hm0
  rw [lp_label_td hk]
  refine runs_of_wpS_cont (lp_infix_td hk) hm0 ?_
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hlok : LOKc cap x.p (wiZ wi) := hzi.1.2.2.2
  have hLAok := hlok.areas.1
  have hlbw : WrOK (wiZ wi).c.LA.b (8 * (wiZ wi).c.LA.W.length) := hlacc.2.1.2.2.1.1
  have hW := hlacc.1
  rw [← h14] at hW
  have hw64 : WrOK (s.regs.r14.toBitVec + 64#64) 8 := hW.sub 64 8 (by omega)
  have hw760 : WrOK (s.regs.r14.toBitVec + 760#64) 8 := hW.sub 760 8 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hrL.sub b 8 (by omega)
  have hrd7 : RdOK (s.regs.rdx.toBitVec + 7#64) 8 := by rw [hdx, addr_add_r3]; exact hrL.sub (b + 7) 8 (by omega)
  have hrd15 : RdOK (s.regs.rdx.toBitVec + 15#64) 1 := by
    rw [hdx, addr_add_r3]; exact hrL.sub (b + 15) 1 (by omega)
  have hasl0 : 0 + as.length ≤ (wiZ wi).c.LA.W.length := by rw [Nat.zero_add]; exact hasl
  have hWA : (NatList.put (wiZ wi).c.LA.W 0 as).length = (wiZ wi).c.LA.W.length := put_length_r3 _ _ _ hasl0
  have hWA' : (NatList.put wi.c.LA.W 0 as).length = wi.c.LA.W.length := hWA
  refine wpS_lp_td ?_
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
     thmImg_th, lrD_td, wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) b .W64 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (b + 7) .W64 (addr := s.regs.rdx.toBitVec + 7#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r1 => ?_)
  refine wpS_rd_r3 (a := x.base) (L := x.L) (b + 15) .W8 (addr := s.regs.rdx.toBitVec + 15#64) (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r2 => ?_)
  xrun hk stops ["pg_line__end"]
  all_goals try (
    xcut (.rzf (thmImg_th wi (lrD_td 0#64 0#64 0#64 0#64 0#64 0#64 w7 w8 0#64 0#64) f
      (NatList.put (wiZ wi).c.LA.W 0 as) 0) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_td hc _ _ rfl hWA (Nat.zero_le _) rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
         thmImg_th, lrD_td, wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hq0 hq7 hq15
  have hwL : Win (bytesU x.L) b [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91] := by
    have w0 : Win (bytesU x.L) b [44, 34, 108, 101, 118, 101, 108, 80] :=
      win_cmp (w := .W64) (o := b) (n := 8) (by omega) rfl rfl hq0 (by decide)
    have w7' : Win (bytesU x.L) (b + 7) [80, 97, 114, 97, 109, 115, 34, 58] :=
      win_cmp (w := .W64) (o := b + 7) (n := 8) (by omega) rfl rfl hq7 (by decide)
    have w8' : Win (bytesU x.L) (b + 7 + 1) [97, 114, 97, 109, 115, 34, 58] :=
      win_sub w7' 1 _ rfl (by decide)
    have w15 : Win (bytesU x.L) (b + 15) [91] :=
      win_cmp (w := .W8) (o := b + 15) (n := 1) (by omega) rfl rfl hq15 (by decide)
    exact win_app_at_th (win_app_at_th w0 w8' (by simp only [List.length_cons, List.length_nil] <;> omega))
      w15 (by simp only [List.length_cons, List.length_nil, List.length_append] <;> omega)
  have hnlB : 0x0A#8 ∉ x.L.take (b + 15) := by
    have := nolf_win_th hnl hwL (by decide)
    exact nolf_le_th (by simp only [List.length_cons, List.length_nil]; omega) this
  rw [lend_split_r3 x.base x.L (j := b + 15) (by omega)]
  xnormt
  xcallHe hlist with (⟨x.base + BitVec.ofNat 64 (b + 15), x.L.drop (b + 15),
    s.regs.rbp.toBitVec + 24#64, 0#64, 0#64, s.regs.r14.toBitVec, wi.c.LA.b,
    NatList.put wi.c.LA.W 0 as, 0, f⟩ : NatList.Args) (frame := Fl)
  case hd => omega
  case hmem =>
    simp only [NatList.natListC, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => exact hal
  case hdf => first | exact hdf | rfl
  case hargs =>
    refine ⟨?_, lineInv_drop_r3 hLA hnlB, rfl, rfl, Nat.zero_le _, ?_⟩
    · show s.regs.rdx.toBitVec + 15#64 = _
      rw [hdx, addr_add_r3]
    · show 8 * (NatList.put wi.c.LA.W 0 as).length < 2 ^ 64
      rw [hWA']; have := hLAok.2; first | exact this | omega | (simp only [wiZ] at this; omega)
  case hacc =>
    refine ⟨rd_drop_r3 hrL (by omega), ?_, by rw [hWA']; exact hlbw, hw760,
      RdOK.of_wr (hW.sub 768 8 (by omega)), hw64⟩
    rw [hbp, addr_add_r3]; exact hW.sub (1280 + 24) 16 (by omega)
  case hstk => exact stk_call_r3 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept)
      (by xdrop_r3 hm')))
  case hret =>
    intro s2 hres
    simp only [NatList.natListC]
    refine wpS_open2_th (fun ps f2 hres2 => ?_)
    obtain ⟨nb, hdxb, hnbL, hnbnl, hpvb, hps19, hpsl, hf2⟩ := hres2
    simp only [NatList.Cells]
    xnormt
    have hdx2 : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (b + 15) + BitVec.ofNat 64 nb := hdxb
    have hnbL' : nb ≤ (x.L.drop (b + 15)).length := hnbL
    have hnbnl' : 0x0A#8 ∉ (x.L.drop (b + 15)).take nb := hnbnl
    have hpvb' : parseValue (line (x.L.drop (b + 15))) =
        some (.arr (ps.map NatList.numJ), (line (x.L.drop (b + 15))).drop nb) := hpvb
    have hpsl' : 0 + ps.length ≤ (NatList.put wi.c.LA.W 0 as).length := hpsl
    have hf2' : f2.toNat + (ps.length - 1) = f.toNat := hf2
    clear hdxb hnbL hnbnl hpvb hpsl hf2 hres
    obtain ⟨hposB, hnLB, hnlB2, hpvB⟩ := arr_step_r3 (L := x.L) (a := b + 15) (by omega) hnlB hnbL' hnbnl' hpvb'
    have hpsl0 : ps.length ≤ wi.c.LA.W.length := by
      have h1 := hpsl'; rw [Nat.zero_add] at h1
      have h2 : (NatList.put wi.c.LA.W 0 as).length = wi.c.LA.W.length := hWA
      omega
    refine wpS_ent2_th (fun m hm => ?_) (p3 hk room dc hnat hstr x R ra t hlend hend wi w16 w24
      (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by first | rfl | exact hdf))
      h0 ha hA h1 hab hH hHs hHv hwL (by omega) hpvB hnlB2 hps19 hh19 hasl hpsl0
      (by show f2.toNat ≤ wi.c.fuel.toNat; omega) hw7 hw8
      (by show s2.regs.rdx.toBitVec = _; rw [hdx2, addr_add_r3]))
    have hWB' : (NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps).length = wi.c.LA.W.length :=
      thmW_len_th wi as ps hasl hpsl0
    try simp only [Nat.zero_add] at hm
    rw [hWA'] at hm
    (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
       thmImg_th, lrD_td, wiZ, lr0, LImg.xcap];
     rw [← h14];
     simp only [pointsToWords64_cons, pointsToWords64_nil];
     xnormt;
     rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
    rw [hWB', lend_split_r3 x.base x.L (j := b + 15) (by omega)]
    xnormt
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **Part 2r** from the block `pg_line__t_def_lp` (`Plp_def`) and the JSON fact of `{"regular":R}`. -/
theorem p2r_def_of (jreg : HJreg_td) (lp : Plp_def (V := V) (cap := cap) (pre := pre)) :
    P2r_def (V := V) (cap := cap) (pre := pre) := by
  intro k hk room dc hnat hstr hlist x R ra t T hlend hend wi w16 w24 s hc as a c Rh f
    h0 ha hA h1 hRw hac hpv hRs hnl hR19 hasl hf hax hdx
  have hax' := eq_ofNat_th5 hax
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h65 := lf65_tie hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 1 := by rw [hdx]; exact hrL.sub c 1 (by omega)
  have hasl0 : 0 + as.length ≤ (wiZ wi).c.LA.W.length := by rw [Nat.zero_add]; exact hasl
  have hWA : (NatList.put (wiZ wi).c.LA.W 0 as).length = (wiZ wi).c.LA.W.length := put_length_r3 _ _ _ hasl0
  unfold G2r_td rest2r_td
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
     thmImg_th, lrD_td, wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xrun hk stops ["pg_line__end", "pg_line__t_def_lp"]
  refine wpS_rd_r3 (a := x.base) (L := x.L) c .W8 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end", "pg_line__t_def_lp"]
  all_goals try (
    xcut (.rzf (thmImg_th wi (lrD_td 0#64 0#64 0#64 0#64 0#64 0#64 2#64 s.regs.rax.toBitVec 0#64 0#64) f
      (NatList.put (wiZ wi).c.LA.W 0 as) 0) w16 w24 (wiZ wi).c.fuel)
    · exact rzf_pre_td hc _ _ rfl hWA (Nat.zero_le _) rfl rfl rfl rfl rfl hdf
    · (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
         thmImg_th, lrD_td, wiZ, lr0, LImg.xcap];
       rw [← h14];
       simp only [pointsToWords64_cons, pointsToWords64_nil];
       xnormt;
       rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
      xsep hm)
  rename_i hq
  have hwc : Win (bytesU x.L) c [125] :=
    win_cmp (w := .W8) (o := c) (n := 1) (by omega) rfl rfl hq (by decide)
  have hnl1 : 0x0A#8 ∉ x.L.take (c + 1) := nolf_win_tie hwc (by decide) hnl
  obtain ⟨hpvH, hsH⟩ := jreg (L := x.L) (o := a + 9) (c := c) (n := Rh) hRw (by omega)
    (by rw [show a + 9 + 11 = a + 20 by omega]; exact hpv) (by rw [show a + 9 + 11 = a + 20 by omega]; exact hRs)
    hwc (by omega) hnl1
  refine exitS_ent_td (fun m hm => ?_) (lp hk room dc hnat hstr hlist x R ra t hlend hend wi w16 w24
    (hc_mv_tie hc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by first | rfl | exact hdf))
    (H := .regular Rh) (w7 := 2#64) (w8 := s.regs.rax.toBitVec)
    h0 ha hA h1 (by omega) hpvH hsH (hints_hintsJ_td _) hnl1 hR19 hasl hf rfl hax
    (by show s.regs.rdx.toBitVec + 1#64 = _; rw [hdx, addr_add_r3]))
  (simp only [FMem32, FMem, pcells_r3, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, defImg_td,
     thmImg_th, lrD_td, wiZ, lr0, LImg.xcap];
   rw [← h14];
   simp only [pointsToWords64_cons, pointsToWords64_nil];
   xnormt;
   rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp])
  xsep hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
