import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR6bC16TB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.ObjStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
set_option maxRecDepth 8192
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r6b' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩,
    hm⟩

/-- `pg_line`'s own give-up at `cl_reject`. -/
theorem pg_give_r6b' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t st : MachineData} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

theorem pm_lt_r6b {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length + 1)
    (hr : r1 < 2 ^ 29 := by lia) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  simp only [pm, K]
  have h1 : x.L.length + 1 - b + 1 ≤ x.L.length + 1 - a := by lia
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  lia

theorem linv_wi_r6b {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} {lr' : List (BitVec 64)}
    {sb' : List (BitVec 8)} (h : LInv V cap pre x B S g) (hl : lr'.length = 12) (hs : sb'.length = cap)
    (h1 : wd lr' 1 = wd g.wi.lr 1) :
    LInv V cap pre x B S { g with wi := { g.wi with lr := lr', sbuf := sb' } } := by
  obtain ⟨⟨hi, hv, hd, hok⟩, hacc, hdec, hw1, hc, hnl, hkp⟩ := h
  exact ⟨⟨hi, hv, hd, { hok with lr := hl, sbuf := hs }⟩, hacc, hdec,
    ⟨fun a b => (wn_congr_r6b h1).trans (hw1.1 a b), fun a => h1.trans (hw1.2 a)⟩, hc, hnl, hkp⟩

theorem obase_hints_r6b {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} {j e : Nat} {v : Json}
    {hh : HintsRec} {wi' : GImg} {st' : (okind o.k).σ}
    (h : OBase V cap pre x g o s) (hj : j < nrows o.k) (hsj : o.seen.testBit j = false) (hvk : drowVk o.k j = 6)
    (hdm : ObjG wi'.ids o.k (o.okvs ++ [(descSpell o.k j, v)]) (o.seen ||| 2 ^ j) st')
    (hget : (okind o.k).get st' j = .hints hh)
    (hfr : ∀ j' < nrows o.k, j' ≠ j → (okind o.k).get st' j' = (okind o.k).get o.st j')
    (hc : wi'.c = g.wi.c) (hw : ∀ i, i ≠ 7 → i ≠ 8 → wd wi'.lr i = wd g.wi.lr i)
    (h7 : PgLine.wn wi'.lr 7 = hCode hh) (h8 : PgLine.wn wi'.lr 8 = hHeight hh)
    (hce : o.c < e) (he : e < x.L.length) (hnl : 0x0A#8 ∉ x.L.take e) (hrbp : s'.regs.rbp = s.regs.rbp) :
    OBase V cap pre x { g with wi := wi' }
      ⟨o.k, o.r, o.cv, e, o.okvs ++ [(descSpell o.k j, v)], o.seen ||| 2 ^ j, st', false⟩ s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7', h8', h9, -, -, h12, h13, -, h15, h16, h17⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7', h8', (show o.cv < e by lia), he, hnl,
    (wn_congr_r6b (hw 0 (by decide) (by decide))).trans h12,
    oenc_hints_r6b h13 h5 hj hsj hvk hget hfr hc hw h7 h8, hdm, ?_, ?_, hrbp ▸ h17⟩
  · exact Nat.or_lt_two_pow h15 (Nat.pow_lt_pow_right (by decide) hj)
  · intro j' hj' hb hv4
    by_cases hjj : j' = j
    · subst hjj; rw [hvk] at hv4; exact absurd hv4 (by decide)
    · rw [testBit_or_pow_r6b] at hb
      simp only [hjj, decide_false, Bool.or_false] at hb
      obtain ⟨sb, str, rest, e1, e2, e3, e4, e5⟩ := h16 j' hj' hb hv4
      exact ⟨sb, str, rest, e1, (hfr j' hj' hjj).trans e2, e3, e4, e5⟩

/-- The facts of the cut `ohobj` that hold all through its region (the state's registers but rdi, rsi, rdx). -/
def HC_r6b (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
  OBase V cap pre x g o s ∧ j < nrows o.k ∧ o.seen.testBit j = false ∧ OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧
  o.c < cv' ∧ At x.L cv' ∧ g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) ∧
  drowVk o.k j = 6 ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)

theorem hc_mv_r6b {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {g : LS} {o : OS} {j cv' : Nat}
    {s s' : MachineData} (h : HC_r6b dc x t g o j cv' s) (hsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (hdf : s'.df = false) (hK : Kept t s') :
    HC_r6b dc x t g o j cv' s' := by
  obtain ⟨⟨hsp0, hal, h140, h150, -, -, hLA, hrL, hstk, hdc⟩, hinv, h120, hob, hj, hsj, hom, hcc, hat, hs16, hvk,
    h130⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hob
  refine ⟨⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hK, hLA, hrL,
    hstk, hdc⟩, hinv, ?_, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
    by rw [hbp]; exact b17⟩, hj, hsj, hom, hcc, hat, hs16, hvk, by rw [h13]; exact h130⟩
  unfold R12 at *; rw [h12]; exact h120

open ConLecheX86.Hand.Prove.F1.PgTmplCode (t2 t3 t6 t7 t8 t9 t10 t11 t12 t15 t16 t17 t18 t19 t20 t21) in
/-- The region's goal from a point of the block `t21` (`pg_line__ohobj`): the rest `p` of the block, from the
state `s` with the memory `M`, reaches `pg_line`'s end or a cut below the measure of `ohobj` at `cv'`. -/
def G_r6b (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (cv' : Nat) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + t1G.length + t2.length + t3.length + t4G.length + t4num.length + t4numd.length + t5G.length + t6.length + t7.length + t8.length + t9.length + t10.length + t11.length + t12.length + t13G.length + t14G.length + t14num.length + t15.length + t16.length + t17.length + t18.length + t19.length + t20.length + t21.length)) s'
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (pm V cap pre x cv' 47)))
    (fun a s' => Runs a s'
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (pm V cap pre x cv' 47)))
    s (Satisfies M)

set_option maxHeartbeats 2000000 in
/-- Part 6, after the last `ps_skip_ws` (at `a7`): `}`, the cursor past it, to the cut `oafter`. -/
theorem p6_r6b {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (v a6 a7 : Nat)
    (hreg : Key.ofString (String.ofList cs) = .kRegular)
    (hoa : OContA x.L cv' ([] ++ [(String.ofList cs, .num (v : Int))]) a6) (hv : v < 10 ^ 19)
    (hca : cv' < a6) (ha67 : a6 ≤ a7) (hsk : skipWs (line (x.L.drop a6)) = line (x.L.drop a7))
    (ha7 : a7 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a7)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a7) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s
      (FMem V cap pre dc x R ra t (qw V cap pre x { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) })
        g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, hom, hcc, hat, hs16,
    hvk, h13⟩ := hc
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlr : g.wi.lr.length = 12 := hok.lr
  have hk' : IsObjKind o.k := hob.2.2.2.2.1
  have hrd : RdOK s.regs.rdx.toBitVec 1 := by rw [hdx]; exact hrL.sub a7 1 (by lia)
  simp only [FMem]
  refine wpS_rd_r6b (a := x.base) (L := x.L) a7 .W8 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; lia) hdx (fun r7 => ?_)
  xrun hk
  · xend
    exact pg_give_r6b' h14 h15 hdf hkept (by r6b_drop hm)
  rename_i hq7
  have hcl : x.L[a7]? = some 0x7D#8 := byte_eq_r6b ha7 hq7
  have hnl8 : 0x0A#8 ∉ x.L.take (a7 + 1) := nolf_succ_pj hno hcl (by decide)
  have he65 := lf_lt_r6b hLA hnl8
  have hpvo := oconta_close_pj hoa hsk hcl hnl8
  rw [List.nil_append] at hpvo
  have hrv : rvOf (drowVk o.k j) (.obj [(String.ofList cs, .num (v : Int))]) = some (.hints (.regular v)) := by
    have hregs : String.ofList cs = "regular" :=
      Key.ofString_inj (hreg.trans (by decide)) (by rw [hreg]; decide)
    rw [hvk]; simp [rvOf, Json.hints?, hregs, Json.nat?]
  obtain ⟨st', hdm', hget, hfr⟩ := ObjG.step_same hob.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk' hj hsj hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrv rfl
  xcut (.oafter { g with wi := { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) } }
    ⟨o.k, o.r, o.cv, a7 + 1, o.okvs ++ [(descSpell o.k j, .obj [(String.ofList cs, .num (v : Int))])],
      o.seen ||| 2 ^ j, st', false⟩)
  · have hw : ∀ i, i ≠ 7 → i ≠ 8 →
        wd ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) i = wd g.wi.lr i :=
      fun i h7 h8 => (wd_set_ne_r6b h8).trans (wd_set_ne_r6b h7)
    have hw7 : PgLine.wn ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 7 = hCode (.regular v) := by
      show (wd ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 7).toNat = _
      rw [wd_set_ne_r6b (by decide), wd_set_eq_r6b (by lia)]; rfl
    have hw8 : PgLine.wn ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 8 = hHeight (.regular v) := by
      show (wd ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 8).toNat = _
      rw [wd_set_eq_r6b (by simp only [List.length_set]; lia), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))]; rfl
    have hob' := obase_hints_r6b (s' := s) (e := a7 + 1)
      (wi' := { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) }) hob hj hsj hvk hdm' hget hfr
      rfl hw hw7 hw8 (by lia) (by lia) hnl8 rfl
    refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩,
      linv_wi_r6b (sb' := g.wi.sbuf) hinv (by simp only [List.length_set]; exact hlr) hok.sbuf
        ((wd_set_ne_r6b (by decide)).trans (wd_set_ne_r6b (by decide))), h12, hob', h13,
      hom _ _ (by lia) (by lia) hnl8 hpvo, ?_⟩
    rw [hdx, addr_add_r6b]
  · simp only [FMem] at hm ⊢
    exact hm
  · exact pm_lt_r6b (by lia) (by lia)

set_option maxHeartbeats 2000000 in
/-- Part 5, after `ps_nat` (the height `v` read up to `a6`): LREC words 7, 8 written, `ps_skip_ws`. -/
theorem p5_r6b {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (v a6 : Nat)
    (hreg : Key.ofString (String.ofList cs) = .kRegular)
    (hoa : OContA x.L cv' ([] ++ [(String.ofList cs, .num (v : Int))]) a6) (hv : v < 10 ^ 19)
    (hca : cv' < a6) (ha6 : a6 ≤ x.L.length) (hno : 0x0A#8 ∉ x.L.take a6)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 v) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a6) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, -⟩ := hc0
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlr : g.wi.lr.length = 12 := hok.lr
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
  have hW7 : WrOK (s.regs.r14.toBitVec + 1280#64 + 56#64) 8 := hS.within (by
    rw [show s.regs.r14.toBitVec + 1280#64 + 56#64 - s.regs.r14.toBitVec = 1336#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hW8 : WrOK (s.regs.r14.toBitVec + 1280#64 + 64#64) 8 := hS.within (by
    rw [show s.regs.r14.toBitVec + 1280#64 + 64#64 - s.regs.r14.toBitVec = 1344#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a6) ha6,
    lrec_mid_r6b (s.regs.r14.toBitVec + 1280#64) g.wi.lr hlr]
  xrun hk
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 a6, x.L.drop a6⟩ : LineArgs) (frame := F6)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdx, lineInv_drop_r6b hLA hno⟩
  case hacc => exact rd_drop_r6b hrL ha6
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k7, hdx7, hk7, hnoK7, hsk7, -⟩ := ws_step_pj ha6 hno hres2
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t
      (qw V cap pre x { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) }) g.s16 g.s24
      s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64, LImg.xcap]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a6) ha6,
        lrec_set2_r6b (s.regs.r14.toBitVec + 1280#64) g.wi.lr hlr, hax,
        show s.regs.r14.toBitVec + 1280#64 + 56#64 = s.regs.r14.toBitVec + 1336#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.r14.toBitVec + 1280#64 + 64#64 = s.regs.r14.toBitVec + 1344#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.r14.toBitVec + 1280#64 + 72#64 = s.regs.r14.toBitVec + 1352#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    · apply p6_r6b hk room dc x R ra t g o j cv' (cs := cs) (v := v) (a6 := a6) (a7 := a6 + k7)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hreg
      · exact hoa
      · exact hv
      · exact hca
      · lia
      · exact hsk7
      · exact hk7
      · exact hnoK7
      · exact hdx7.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 4, after the third `ps_skip_ws` (at `a5`, the height's first byte): `ps_nat`. -/
theorem p4_r6b {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (a5 : Nat)
    (hreg : Key.ofString (String.ofList cs) = .kRegular)
    (hom2 : OMem x.L cv' [] (String.ofList cs) a5)
    (hca : cv' < a5) (ha5 : a5 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a5)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a5) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, -⟩ := hc0
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a5) (by lia)]
  xrun hk
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 a5, x.L.drop a5⟩ : LineArgs) (frame := F5)
  case hd => lia
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdx, lineInv_drop_r6b hLA hno⟩
  case hacc => exact rd_drop_r6b hrL (by lia)
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6b' h14 h15 hkept hends (by r6b_drop hm')))
  case hret =>
    intro s2 hres2
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres2
    obtain ⟨n6, v, hdx6, hax6, hv6, hn6, hnL6, hnlf6, hpv6⟩ :=
      nat_step_pj (L := x.L) (a := a5) (by lia) hno hnr
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [PsNat.psNatC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a5) (by lia)]
      xent
    · apply p5_r6b hk room dc hws x R ra t g o j cv' (cs := cs) (v := v) (a6 := a5 + n6)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hreg
      · exact hom2 (.num (v : Int)) _ (by lia) hnL6 hnlf6 hpv6
      · exact hv6
      · lia
      · exact hnL6
      · exact hnlf6
      · exact hax6
      · exact hdx6.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 3, after the second `ps_skip_ws` (at `a3`): `:`, `ps_skip_ws`. -/
theorem p3_r6b {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (a1 a2 a3 : Nat)
    (hoc : OCont x.L cv' [] a1) (hca : cv' < a1) (hq2 : x.L[a1]? = some 0x22#8)
    (hps2 : parseStringRest (line (x.L.drop (a1 + 1))) = some (String.ofList cs, line (x.L.drop a2)))
    (hreg : Key.ofString (String.ofList cs) = .kRegular) (ha12 : a1 < a2) (ha23 : a2 ≤ a3)
    (hsk3 : skipWs (line (x.L.drop a2)) = line (x.L.drop a3))
    (ha3 : a3 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a3)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a3) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      cmpb $58, (%rdx)
      jne cl_reject
      leaq 1(%rdx), %rdi
      callq ps_skip_ws
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, -⟩ := hc0
  have hrd3 : RdOK s.regs.rdx.toBitVec 1 := by rw [hdx]; exact hrL.sub a3 1 (by lia)
  simp only [FMem]
  refine wpS_rd_r6b (a := x.base) (L := x.L) a3 .W8 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; lia) hdx (fun r3 => ?_)
  xrun hk
  · xend
    exact pg_give_r6b' h14 h15 hdf hkept (by r6b_drop hm)
  rename_i hq3
  have hcol : x.L[a3]? = some 0x3A#8 := byte_eq_r6b ha3 hq3
  have hnl4 : 0x0A#8 ∉ x.L.take (a3 + 1) := nolf_succ_pj hno hcol (by decide)
  simp only [PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a3 + 1) (by lia)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 (a3 + 1), x.L.drop (a3 + 1)⟩ : LineArgs) (frame := F4)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r6b hLA hnl4⟩
    show s.regs.rdx.toBitVec + 1#64 = _
    rw [hdx, addr_add_r6b]
  case hacc => exact rd_drop_r6b hrL (by lia)
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k5, hdx5, hk5, hnoK5, hsk5, -⟩ := ws_step_pj (by lia) hnl4 hres2
    have hom2 := (omem_key_pj hoc hps2 hq2 hsk3 hcol hsk5 hk5 hnoK5 ⟨ha12, ha23, by lia⟩).1
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a3 + 1) (by lia)]
      xent
    · apply p4_r6b hk room dc hws hnat x R ra t g o j cv' (cs := cs) (a5 := a3 + 1 + k5)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hreg
      · exact hom2
      · lia
      · exact hk5
      · exact hnoK5
      · exact hdx5.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 2, after `pi_key` (the key `regular` read up to `a2`): `ps_skip_ws`. -/
theorem p2_r6b {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (a1 a2 : Nat)
    (hoc : OCont x.L cv' [] a1) (hca : cv' < a1) (hq2 : x.L[a1]? = some 0x22#8)
    (hps2 : parseStringRest (line (x.L.drop (a1 + 1))) = some (String.ofList cs, line (x.L.drop a2)))
    (hreg : Key.ofString (String.ofList cs) = .kRegular) (ha12 : a1 < a2)
    (ha2 : a2 ≤ x.L.length) (hno : 0x0A#8 ∉ x.L.take a2)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a2) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $58, (%rdx)
      jne cl_reject
      leaq 1(%rdx), %rdi
      callq ps_skip_ws
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, -⟩ := hc0
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a2) ha2]
  xrun hk
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 a2, x.L.drop a2⟩ : LineArgs) (frame := F3)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdx, lineInv_drop_r6b hLA hno⟩
  case hacc => exact rd_drop_r6b hrL ha2
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k3, hdx3, hk3, hnoK3, hsk3, -⟩ := ws_step_pj ha2 hno hres2
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a2) ha2]
      xent
    · apply p3_r6b hk room dc hws hnat x R ra t g o j cv' (cs := cs) (a1 := a1) (a2 := a2) (a3 := a2 + k3)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hoc
      · exact hca
      · exact hq2
      · exact hps2
      · exact hreg
      · exact ha12
      · lia
      · exact hsk3
      · exact hk3
      · exact hnoK3
      · exact hdx3.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 1, after the first `ps_skip_ws` (at `a1`, past the `{`): `pi_key` on the HREG table. -/
theorem p1_r6b {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (a1 : Nat)
    (hoc : OCont x.L cv' [] a1) (hca : cv' < a1) (ha1 : a1 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a1)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a1) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      movq %rdx, %rdi
      leaq pg_line__hreg(%rip), %rsi
      movl $1, %edx
      callq pi_key
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $58, (%rdx)
      jne cl_reject
      leaq 1(%rdx), %rdi
      callq ps_skip_ws
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, -⟩ := hc0
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a1) (by lia)]
  xrun hk
  xcallHe hkey with (⟨x.base + BitVec.ofNat 64 a1, x.L.drop a1, PgTables.hregAddr, PgTables.hregW, 1⟩ :
    Key.Args) (frame := F2)
  case hd => lia
  case hmem =>
    simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PgTables.TabImg_def]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdx, lineInv_drop_r6b hLA hno, rfl, rfl, ?_, ?_⟩
    · show (1 : Nat) < 2 ^ 31; decide
    · show 4 * 1 ≤ PgTables.hregW.length; rw [PgTables.hregW_length]; decide
  case hacc =>
    refine ⟨rd_drop_r6b hrL (by lia), ?_⟩
    show RdOK PgTables.hregAddr (8 * PgTables.hregW.length)
    rw [PgTables.hregW_length]; exact hla.2.2.2.2.2.1.2.2.2.2
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6b' h14 h15 hkept hends (by r6b_drop hm')))
  case hret =>
    intro s2 hres2
    obtain ⟨n2, cs, r2, hdx2, -, hr2, hn2, hnl2, hnlf2, hq2, hps2, -, hlet, hl15, hpk⟩ :=
      key_step_pj (L := x.L) (a := a1) rfl (by lia) hno hres2
    have hreg := hreg_pk hr2 hlet hl15 hpk
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [Key.keyC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        PgTables.TabImg_def, Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a1) (by lia)]
      xent
    · apply p2_r6b hk room dc hws hnat x R ra t g o j cv' (cs := cs) (a1 := a1) (a2 := a1 + n2)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hoc
      · exact hca
      · exact hq2
      · exact hps2
      · exact hreg
      · lia
      · exact hnl2
      · exact hnlf2
      · exact hdx2.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- The region `ohobj` (`pg_line__ohobj`): the hints object `{"regular": n}` of a `def` payload, to `oafter`. -/
theorem r_ohobj' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws")) (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.ohobj g o j cv') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩,
    hvk, h13⟩ := hpre
  have hc : HC_r6b dc x t g o j cv' s :=
    ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, hom, hcc, hat, hs16, hvk, h13⟩
  have hcvl : cv' < x.L.length := hat.1
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]; exact hrL.sub cv' 1 (by lia)
  simp only [FMem] at hmem ⊢
  refine wpS_rd_r6b (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec) (by xent)
    (by simp only [Width.bytes]; lia) hdi (fun r0 => ?_)
  xrun hk
  · xend
    exact pg_give_r6b' h14 h15 hdf hkept (by r6b_drop hm)
  rename_i hq
  have hq' : x.L[cv']? = some 0x7B#8 := byte_eq_r6b hcvl hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hat.2.1 hq' (by decide)
  simp only [PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := cv' + 1) (by lia)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1)⟩ : LineArgs) (frame := F1)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r6b hLA hnl1⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_add_r6b]
  case hacc => exact rd_drop_r6b hrL (by lia)
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 hres1
    obtain ⟨k1, hdx1, hk1, hnoK1, hsk1, -⟩ := ws_step_pj (by lia) hnl1 hres1
    have hoc := ocont_open_pj hq' hsk1
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := cv' + 1) (by lia)]
      xent
    · apply p1_r6b hk room dc hws hnat hkey x R ra t g o j cv' (a1 := cv' + 1 + k1)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hoc
      · lia
      · exact hk1
      · exact hnoK1
      · exact hdx1.trans (addr_add_r6b _ _ _)

end ConLecheX86.F2.Prove.F1.Gap.PgL
