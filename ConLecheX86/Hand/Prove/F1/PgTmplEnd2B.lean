import ConLecheX86.Hand.Prove.F1.PgTmplConstJB
import ConLecheX86.Hand.Prove.F1.PgTmplThmJB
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

def wiThm (wi : LImg) (N T V : Nat) (as ps : List Nat) (f : BitVec 64) : LImg :=
  { wi with
    lr := [19#64, 0#64, BitVec.ofNat 64 N, wi.c.LA.b, BitVec.ofNat 64 ps.length, BitVec.ofNat 64 T,
      BitVec.ofNat 64 V, 0#64, 0#64, 0#64, 0#64, 0#64],
    c := { wi.c with
      fuel := f, LA := { wi.c.LA with W := NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps, n := ps.length } } }

/-- The cells `wi` with LREC `lr'`, the fuel word `f`, LISTBUF's words `W'` and its top `n`. -/
def wiSet (wi : LImg) (lr' : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat) : LImg :=
  { wi with lr := lr', c := { wi.c with fuel := f, LA := { wi.c.LA with W := W', n := n } } }

omit [XHost] in
theorem wiThm_set (wi : LImg) (N T Vv : Nat) (as ps : List Nat) (f : BitVec 64) :
    wiThm wi N T Vv as ps f = wiSet (wiZ wi) [19#64, 0#64, BitVec.ofNat 64 N, wi.c.LA.b, BitVec.ofNat 64 ps.length,
      BitVec.ofNat 64 T, BitVec.ofNat 64 Vv, 0#64, 0#64, 0#64, 0#64, 0#64] f
      (NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps) ps.length := rfl

/-- The image facts stand for the cells with a new LREC of 12 words, fuel word, LISTBUF words of the same count
and a top within them. -/
theorem pok_set_te {x : RArgs V cap pre} {p : PState} {wi : LImg} {lr' : List (BitVec 64)} {f : BitVec 64}
    {W' : List (BitVec 64)} {n : Nat} (h : POK V (W cap pre) p (qw V cap pre x wi)) (hl : lr'.length = 12)
    (hW : W'.length = wi.c.LA.W.length) (hn : n ≤ W'.length) :
    POK V (W cap pre) p (qw V cap pre x (wiSet wi lr' f W' n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (wiSet wi lr' f W' n).c.OK := by
    obtain ⟨⟨_, a2⟩, a3⟩ := h4.areas
    refine ⟨⟨hn, ?_⟩, a3⟩
    show wi.c.LA.b.toNat + 8 * W'.length < 2 ^ 64
    rw [hW]; exact a2
  have hw32 : (wiSet wi lr' f W' n).c.LA.W.length < 2 ^ 32 := by
    show W'.length < 2 ^ 32
    rw [hW]; exact h4.lw32
  exact ⟨h1, h2, h3, { h4 with lr := hl, areas := ha, lw32 := hw32 }⟩

/-- The access facts stand for the same cells. -/
theorem pacc_set_te {x : RArgs V cap pre} {B S : BitVec 64} {wi : LImg} {lr' : List (BitVec 64)}
    {f : BitVec 64} {W' : List (BitVec 64)} {n : Nat} (h : PAcc V (W cap pre) B S (qw V cap pre x wi))
    (hW : W'.length = wi.c.LA.W.length) : PAcc V (W cap pre) B S (qw V cap pre x (wiSet wi lr' f W' n)) := by
  obtain ⟨h1, h2, h3, h4, a1, ⟨o1, o2, ⟨la1, la2⟩, o4⟩, a3⟩ := h
  refine ⟨h1, h2, h3, h4, a1, ⟨o1, o2, ⟨?_, la2⟩, o4⟩, a3⟩
  show WrOK wi.c.LA.b (8 * W'.length)
  rw [hW]; exact la1

omit [XHost] in
theorem put_len_te (LW : List (BitVec 64)) (top : Nat) (xs : List Nat) (h : top + xs.length ≤ LW.length) :
    (NatList.put LW top xs).length = LW.length := by
  show (LW.take top ++ xs.map (BitVec.ofNat 64) ++ LW.drop (top + xs.length)).length = _
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

omit [XHost] in
theorem put0_take_te (LW : List (BitVec 64)) (xs : List Nat) :
    ((NatList.put LW 0 xs).drop 0).take xs.length = xs.map (BitVec.ofNat 64) := by
  show ((LW.take 0 ++ xs.map (BitVec.ofNat 64) ++ LW.drop (0 + xs.length)).drop 0).take xs.length = _
  rw [List.take_zero, List.nil_append, List.drop_zero]
  exact List.take_left' (List.length_map _)

omit [XHost] in
theorem ofNat_toNat_te {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [XHost] in
/-- LREC and LISTBUF of `wiThm` stand for the theorem `N` with the level parameters `ps`, the type `T`, the
value `Vv`. -/
theorem plat_thm_te (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (N T Vv : Nat) (as ps : List Nat)
    (f : BitVec 64) (hN : N < 2 ^ 64) (hT : T < 2 ^ 64) (hV : Vv < 2 ^ 64) (hps : ∀ v ∈ ps, v < 2 ^ 64)
    (hpl : ps.length < 2 ^ 64) :
    PlAt base L (wiThm wi N T Vv as ps f) (wiThm wi N T Vv as ps f).lr (.decl (.thm ⟨N, ps, T⟩ Vv)) := by
  simp only [PlAt, CVAt, NatsAt]
  refine ⟨rfl, ⟨ofNat_toNat_te hN, ⟨ofNat_toNat_te hpl, hps, 0, ?_, ?_, put0_take_te _ ps⟩, ofNat_toNat_te hT⟩,
    ofNat_toNat_te hV⟩
  · show wi.c.LA.b = wi.c.LA.b + BitVec.ofNat 64 (8 * 0)
    simp
  · show 0 + ps.length ≤ ps.length
    omega

def wiConst (wi : LImg) (N I : Nat) (us : List Nat) (f : BitVec 64) : LImg :=
  { wi with
    lr := [9#64, BitVec.ofNat 64 I, BitVec.ofNat 64 N, wi.c.LA.b, BitVec.ofNat 64 us.length, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64],
    c := { wi.c with fuel := f, LA := { wi.c.LA with W := NatList.put wi.c.LA.W 0 us, n := us.length } } }

omit [XHost] in
theorem wiConst_set (wi : LImg) (N I : Nat) (us : List Nat) (f : BitVec 64) :
    wiConst wi N I us f = wiSet (wiZ wi) [9#64, BitVec.ofNat 64 I, BitVec.ofNat 64 N, wi.c.LA.b,
      BitVec.ofNat 64 us.length, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] f (NatList.put wi.c.LA.W 0 us)
      us.length := rfl

omit [XHost] in
/-- LREC and LISTBUF of `wiConst` stand for the constant `N` with the levels `us`. -/
theorem plat_const_te (base : BitVec 64) (L : List (BitVec 8)) (wi : LImg) (N I : Nat) (us : List Nat)
    (f : BitVec 64) (hN : N < 2 ^ 64) (hus : ∀ v ∈ us, v < 2 ^ 64) (hul : us.length < 2 ^ 64) :
    PlAt base L (wiConst wi N I us f) (wiConst wi N I us f).lr (.expr (.const N us)) := by
  simp only [PlAt, NatsAt]
  refine ⟨rfl, ofNat_toNat_te hN, ofNat_toNat_te hul, hus, 0, ?_, ?_, put0_take_te _ us⟩
  · show wi.c.LA.b = wi.c.LA.b + BitVec.ofNat 64 (8 * 0)
    simp
  · show 0 + us.length ≤ us.length
    omega

theorem tconst_end_tc {dc : Nat} {x : RArgs V cap pre} {t s : MachineData} {wi : LImg}
    {w16 w24 f : BitVec 64} {N I : Nat} {us : List Nat} {a b c : Nat}
    (hfr : FRegs V cap pre dc x t s) (hzi : ZImg V cap pre x t (wiZ wi)) (hfirst : x.fl = 0)
    (h12 : s.regs.r12.toBitVec = 3#64) (hbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c)
    (h0 : Win (bytesU x.L) 0 [123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58])
    (ha : 17 < a)
    (hN : parseValue (line (x.L.drop 17)) = some (.num (N : Int), line (x.L.drop a)))
    (hNs : skipWs (line (x.L.drop 17)) = line (x.L.drop 17))
    (h1 : Win (bytesU x.L) a [44, 34, 117, 115, 34, 58, 91]) (hab : a + 6 < b)
    (hU : parseValue (line (x.L.drop (a + 6))) = some (.arr (us.map NatList.numJ), line (x.L.drop b)))
    (h2 : Win (bytesU x.L) b [125, 44, 34, 105, 101, 34, 58]) (hbc : b + 7 < c)
    (hI : parseValue (line (x.L.drop (b + 7))) = some (.num (I : Int), line (x.L.drop c)))
    (hIs : skipWs (line (x.L.drop (b + 7))) = line (x.L.drop (b + 7)))
    (h3 : Win (bytesU x.L) c [125]) (hnl : 0x0A#8 ∉ x.L.take c)
    (hN19 : N < 10 ^ 19) (hI19 : I < 10 ^ 19) (hus19 : ∀ v ∈ us, v < 10 ^ 19)
    (husl : us.length ≤ wi.c.LA.W.length) (hf : f.toNat ≤ wi.c.fuel.toNat) :
    LAll V cap pre dc x t
        ⟨c, [("const", .obj [("name", .num (N : Int)), ("us", .arr (us.map NatList.numJ))]), ("ie", .num (I : Int))],
          some (.ie, I), .expr (.const N us), wiConst wi N I us f, w16, w24⟩ s ∧
      LContA x.L [("const", .obj [("name", .num (N : Int)), ("us", .arr (us.map NatList.numJ))]),
        ("ie", .num (I : Int))] c ∧
      skipWs (line (x.L.drop c)) = line (x.L.drop c) ∧ c ≤ c ∧ c < x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧
      s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c := by
  obtain ⟨hpok, hpacc, hkc⟩ := hzi
  obtain ⟨hcont, hws, hlt⟩ := tconst_json_tc h0 ha hN hNs h1 hab hU h2 hbc hI hIs h3 hnl
  have h64 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  have hw32 : wi.c.LA.W.length < 2 ^ 32 := hpok.2.2.2.lw32
  have hWl : (NatList.put wi.c.LA.W 0 us).length = wi.c.LA.W.length := put_len_te _ 0 us (by omega)
  refine ⟨⟨hfr, ⟨?_, ?_, tconst_dec_tc N I us, ⟨fun _ _ => ?_, fun h => by simp at h⟩, hlt, hnl, ?_⟩, ?_, ?_⟩,
    hcont, hws, Nat.le_refl _, hlt, hnl, hbx⟩
  · show POK V (W cap pre) x.p (qw V cap pre x (wiConst wi N I us f))
    rw [wiConst_set]
    exact pok_set_te hpok rfl hWl (by rw [hWl]; exact husl)
  · show PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (qw V cap pre x (wiConst wi N I us f))
    rw [wiConst_set]
    exact pacc_set_te hpacc hWl
  · show (BitVec.ofNat 64 I).toNat = I
    exact ofNat_toNat_te (by omega)
  · exact ⟨⟨⟨hkc.1.1.1, hkc.1.1.2.1, Nat.le_trans hf hkc.1.1.2.2⟩, hkc.1.2.1, hkc.1.2.2⟩, hkc.2⟩
  · exact plat_const_te x.base x.L wi N I us f (by omega) (fun v hv => Nat.lt_trans (hus19 v hv) h64) (by omega)
  · show s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode (some (.ie, I)) + 256 * x.fl)
    rw [h12, hfirst]
    rfl

theorem tthm_end_tc {dc : Nat} {x : RArgs V cap pre} {t s : MachineData} {wi : LImg}
    {w16 w24 f : BitVec 64} {N T Vv : Nat} {as ps : List Nat} {a b c d e : Nat}
    (hfr : FRegs V cap pre dc x t s) (hzi : ZImg V cap pre x t (wiZ wi)) (hfirst : x.fl = 0)
    (h12 : s.regs.r12.toBitVec = 0#64) (hbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (e + 1))
    (h0 : Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91])
    (ha : 14 < a)
    (hA : parseValue (line (x.L.drop 14)) = some (.arr (as.map NatList.numJ), line (x.L.drop a)))
    (h1 : Win (bytesU x.L) a [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91])
    (hab : a + 15 < b)
    (hP : parseValue (line (x.L.drop (a + 15))) = some (.arr (ps.map NatList.numJ), line (x.L.drop b)))
    (h2 : Win (bytesU x.L) b [44, 34, 110, 97, 109, 101, 34, 58]) (hbc : b + 8 < c)
    (hN : parseValue (line (x.L.drop (b + 8))) = some (.num (N : Int), line (x.L.drop c)))
    (hNs : skipWs (line (x.L.drop (b + 8))) = line (x.L.drop (b + 8)))
    (h3 : Win (bytesU x.L) c [44, 34, 116, 121, 112, 101, 34, 58]) (hcd : c + 8 < d)
    (hT : parseValue (line (x.L.drop (c + 8))) = some (.num (T : Int), line (x.L.drop d)))
    (hTs : skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)))
    (h4 : Win (bytesU x.L) d [44, 34, 118, 97, 108, 117, 101, 34, 58]) (hde : d + 9 < e)
    (hV : parseValue (line (x.L.drop (d + 9))) = some (.num (Vv : Int), line (x.L.drop e)))
    (hVs : skipWs (line (x.L.drop (d + 9))) = line (x.L.drop (d + 9)))
    (h5 : Win (bytesU x.L) e [125, 125]) (hnl : 0x0A#8 ∉ x.L.take e)
    (hN19 : N < 10 ^ 19) (hT19 : T < 10 ^ 19) (hV19 : Vv < 10 ^ 19) (hps19 : ∀ v ∈ ps, v < 10 ^ 19)
    (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length)
    (hf : f.toNat ≤ wi.c.fuel.toNat) :
    LAll V cap pre dc x t
        ⟨e + 1, [("thm", .obj [("all", .arr (as.map NatList.numJ)), ("levelParams", .arr (ps.map NatList.numJ)),
            ("name", .num (N : Int)), ("type", .num (T : Int)), ("value", .num (Vv : Int))])],
          none, .decl (.thm ⟨N, ps, T⟩ Vv), wiThm wi N T Vv as ps f, w16, w24⟩ s ∧
      LContA x.L [("thm", .obj [("all", .arr (as.map NatList.numJ)), ("levelParams", .arr (ps.map NatList.numJ)),
            ("name", .num (N : Int)), ("type", .num (T : Int)), ("value", .num (Vv : Int))])] (e + 1) ∧
      skipWs (line (x.L.drop (e + 1))) = line (x.L.drop (e + 1)) ∧ e + 1 ≤ e + 1 ∧ e + 1 < x.L.length ∧
      0x0A#8 ∉ x.L.take (e + 1) ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (e + 1) := by
  obtain ⟨hpok, hpacc, hkc⟩ := hzi
  obtain ⟨hcont, hws, hnl1, hlt⟩ :=
    tthm_json_th h0 ha hA h1 hab hP h2 hbc hN hNs h3 hcd hT hTs h4 hde hV hVs h5 hnl
  have h64 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  have hw32 : wi.c.LA.W.length < 2 ^ 32 := hpok.2.2.2.lw32
  have hWa : (NatList.put wi.c.LA.W 0 as).length = wi.c.LA.W.length := put_len_te _ 0 as (by omega)
  have hWl : (NatList.put (NatList.put wi.c.LA.W 0 as) 0 ps).length = wi.c.LA.W.length := by
    rw [put_len_te _ 0 ps (by omega), hWa]
  refine ⟨⟨hfr, ⟨?_, ?_, tthm_dec_th N T Vv as ps, ⟨fun h => by simp at h, fun _ => rfl⟩, hlt, hnl1, ?_⟩, ?_, ?_⟩,
    hcont, hws, Nat.le_refl _, hlt, hnl1, hbx⟩
  · show POK V (W cap pre) x.p (qw V cap pre x (wiThm wi N T Vv as ps f))
    rw [wiThm_set]
    exact pok_set_te hpok rfl hWl (by rw [hWl]; exact hpsl)
  · show PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (qw V cap pre x (wiThm wi N T Vv as ps f))
    rw [wiThm_set]
    exact pacc_set_te hpacc hWl
  · exact ⟨⟨⟨hkc.1.1.1, hkc.1.1.2.1, Nat.le_trans hf hkc.1.1.2.2⟩, hkc.1.2.1, hkc.1.2.2⟩, hkc.2⟩
  · exact plat_thm_te x.base x.L wi N T Vv as ps f (by omega) (by omega) (by omega)
      (fun v hv => Nat.lt_trans (hps19 v hv) h64) (by omega)
  · show s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode none + 256 * x.fl)
    rw [h12, hfirst]
    rfl

/-- The statement matches `LendH`'s premise. -/
example {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop}
    (hlend : LendH V cap pre dc x R ra t T) (g : LS) (c : Nat)
    (h : LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧ skipWs (line (x.L.drop g.c)) = line (x.L.drop c) ∧
      g.c ≤ c ∧ c < x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c)
    (hm : Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "pg_line__end") s T := hlend g c s h hm

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
