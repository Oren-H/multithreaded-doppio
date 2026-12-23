import ConLecheX86.F2.Prove.PinsC16.OpSpec
import ConLecheX86.F2.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.PinsC16.StrSpec
import ConLecheX86.F2.Prove.Pins.Ref
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86Text.Pins1b
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.Op

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1 (GiveUpAt GiveUp bytesU line LineInv rd_at)

namespace ConLecheX86.F2.Prove.PinsC16.Op
open_if_ns ConLecheX86.Prove.PinsC16.Op
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes OpArgs OpRes PinTabs PinTabsAcc ReadsOp StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf opBlock pnBlobC pnDumpC pnEntryC pnIdnameC pnOpC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open_if_ns ConLecheX86.F2.Prove.Pins

set_option maxRecDepth 8192 in
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.pn_op := by rfl

/-- The type pin's step of M6's `opH` (the function `opH` maps over `typePins`). -/
noncomputable def tpH (anonH lzH : Handle) : String × PBlob → SB (Handle × Handle)
  | (s, bl) => do
    let n ← need (nameOfStr s)
    let hn ← nameHMkF2 n
    let hb ← blobHF2 anonH lzH bl
    pure (hn, hb)

def ob (x : OpArgs) : Nat := opBlock (fieldAt.getD x.j 0)

def Outside (x : OpArgs) (rws : List (BitVec 64)) : Prop :=
  rws.length = 256 ∧ ∀ q, (q < ob x ∨ ob x + 16 ≤ q) → rws.getD q 0 = x.rws.getD q 0

/-- The header read, then the pin blob, which M6 interns to `hp` (store `st1`). -/
def PinPart (x : OpArgs) (hdr lsPin : Lines) (pin : PBlob) (hp : Handle) (st1 : Store) : Prop :=
  ConLecheX86.Prove.PinsC16.Op.HdrLines x.j hdr ∧ Reads rdBlob lsPin pin ∧ blobHF2 x.b.anonH x.b.lzH pin x.b.st = some (hp, st1)

def PrfWords (x : OpArgs) (rws : List (BitVec 64)) (hp : Handle) (hprf : List Handle) : Prop :=
  Outside x rws ∧ rws.getD (ob x) 0 = BitVec.ofNat 64 hp ∧
    ∀ i (hi : i < hprf.length), rws.getD (ob x + 4 + i) 0 = BitVec.ofNat 64 hprf[i]

def TpWords (x : OpArgs) (rws : List (BitVec 64)) (hp : Handle) (hprf : List Handle)
    (htps : List (Handle × Handle)) : Prop :=
  PrfWords x rws hp hprf ∧ rws.getD (ob x + 1) 0 = BitVec.ofNat 64 hprf.length ∧
    ∀ i (hi : i < htps.length), rws.getD (ob x + 12 + i) 0 = pack htps[i].1 htps[i].2

/-! ## The tables at `j` (pure) -/

/-! ## The other literals (pure) -/

/-! ## Lines from the readers' facts (pure) -/

theorem rdStrLine_of {pre post : String} {B : List UInt8} {s : String}
    (h : rdStr (B ++ lit post) = some (s, lit post)) : rdStrLine pre post (lit pre ++ (B ++ lit post)) = some s := by
  simp only [rdStrLine, Option.bind_eq_bind, ConLecheX86.F2.Prove.Pins.Ref.strip_app, Option.bind_some, h, beq_self_eq_true, ite_true]

/-- **The header of op object `j`**: the header literal, the pin's name, `,` LF `"proofsName":`, the proofs'
name, `,` LF `"pin":` LF read by the machine are M6's five header lines. -/
theorem hdr_ok {L : List (BitVec 8)} {j c1 c3 n1 n2 k1 k2 : Nat} {s1 s2 : String} (hj : j < 11)
    (hc1 : c1 = hlenAt.getD j 0)
    (h0 : L.take c1 = (Tabs.opLits.drop (hoffAt.getD j 0)).take (hlenAt.getD j 0))
    (hs1 : rdStr (line ((L.drop c1).take k1)) = some (s1, (line ((L.drop c1).take k1)).drop n1))
    (hno1 : 0x0A#8 ∉ ((L.drop c1).take k1).take n1) (hn1 : n1 ≤ k1)
    (h8 : (L.drop (c1 + n1)).take 15 = (Tabs.opLits.drop 238).take 15) (hk1 : n1 + 15 ≤ k1)
    (hL1 : c1 + k1 ≤ L.length) (hc3 : c3 = c1 + n1 + 15)
    (hs2 : rdStr (line ((L.drop c3).take k2)) = some (s2, (line ((L.drop c3).take k2)).drop n2))
    (hno2 : 0x0A#8 ∉ ((L.drop c3).take k2).take n2) (hn2 : n2 ≤ k2)
    (h9 : (L.drop (c3 + n2)).take 9 = (Tabs.opLits.drop 253).take 9) (hk2 : n2 + 9 ≤ k2)
    (hL2 : c3 + k2 ≤ L.length) :
    ∃ hdr, ConLecheX86.Prove.PinsC16.Op.HdrLines j hdr ∧ LinesAt L (c3 + n2 + 9) hdr := by
  subst hc3
  obtain ⟨r1, hb1, hl1⟩ := ConLecheX86.Prove.PinsC16.Op.str_parts (P := [44]) hs1 hno1 hn1 h8 ConLecheX86.Prove.PinsC16.Op.lit8_b nolf_misc.2.2.2.2.2.2 hk1 hL1
  obtain ⟨r2, hb2, hl2⟩ := ConLecheX86.Prove.PinsC16.Op.str_parts (P := [44]) hs2 hno2 hn2 h9 ConLecheX86.Prove.PinsC16.Op.lit9_b nolf_misc.2.2.2.2.2.2 hk2 hL2
  refine ⟨[lit "\x7b", ConLecheX86.Prove.PinsC16.Op.l1At j, lit "\"pinName\":" ++ (bytesU ((L.drop c1).take n1) ++ lit ","),
    lit "\"proofsName\":" ++ (bytesU ((L.drop (c1 + n1 + 15)).take n2) ++ lit ","), lit "\"pin\":"],
    ⟨_, _, _, s1, s2, rfl, (ConLecheX86.Prove.PinsC16.Op.hdr_l1 hj).1, rdStrLine_of (by rw [ConLecheX86.Prove.PinsC16.Op.lit_comma]; exact r1),
      rdStrLine_of (by rw [ConLecheX86.Prove.PinsC16.Op.lit_comma]; exact r2)⟩, by omega, ?_, ?_⟩
  · rw [List.take_add, List.take_add, List.take_add, List.take_add, h0, h8, h9]
    simp only [bytesU_append, ConLecheX86.Prove.PinsC16.Op.hdr_lit hj, ConLecheX86.Prove.PinsC16.Op.lit8_b, ConLecheX86.Prove.PinsC16.Op.lit9_b, flat_cons, flat_nil, ConLecheX86.Prove.PinsC16.Op.lit_comma, ConLecheX86.Prove.PinsC16.Op.lit_lbrace,
      List.append_assoc, List.cons_append, List.nil_append]
  · obtain ⟨m1, m2, -, -, m5, m6, m7⟩ := ConLecheX86.Prove.PinsC16.Op.nolf_misc
    simp only [noLF_cons, noLF_nil, and_true, ConLecheX86.Prove.PinsC16.Op.lit_comma]
    exact ⟨m6, (ConLecheX86.Prove.PinsC16.Op.hdr_l1 hj).2, ConLecheX86.Prove.PinsC16.Op.ten_not_mem_append m1 (ConLecheX86.Prove.PinsC16.Op.ten_not_mem_append hb1 m7),
      ConLecheX86.Prove.PinsC16.Op.ten_not_mem_append m2 (ConLecheX86.Prove.PinsC16.Op.ten_not_mem_append hb2 m7), m5⟩

/-- **A type pin's name line**: `{"name":`, the name `pn_idname` read, `,"type":` LF are M6's line, read by
`rdStrLine`. -/
theorem tp_line {L : List (BitVec 8)} {c n k : Nat} {s : String} {ls : Lines} (h0 : LinesAt L c ls)
    (h13 : (L.drop c).take 8 = (Tabs.opLits.drop 291).take 8)
    (hs : rdStr (line ((L.drop (c + 8)).take k)) = some (s, (line ((L.drop (c + 8)).take k)).drop n))
    (hno : 0x0A#8 ∉ ((L.drop (c + 8)).take k).take n) (hn : n ≤ k)
    (h14 : (L.drop (c + 8 + n)).take 9 = (Tabs.opLits.drop 299).take 9) (hk : n + 9 ≤ k)
    (hL : c + 8 + k ≤ L.length) :
    ∃ l, rdStrLine "\x7b\"name\":" ",\"type\":" l = some s ∧ LinesAt L (c + 8 + n + 9) (ls ++ [l]) := by
  obtain ⟨r, hb, hl⟩ := ConLecheX86.Prove.PinsC16.Op.str_parts (P := lit ",\"type\":") (Q := []) hs hno hn h14 ConLecheX86.Prove.PinsC16.Op.lit14_b
    nolf_misc.2.2.2.1 hk hL
  refine ⟨lit "\x7b\"name\":" ++ (bytesU ((L.drop (c + 8)).take n) ++ lit ",\"type\":"), rdStrLine_of r, ?_⟩
  have e : c + 8 + n + 9 = c + (8 + n + 9) := by omega
  rw [e]
  refine ConLecheX86.Prove.PinsC16.Op.linesAt_lit h0 rfl ?_ ?_ (by omega)
  · rw [List.take_add, List.take_add, h13, List.drop_drop, List.drop_drop, show c + (8 + n) = c + 8 + n by omega,
      h14, bytesU_append, bytesU_append,
      ConLecheX86.Prove.PinsC16.Op.lit13_b, ConLecheX86.Prove.PinsC16.Op.lit14_b]
    simp only [flat_cons, flat_nil, List.append_assoc]
  · rw [noLF_cons]
    exact ⟨ConLecheX86.Prove.PinsC16.Op.ten_not_mem_append nolf_misc.2.2.1 (ConLecheX86.Prove.PinsC16.Op.ten_not_mem_append hb nolf_misc.2.2.2.1), noLF_nil⟩

/-! ## M6's interning, step by step (pure) -/

theorem tpH_eq {anonH lzH : Handle} {s : String} {bl : PBlob} {st st1 st2 : Store} {nm : ConLeche.Name}
    {hn hb : Handle} (h1 : nameOfStr s = some nm) (h2 : nameHMkF2 nm st = some (hn, st1))
    (h3 : blobHF2 anonH lzH bl st1 = some (hb, st2)) : tpH anonH lzH (s, bl) st = some ((hn, hb), st2) := by
  simp only [tpH]
  rw [sb_bind_of (a := nm) (st1 := st) (by rw [h1]; rfl), sb_bind_of h2, sb_bind_of h3]
  rfl

theorem opH_eq {anonH lzH : Handle} {o : POp} {st st1 st2 st3 : Store} {hp : Handle} {hprf : List Handle}
    {htps : List (Handle × Handle)} (hcap : o.proofs.length ≤ 8 ∧ o.typePins.length ≤ 4)
    (h1 : blobHF2 anonH lzH o.pin st = some (hp, st1)) (h2 : o.proofs.mapM (blobHF2 anonH lzH) st1 = some (hprf, st2))
    (h3 : o.typePins.mapM (tpH anonH lzH) st2 = some (htps, st3)) :
    opHMkF2 anonH lzH o st = some (⟨o.op, hp, hprf, htps⟩, st3) := by
  simp only [opHMkF2]
  rw [sb_bind_of (a := ()) (st1 := st) (by simp [need, maxProofs, maxTypePins, hcap]; rfl), sb_bind_of h1,
    sb_bind_of h2]
  rw [sb_bind_of (a := htps) (st1 := st3) (by rw [← h3]; rfl)]
  rfl

/-- A name handle lies below the store's capacity. -/
theorem nameH_lt {n : ConLeche.Name} {st st' : Store} {h : Handle} (hwf : st.WF) (he : nameHMkF2 n st = some (h, st')) :
    h < 2 ^ 32 := by
  obtain ⟨w', -, hd⟩ := ConLecheX86.Link.encodeNMk_specF2 hwf he
  have hs := ConLecheX86.Link.isSome_nodes_of_decodeN (st := st') (c := h) (by rw [hd]; rfl)
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.1 hs
  have := w'.lt_top hent
  have := w'.top_le
  have := w'.cap_le
  simp only [Handle] at *
  omega

theorem getD_set_ne2 {ws : List (BitVec 64)} {q q' : Nat} {v : BitVec 64} (h : q ≠ q') :
    (ws.set q v).getD q' 0 = ws.getD q' 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-! ## The op block's words (pure) -/

theorem ob_le {x : OpArgs} (hj : x.j < 11) : ob x + 16 ≤ 192 := by
  have := (ConLecheX86.Prove.PinsC16.Op.tab_bounds hj).2.2
  simp only [ob, opBlock]
  omega

theorem outside_set {x : OpArgs} {rws : List (BitVec 64)} {q : Nat} {v : BitVec 64} (hw : Outside x rws)
    (hq1 : ob x ≤ q) (hq2 : q < ob x + 16) : Outside x (rws.set q v) :=
  ⟨by rw [List.length_set]; exact hw.1, fun q' hq' => by rw [getD_set_ne2 (by omega)]; exact hw.2 q' hq'⟩

theorem prfWords_pin {x : OpArgs} {hp : Handle} (hj : x.j < 11) (hl : x.rws.length = 256) :
    PrfWords x (x.rws.set (ob x) (BitVec.ofNat 64 hp)) hp [] := by
  have := ob_le hj
  refine ⟨⟨by rw [List.length_set, hl], fun q hq => getD_set_ne2 (by omega)⟩, ConLecheX86.Prove.PinsC16.Op.getD_set_eq (by omega), ?_⟩
  intro i hi
  exact absurd hi (by simp)

theorem prfWords_snoc {x : OpArgs} {rws : List (BitVec 64)} {hp h : Handle} {hprf : List Handle}
    (hj : x.j < 11) (hw : PrfWords x rws hp hprf) (hn : hprf.length < 8) :
    PrfWords x (rws.set (ob x + 4 + hprf.length) (BitVec.ofNat 64 h)) hp (hprf ++ [h]) := by
  have := ob_le hj
  have hl := hw.1.1
  refine ⟨outside_set hw.1 (by omega) (by omega), by rw [getD_set_ne2 (by omega)]; exact hw.2.1, ?_⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i hprf.length with h1 | h1
  · rw [getD_set_ne2 (by omega), List.getElem_append_left h1]
    exact hw.2.2 i h1
  · have e : i = hprf.length := by omega
    subst e
    rw [ConLecheX86.Prove.PinsC16.Op.getD_set_eq (by omega), List.getElem_append_right (by omega)]
    simp

theorem tpWords_init {x : OpArgs} {rws : List (BitVec 64)} {hp : Handle} {hprf : List Handle}
    (hj : x.j < 11) (hw : PrfWords x rws hp hprf) (_hn : hprf.length ≤ 8) :
    TpWords x (rws.set (ob x + 1) (BitVec.ofNat 64 hprf.length)) hp hprf [] := by
  have := ob_le hj
  have hl := hw.1.1
  refine ⟨⟨outside_set hw.1 (by omega) (by omega), by rw [getD_set_ne2 (by omega)]; exact hw.2.1, ?_⟩,
    ConLecheX86.Prove.PinsC16.Op.getD_set_eq (by omega), ?_⟩
  · intro i hi
    rw [getD_set_ne2 (by omega)]
    exact hw.2.2 i hi
  · intro i hi
    exact absurd hi (by simp)

theorem tpWords_snoc {x : OpArgs} {rws : List (BitVec 64)} {hp : Handle} {hprf : List Handle}
    {htps : List (Handle × Handle)} {p : Handle × Handle} (hj : x.j < 11) (hw : TpWords x rws hp hprf htps)
    (hn : hprf.length ≤ 8) (hi : htps.length < 4) :
    TpWords x (rws.set (ob x + 12 + htps.length) (pack p.1 p.2)) hp hprf (htps ++ [p]) := by
  have := ob_le hj
  have hl := hw.1.1.1
  refine ⟨⟨outside_set hw.1.1 (by omega) (by omega), by rw [getD_set_ne2 (by omega)]; exact hw.1.2.1, ?_⟩,
    by rw [getD_set_ne2 (by omega)]; exact hw.2.1, ?_⟩
  · intro i hi
    rw [getD_set_ne2 (by omega)]
    exact hw.1.2.2 i hi
  · intro i hi'
    simp only [List.length_append, List.length_singleton] at hi'
    rcases Nat.lt_or_ge i htps.length with h1 | h1
    · rw [getD_set_ne2 (by omega), List.getElem_append_left h1]
      exact hw.2.2 i h1
    · have e : i = htps.length := by omega
      subst e
      rw [ConLecheX86.Prove.PinsC16.Op.getD_set_eq (by omega), List.getElem_append_right (by omega)]
      simp

theorem opBlock_of {x : OpArgs} {rws : List (BitVec 64)} {hp : Handle} {hprf : List Handle}
    {htps : List (Handle × Handle)} (hj : x.j < 11) (hw : TpWords x rws hp hprf htps) (hn : hprf.length ≤ 8)
    (hi : htps.length ≤ 4) :
    OpBlockOK (rws.set (ob x + 2) (BitVec.ofNat 64 htps.length)) (opBlock (fieldAt.getD x.j 0)) hp hprf htps ∧
      (rws.set (ob x + 2) (BitVec.ofNat 64 htps.length)).length = 256 ∧
      (∀ q, (q < opBlock (fieldAt.getD x.j 0) ∨ opBlock (fieldAt.getD x.j 0) + 16 ≤ q) →
        (rws.set (ob x + 2) (BitVec.ofNat 64 htps.length)).getD q 0 = x.rws.getD q 0) := by
  have := ob_le hj
  have hl := hw.1.1.1
  have ho := outside_set (q := ob x + 2) (v := BitVec.ofNat 64 htps.length) hw.1.1 (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_, hn, hi, ?_, ?_⟩, ho.1, ho.2⟩
  · show (rws.set (ob x + 2) _).getD (ob x) 0 = _
    rw [getD_set_ne2 (by omega)]; exact hw.1.2.1
  · show (rws.set (ob x + 2) _).getD (ob x + 1) 0 = _
    rw [getD_set_ne2 (by omega)]; exact hw.2.1
  · show (rws.set (ob x + 2) _).getD (ob x + 2) 0 = _
    rw [ConLecheX86.Prove.PinsC16.Op.getD_set_eq (by omega)]
  · intro i hi'
    show (rws.set (ob x + 2) _).getD (ob x + 4 + i) 0 = _
    rw [getD_set_ne2 (by omega)]; exact hw.1.2.2 i hi'
  · intro i hi'
    show (rws.set (ob x + 2) _).getD (ob x + 12 + i) 0 = _
    rw [getD_set_ne2 (by omega)]; exact hw.2.2 i hi'

variable [XHost]

/-- The store, its image and the readers' other cells as a callee leaves them. -/
def StOK (x : OpArgs) (t : MachineData) (st : Store) (w : WholeImg2) (e : Env) : Prop :=
  StoreOK st w x.b.anonH x.b.lzH ∧ StoreEnvOK st w e ∧ WGrow2 x.b.w w ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∧ EnvOK e ∧ EnvKeepB x.b.e e ∧
    Store.Ext x.b.st st ∧ F2.Compose.Bridge.FreshFrom x.b.st st w.img ∧ WGeo x.b.w w ∧
    (ConLecheX86.Model.Store.PadsOK2 x.b.st x.b.w.img.us → ConLecheX86.Model.Store.PadsOK2 st w.img.us)

/-- The registers at every cut after the prologue (`rsp` = the entry's `rsp - 40`): `r14`, `r15`, DF and the
machine constants as at the call, the frame and the callees' room accessible, `rbp` = the end, `r12` = the op
block; the call's facts. -/
def FrameRegs (G : Nat) (x : OpArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 8)) (G + 56) ∧
    WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 8)) (G + 56) ∧ G + 48 < 2 ^ 64 ∧
    s.regs.rbp.toBitVec = x.b.p + BitVec.ofNat 64 x.b.m ∧
    s.regs.r12.toBitVec = x.rp + BitVec.ofNat 64 (8 * ob x) ∧
    pnOpC.args x t.noMem ∧ pnOpC.acc x t.noMem

/-- The proof loop's head `pn_op__prf`: the cursor `p + c`, `n` proofs read (`r13`). -/
def PrfInv (x : OpArgs) (t : MachineData) (c n : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64)) :
    Prop :=
  ∃ st hdr lsPin pin hp st1 pre bs hprf, PinPart x hdr lsPin pin hp st1 ∧
    LinesAt x.b.L c (hdr ++ lsPin ++ lit ",\"proofs\":[" :: pre) ∧ ProofsPre pre bs ∧ bs.length = n ∧
    n ≤ 8 ∧ bs.mapM (blobHF2 x.b.anonH x.b.lzH) st1 = some (hprf, st) ∧ hprf.length = n ∧ PrfWords x rws hp hprf ∧
    StOK x t st w e ∧ c ≤ x.b.m

/-- `pn_op__prfend`: the proofs part read but its last line (`],"typePins":[`). -/
def PrfEndInv (x : OpArgs) (t : MachineData) (c n : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64)) :
    Prop :=
  ∃ st hdr lsPin pin hp st1 lsPr bs hprf, PinPart x hdr lsPin pin hp st1 ∧
    LinesAt x.b.L c (hdr ++ lsPin ++ lsPr) ∧ ProofsLines (lsPr ++ [lit "],\"typePins\":["]) bs ∧
    bs.length = n ∧ n ≤ 8 ∧ bs.mapM (blobHF2 x.b.anonH x.b.lzH) st1 = some (hprf, st) ∧ hprf.length = n ∧
    PrfWords x rws hp hprf ∧ StOK x t st w e ∧ c ≤ x.b.m

/-- The type-pin loop's head `pn_op__tp`: `i` type pins read (`r13`). -/
def TpInv (x : OpArgs) (t : MachineData) (c i : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64)) :
    Prop :=
  ∃ st hdr lsPin pin hp st1 lsPr bs hprf st2 pre ps htps, PinPart x hdr lsPin pin hp st1 ∧
    LinesAt x.b.L c (hdr ++ lsPin ++ lsPr ++ pre) ∧ ProofsLines lsPr bs ∧ bs.length ≤ 8 ∧
    bs.mapM (blobHF2 x.b.anonH x.b.lzH) st1 = some (hprf, st2) ∧ TypePinsPre pre ps ∧ ps.length = i ∧
    i ≤ 4 ∧ ps.mapM (tpH x.b.anonH x.b.lzH) st2 = some (htps, st) ∧ hprf.length = bs.length ∧ htps.length = i ∧
    TpWords x rws hp hprf htps ∧ StOK x t st w e ∧ c ≤ x.b.m

/-- `pn_op__tpend`: the type-pin part read but its last line (`]`). -/
def TpEndInv (x : OpArgs) (t : MachineData) (c i : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64)) :
    Prop :=
  ∃ st hdr lsPin pin hp st1 lsPr bs hprf st2 lsTp ps htps, PinPart x hdr lsPin pin hp st1 ∧
    LinesAt x.b.L c (hdr ++ lsPin ++ lsPr ++ lsTp) ∧ ProofsLines lsPr bs ∧ bs.length ≤ 8 ∧
    bs.mapM (blobHF2 x.b.anonH x.b.lzH) st1 = some (hprf, st2) ∧ TypePinsLines (lsTp ++ [lit "]"]) ps ∧
    ps.length = i ∧ i ≤ 4 ∧ ps.mapM (tpH x.b.anonH x.b.lzH) st2 = some (htps, st) ∧ hprf.length = bs.length ∧
    htps.length = i ∧ TpWords x rws hp hprf htps ∧ StOK x t st w e ∧ c ≤ x.b.m

/-! ## The cut table -/

inductive Cut
  | entry
  | prf (c n : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64))
  | prfend (c n : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64))
  | tp (c i : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64))
  | tpend (c i : Nat) (w : WholeImg2) (e : Env) (rws : List (BitVec 64))

/-- The memory after the prologue (`r` the frame's `rsp`): the frame, the callees' room, the cells. -/
def CutMemS (G : Nat) (x : OpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (w : WholeImg2)
    (e : Env) (rws : List (BitVec 64)) (Sl : SepProp) : SepProp :=
  ConLecheX86.Prove.PinsC16.Op.Frm ra t r Sl ∗ memRegion (r - BitVec.ofNat 64 (G + 8)) (G + 8) ∗
    (((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
      EnvCells t.regs.r14.toBitVec e ∗ PinTabs) ∗ R)

def cuts2 (G : Nat) (x : OpArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pn_op" | .prf .. => "pn_op__prf" | .prfend .. => "pn_op__prfend" | .tp .. => "pn_op__tp"
    | .tpend .. => "pn_op__tpend"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnOpC.args x s ∧ pnOpC.acc x s ∧ StackOK (G + 48) s ∧
        pnOpC.args x t.noMem ∧ pnOpC.acc x t.noMem
    | .prf c n w e rws => fun s => FrameRegs G x t s ∧ s.regs.rbx.toBitVec = x.b.p + BitVec.ofNat 64 c ∧
        s.regs.r13.toBitVec.toNat = n ∧ PrfInv x t c n w e rws
    | .prfend c n w e rws => fun s => FrameRegs G x t s ∧ s.regs.rbx.toBitVec = x.b.p + BitVec.ofNat 64 c ∧
        s.regs.r13.toBitVec.toNat = n ∧ PrfEndInv x t c n w e rws
    | .tp c i w e rws => fun s => FrameRegs G x t s ∧ s.regs.rbx.toBitVec = x.b.p + BitVec.ofNat 64 c ∧
        s.regs.r13.toBitVec.toNat = i ∧ TpInv x t c i w e rws
    | .tpend c i w e rws => fun s => FrameRegs G x t s ∧ s.regs.rbx.toBitVec = x.b.p + BitVec.ofNat 64 c ∧
        s.regs.r13.toBitVec.toNat = i ∧ TpEndInv x t c i w e rws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 48)) (G + 48) ∗ (pnOpC.pre x t.noMem ∗ R))
    | .prf _ _ w e rws | .prfend _ _ w e rws | .tp _ _ w e rws | .tpend _ _ w e rws => fun s =>
        SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws (memRegion s.regs.rsp.toBitVec 8))
  meas
    | .entry => fun _ => 2 ^ 66
    | .prf c .. => fun _ => 3 * 2 ^ 64 + (x.b.m - c)
    | .prfend .. => fun _ => 2 * 2 ^ 64
    | .tp c .. => fun _ => 2 ^ 64 + (x.b.m - c)
    | .tpend .. => fun _ => 0

/-! ## Calls from the frame: the callees' room and the lent bytes -/

/-- **A call of `pn_blob`** from the frame (`pnBlobC`): the bytes from the cursor `p + c` (`k` of them, the end
`p + m` inside), the store's cells, `Env` and `pn_blob__lits` lent. -/
theorem wpS_blob {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {Rm dB : Nat}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_blob").toBitVec)
    (hc : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob")) (hd : 8 + dB ≤ Rm) (hRm : Rm < 2 ^ 64)
    {p : BitVec 64} {L : List (BitVec 8)} {c k m : Nat} {B S : BitVec 64} {st : Store} {w : WholeImg2}
    {e : Env} {anonH lzH : Handle}
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗
      ((p ↦ᵣ L) ∗ WholeCells2 B S w ∗ EnvCells S e ∗ (ConLecheX86.Prove.PinsC16.Op.blA ↦ᵣ Tabs.blobLits) ∗ F))
    (hck : c + k ≤ L.length) (hcm : c ≤ m) (hEI : EndInv ((L.drop c).take k) (m - c))
    (hB : s.regs.r15.toBitVec = B) (hS : s.regs.r14.toBitVec = S)
    (hst : StoreOK st w anonH lzH) (hse : StoreEnvOK st w e) (he : EnvOK e)
    (hwa : WholeAcc2 B S w) (hea : EnvAcc S e) (hrb : RdOK ConLecheX86.Prove.PinsC16.Op.blA 27)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 c) (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 m)
    (hrL : RdOK (p + BitVec.ofNat 64 c) (m - c + 16))
    (hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (w' : WholeImg2) (e' : Env),
      BlobRes ⟨p + BitVec.ofNat 64 c, (L.drop c).take k, m - c, st, w, anonH, lzH, e⟩ st'
        s'.regs.rax.toBitVec s'.regs.rdx.toBitVec →
      StoreOK st' w' anonH lzH → StoreEnvOK st' w' e' → WGrow2 w w' → WholeAcc2 B S w' → EnvOK e' →
      EnvKeepB e e' → Store.Ext st st' → F2.Compose.Bridge.FreshFrom st st' w'.img →
      WGeo w w' → (ConLecheX86.Model.Store.PadsOK2 st w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗
        ((p ↦ᵣ L) ∗ WholeCells2 B S w' ∗ EnvCells S e' ∗ (ConLecheX86.Prove.PinsC16.Op.blA ↦ᵣ Tabs.blobLits) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callHe (x := (⟨p + BitVec.ofNat 64 c, (L.drop c).take k, m - c, st, w, anonH, lzH, e⟩ : BlobArgs))
    (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dB) ∗ (p ↦ᵣ L.take c) ∗
      ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 k) ↦ᵣ (L.drop c).drop k) ∗ F)
    htgt hc (by omega) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine entails_trans hP ?_
    rw [ConLecheX86.Prove.PinsC16.Op.room_call _ hd hRm, ConLecheX86.Prove.PinsC16.Op.ro_mid p L hck]
    simp only [pnBlobC, Reg64s.get64, callEntry, Reg64s.set64, MachineData.noMem, hB, hS]
    xent
  · refine ⟨hdi, ?_, hEI, hst, hse, he⟩
    show s.regs.rsi.toBitVec = p + BitVec.ofNat 64 c + BitVec.ofNat 64 (m - c)
    rw [ConLecheX86.Prove.PinsC16.Op.add_ofNat_sub p hcm, hsi]
  · intro s' _
    simp only [pnBlobC]
    refine ConLecheX86.F2.Prove.Pins.Ref.wpS_open3 (fun st' w' e' hφ => ?_)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hφ
    simp only [callEntry, Reg64s.set64, afterCall, hB, hS] at h1 h5
    refine ConLecheX86.Prove.PinsC16.Op.wpS_ent ?_ (hret s' st' w' e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
    rw [ConLecheX86.Prove.PinsC16.Op.room_call _ hd hRm, ConLecheX86.Prove.PinsC16.Op.ro_mid p L hck]
    simp only [Reg64s.get64, callEntry, Reg64s.set64, hB, hS]
    xent
  · intro ra a' s' he hm
    exact hend ra a' s' he (ConLecheX86.Prove.PinsC16.Op.any_weak (A := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dB) ∗
      (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 k) ↦ᵣ (L.drop c).drop k)) (hm.mono (by xent)))
  · refine ⟨hrL, ?_, ?_, hrb⟩
    · show WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w
      rw [hB, hS]; exact hwa
    · show EnvAcc s.regs.r14.toBitVec e
      rw [hS]; exact hea
  · exact ConLecheX86.Prove.PinsC16.Op.stack_call hd hRm hsr hsw

/-- **A call of `pn_idname`** from the frame: the `k` bytes from the cursor `p + c`, the store's cells, `Env` and
`pn_idname__cls` lent. -/
theorem wpS_idname {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {Rm dI : Nat}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_idname").toBitVec)
    (hc : pnIdnameC.Meets dI (Kraken.Labels.label! "pn_idname")) (hd : 8 + dI ≤ Rm) (hRm : Rm < 2 ^ 64)
    {p : BitVec 64} {L : List (BitVec 8)} {c k : Nat} {B S : BitVec 64} {st : Store} {w : WholeImg2}
    {e : Env} {anonH lzH : Handle}
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗
      ((p ↦ᵣ L) ∗ WholeCells2 B S w ∗ EnvCells S e ∗ (ConLecheX86.Prove.PinsC16.Op.idA ↦ᵣ Tabs.idnameCls) ∗ F))
    (hck : c + k ≤ L.length) (hLI : LineInv ((L.drop c).take k))
    (hB : s.regs.r15.toBitVec = B) (hS : s.regs.r14.toBitVec = S)
    (hst : StoreOK st w anonH lzH) (hse : StoreEnvOK st w e) (he : EnvOK e)
    (hwa : WholeAcc2 B S w) (hea : EnvAcc S e) (hrc : RdOK ConLecheX86.Prove.PinsC16.Op.idA 256)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 c) (hrL : RdOK (p + BitVec.ofNat 64 c) k)
    (hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (w' : WholeImg2) (e' : Env),
      IdRes ⟨p + BitVec.ofNat 64 c, (L.drop c).take k, 0, st, w, anonH, lzH, e, #[]⟩ st'
        s'.regs.rax.toBitVec s'.regs.rdx.toBitVec →
      StoreOK st' w' anonH lzH → StoreEnvOK st' w' e' → WGrow2 w w' → WholeAcc2 B S w' → EnvOK e' →
      EnvKeep e e' → Store.Ext st st' → F2.Compose.Bridge.FreshFrom st st' w'.img →
      WGeo w w' → (ConLecheX86.Model.Store.PadsOK2 st w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗
        ((p ↦ᵣ L) ∗ WholeCells2 B S w' ∗ EnvCells S e' ∗ (ConLecheX86.Prove.PinsC16.Op.idA ↦ᵣ Tabs.idnameCls) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hXl := ConLecheX86.Prove.PinsC16.Op.len_take_drop hck
  refine wpS_callHe (x := (⟨p + BitVec.ofNat 64 c, (L.drop c).take k, 0, st, w, anonH, lzH, e, #[]⟩ : EntArgs))
    (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dI) ∗ (p ↦ᵣ L.take c) ∗
      ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 k) ↦ᵣ (L.drop c).drop k) ∗ F)
    htgt hc (by omega) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine entails_trans hP ?_
    rw [ConLecheX86.Prove.PinsC16.Op.room_call _ hd hRm, ConLecheX86.Prove.PinsC16.Op.ro_mid p L hck]
    simp only [pnIdnameC, Reg64s.get64, callEntry, Reg64s.set64, MachineData.noMem, hB, hS]
    xent
  · exact ⟨hdi, hLI, hst, hse, he⟩
  · intro s' _
    simp only [pnIdnameC]
    refine ConLecheX86.F2.Prove.Pins.Ref.wpS_open3 (fun st' w' e' hφ => ?_)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hφ
    simp only [callEntry, Reg64s.set64, afterCall, hB, hS] at h1 h5
    refine ConLecheX86.Prove.PinsC16.Op.wpS_ent ?_ (hret s' st' w' e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
    rw [ConLecheX86.Prove.PinsC16.Op.room_call _ hd hRm, ConLecheX86.Prove.PinsC16.Op.ro_mid p L hck]
    simp only [Reg64s.get64, callEntry, Reg64s.set64, hB, hS]
    xent
  · intro ra a' s' he hm
    exact hend ra a' s' he (ConLecheX86.Prove.PinsC16.Op.any_weak (A := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dI) ∗
      (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 k) ↦ᵣ (L.drop c).drop k)) (hm.mono (by xent)))
  · refine ⟨?_, ?_, ?_, hrc⟩
    · show RdOK (p + BitVec.ofNat 64 c) ((L.drop c).take k).length
      rw [hXl]; exact hrL
    · show WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w
      rw [hB, hS]; exact hwa
    · show EnvAcc s.regs.r14.toBitVec e
      rw [hS]; exact hea
  · exact ConLecheX86.Prove.PinsC16.Op.stack_call hd hRm hsr hsw

/-! ## Calls from a cut's memory -/

/-- The string reader's change of `Env` (the slot) keeps the facts. -/
theorem stOK_slot {x : OpArgs} {t : MachineData} {st : Store} {w : WholeImg2} {e : Env} {a b : BitVec 64}
    (h : StOK x t st w e) : StOK x t st w { e with slot := [a, b] } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ⟨h.2.2.2.2.1.1, rfl, h.2.2.2.2.1.2.2⟩, h.2.2.2.2.2⟩

/-- The end of a region at a callee's give-up. -/
theorem op_E {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {n : Nat} {a : Int64}
    {s' : MachineData} (hg : GiveUpAt t.noMem a s'.noMem) (hm : s'.dmem ⊨ anyHeap ∗ R) :
    Runs a s' ((cuts2 G x R ra t).Tgt (pnOpC.Outcome (G + 48) x R ra t) n) :=
  Runs.done (Or.inl (Or.inr ⟨hg, hm⟩))

/-- **`pn_lit` from a cut's memory.** -/
theorem cw_lit {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {G dL : Nat} {x : OpArgs} {R : SepProp} {ra : Int64}
    {t : MachineData} {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp} {c off len : Nat}
    (htgt : ∀ m, SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_lit").toBitVec)
    (hc : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit")) (hG : dL ≤ G) (hfr : FrameRegs G x t s)
    (hcm : c ≤ x.b.m) (hol : off + len ≤ 407)
    (hdi : s.regs.rdi.toBitVec = x.b.p + BitVec.ofNat 64 c)
    (hsi : s.regs.rsi.toBitVec = x.b.p + BitVec.ofNat 64 x.b.m)
    (hdx : s.regs.rdx.toBitVec = ConLecheX86.Prove.PinsC16.Op.litsA + BitVec.ofNat 64 off) (hcx : s.regs.rcx.toBitVec.toNat = len)
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hret : ∀ s' : MachineData, (x.b.L.drop c).take len = (Tabs.opLits.drop off).take len → c + len ≤ x.b.m →
      s'.regs.rax.toBitVec = x.b.p + BitVec.ofNat 64 (c + len) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s
      (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl)) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, hG56, -, -, hargs, hacc⟩ := hfr
  obtain ⟨-, -, -, -, -, ⟨hm16, -, hL64⟩, -⟩ := hargs
  obtain ⟨hrL, -, -, -, ⟨-, -, -, -, hpt5, -, -⟩⟩ := hacc
  refine ConLecheX86.Prove.PinsC16.Op.wpS_lit (Rm := G + 8) (F := (ConLecheX86.Prove.PinsC16.Op.Frm ra t s.regs.rsp.toBitVec Sl ∗ (x.rp ↦₆₄* rws) ∗
      WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗ EnvCells t.regs.r14.toBitVec e ∗
      ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ Tabs.dumpLits) ∗
      ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ Tabs.opHoff) ∗
      ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ Tabs.opHlen) ∗
      ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ Tabs.opField) ∗
      ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits) ∗
      ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls)) ∗ R)
    htgt hc (by omega) (by omega) ?_ hcm (by omega) hL64 hol hal hdf hdi hsi hdx hcx
    (hrL.sub 0 x.b.m (by omega) |> fun h => by simpa using h) hpt5
    (hsr.within (by simp)) (hsw.within (by simp)) ?_ ?_
  · simp only [CutMemS, PinTabs]; xent
  · intro ra' a' s' hg hm
    exact hE a' s' (ConLecheX86.Prove.PinsC16.Op.giveUp_call hg h14 h15 hkept) (ConLecheX86.Prove.PinsC16.Op.any_weak hm)
  · intro s' h1 h2 h3
    exact ConLecheX86.Prove.PinsC16.Op.wpS_ent (by simp only [CutMemS, PinTabs]; xent) (hret s' h1 h2 h3)

/-- **`pn_str` from a cut's memory**: the bytes from `p + c` to 16 past the end lent. -/
theorem cw_str {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {G dS : Nat} {x : OpArgs} {R : SepProp} {ra : Int64}
    {t : MachineData} {st : Store} {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp} {c : Nat}
    (htgt : ∀ m, SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_str").toBitVec)
    (hc : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str")) (hG : dS ≤ G) (hfr : FrameRegs G x t s)
    (hok : StOK x t st w e) (hcm : c ≤ x.b.m) (hdi : s.regs.rdi.toBitVec = x.b.p + BitVec.ofNat 64 c)
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hret : ∀ (s' : MachineData) (n : Nat) (str : String),
      rdStr (line ((x.b.L.drop c).take (x.b.m + 16 - c))) =
        some (str, (line ((x.b.L.drop c).take (x.b.m + 16 - c))).drop n) → n ≤ x.b.m + 16 - c →
      0x0A#8 ∉ ((x.b.L.drop c).take (x.b.m + 16 - c)).take n →
      s'.regs.rdx.toBitVec = x.b.p + BitVec.ofNat 64 c + BitVec.ofNat 64 n →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w
        { e with slot := [x.b.p + BitVec.ofNat 64 c + 1#64, s'.regs.rax.toBitVec] } rws Sl))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s
      (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl)) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, hG56, -, -, hargs, hacc⟩ := hfr
  obtain ⟨-, -, -, -, -, hEI, -, -, -, -, -⟩ := hargs
  obtain ⟨hrL, -, hwa, hea0, -⟩ := hacc
  have hm16 := hEI.1
  refine ConLecheX86.Prove.PinsC16.Op.wpS_str (Rm := G + 8) (c := c) (k := x.b.m + 16 - c) (S := t.regs.r14.toBitVec)
    (F := (ConLecheX86.Prove.PinsC16.Op.Frm ra t s.regs.rsp.toBitVec Sl ∗ (x.rp ↦₆₄* rws) ∗
      WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗ PinTabs) ∗ R)
    htgt hc (by omega) (by omega) ?_ (by omega) (ConLecheX86.Prove.PinsC16.Op.lineInv_slice hEI hcm) (by rw [h14]) hok.2.2.2.2.1
    (ConLecheX86.Prove.PinsC16.Op.envAcc_keepB hea0 hok.2.2.2.2.2.1) hal hdf hdi (hrL.sub c _ (by omega))
    (hsr.within (by simp)) (hsw.within (by simp))
    (RdOK.of_wr (hwa.1.1.sub 2176 8 (by omega))) ?_ ?_
  · simp only [CutMemS]; xent
  · intro ra' a' s' hg hm
    exact hE a' s' (ConLecheX86.Prove.PinsC16.Op.giveUp_call hg h14 h15 hkept) (ConLecheX86.Prove.PinsC16.Op.any_weak hm)
  · intro s' n str h1 h2 h3 h4
    exact ConLecheX86.Prove.PinsC16.Op.wpS_ent (by simp only [CutMemS]; xent) (hret s' n str h1 h2 h3 h4)

/-- **`pn_blob` from a cut's memory** (`pnBlobC`). -/
theorem cw_blob {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {G dB : Nat} {x : OpArgs} {R : SepProp} {ra : Int64}
    {t : MachineData} {st : Store} {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp} {c : Nat}
    (htgt : ∀ m, SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_blob").toBitVec)
    (hc : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob")) (hG : dB ≤ G) (hfr : FrameRegs G x t s)
    (hok : StOK x t st w e) (hcm : c ≤ x.b.m) (hdi : s.regs.rdi.toBitVec = x.b.p + BitVec.ofNat 64 c)
    (hsi : s.regs.rsi.toBitVec = x.b.p + BitVec.ofNat 64 x.b.m)
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (w' : WholeImg2) (e' : Env),
      BlobRes ⟨x.b.p + BitVec.ofNat 64 c, (x.b.L.drop c).take (x.b.m + 16 - c), x.b.m - c, st, w, x.b.anonH,
        x.b.lzH, e⟩ st' s'.regs.rax.toBitVec s'.regs.rdx.toBitVec → StOK x t st' w' e' →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w' e' rws Sl))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s
      (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl)) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, hG56, -, -, hargs, hacc⟩ := hfr
  obtain ⟨-, -, -, -, -, hEI, -, -, -, -, -⟩ := hargs
  obtain ⟨hrL, -, -, hea0, ⟨-, -, -, -, -, hpt6, -⟩⟩ := hacc
  have hm16 := hEI.1
  obtain ⟨hst, hse, hgr, hwa, he, hkb, hxt, hfr, hwg, hpads⟩ := hok
  refine wpS_blob (Rm := G + 8) (c := c) (k := x.b.m + 16 - c) (m := x.b.m) (B := t.regs.r15.toBitVec)
    (S := t.regs.r14.toBitVec)
    (F := (ConLecheX86.Prove.PinsC16.Op.Frm ra t s.regs.rsp.toBitVec Sl ∗ (x.rp ↦₆₄* rws) ∗
      ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ Tabs.dumpLits) ∗
      ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ Tabs.opHoff) ∗
      ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ Tabs.opHlen) ∗
      ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ Tabs.opField) ∗
      ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ Tabs.opLits) ∗
      ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls)) ∗ R)
    htgt hc (by omega) (by omega) ?_ (by omega) hcm (ConLecheX86.Prove.PinsC16.Op.endInv_slice hEI hcm) (by rw [h15]) (by rw [h14])
    hst hse he hwa (ConLecheX86.Prove.PinsC16.Op.envAcc_keepB hea0 hkb) hpt6 hal hdf hdi hsi (hrL.sub c _ (by omega))
    (hsr.within (by simp)) (hsw.within (by simp)) ?_ ?_
  · simp only [CutMemS, PinTabs]; xent
  · intro ra' a' s' hg hm
    exact hE a' s' (ConLecheX86.Prove.PinsC16.Op.giveUp_call hg h14 h15 hkept) (ConLecheX86.Prove.PinsC16.Op.any_weak hm)
  · intro s' st' w' e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ConLecheX86.Prove.PinsC16.Op.wpS_ent (by simp only [CutMemS, PinTabs]; xent)
      (hret s' st' w' e' h1 ⟨h2, h3, hgr.trans h4, h5, h6, ConLecheX86.Prove.PinsC16.Op.envKeepB_trans hkb h7, hxt.trans h8,
        fresh_transW hfr hst h8 h4 h9, hwg.trans h10,
        fun hz => h11 (hpads hz)⟩)

/-- **`pn_idname` from a cut's memory.** -/
theorem cw_idname {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {G dI : Nat} {x : OpArgs} {R : SepProp} {ra : Int64}
    {t : MachineData} {st : Store} {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp} {c : Nat}
    (htgt : ∀ m, SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_idname").toBitVec)
    (hc : pnIdnameC.Meets dI (Kraken.Labels.label! "pn_idname")) (hG : dI ≤ G) (hfr : FrameRegs G x t s)
    (hok : StOK x t st w e) (hcm : c ≤ x.b.m) (hdi : s.regs.rdi.toBitVec = x.b.p + BitVec.ofNat 64 c)
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (w' : WholeImg2) (e' : Env),
      IdRes ⟨x.b.p + BitVec.ofNat 64 c, (x.b.L.drop c).take (x.b.m + 16 - c), 0, st, w, x.b.anonH, x.b.lzH, e,
        #[]⟩ st' s'.regs.rax.toBitVec s'.regs.rdx.toBitVec → StOK x t st' w' e' →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w' e' rws Sl))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s
      (SepProp.Satisfies (CutMemS G x R ra t s.regs.rsp.toBitVec w e rws Sl)) := by
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, hG56, -, -, hargs, hacc⟩ := hfr
  obtain ⟨-, -, -, -, -, hEI, -, -, -, -, -⟩ := hargs
  obtain ⟨hrL, -, -, hea0, ⟨-, -, -, -, -, -, hpt7⟩⟩ := hacc
  have hm16 := hEI.1
  obtain ⟨hst, hse, hgr, hwa, he, hkb, hxt, hfr, hwg, hpads⟩ := hok
  refine wpS_idname (Rm := G + 8) (c := c) (k := x.b.m + 16 - c) (B := t.regs.r15.toBitVec)
    (S := t.regs.r14.toBitVec)
    (F := (ConLecheX86.Prove.PinsC16.Op.Frm ra t s.regs.rsp.toBitVec Sl ∗ (x.rp ↦₆₄* rws) ∗
      ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ Tabs.dumpLits) ∗
      ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ Tabs.opHoff) ∗
      ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ Tabs.opHlen) ∗
      ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ Tabs.opField) ∗
      ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ Tabs.opLits) ∗
      ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits)) ∗ R)
    htgt hc (by omega) (by omega) ?_ (by omega) (ConLecheX86.Prove.PinsC16.Op.lineInv_slice hEI hcm) (by rw [h15]) (by rw [h14])
    hst hse he hwa (ConLecheX86.Prove.PinsC16.Op.envAcc_keepB hea0 hkb) hpt7 hal hdf hdi (hrL.sub c _ (by omega))
    (hsr.within (by simp)) (hsw.within (by simp)) ?_ ?_
  · simp only [CutMemS, PinTabs]; xent
  · intro ra' a' s' hg hm
    exact hE a' s' (ConLecheX86.Prove.PinsC16.Op.giveUp_call hg h14 h15 hkept) (ConLecheX86.Prove.PinsC16.Op.any_weak hm)
  · intro s' st' w' e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ConLecheX86.Prove.PinsC16.Op.wpS_ent (by simp only [CutMemS, PinTabs]; xent)
      (hret s' st' w' e' h1 ⟨h2, h3, hgr.trans h4, h5, h6, ConLecheX86.Prove.PinsC16.Op.envKeepB_trans hkb (ConLecheX86.Prove.PinsC16.Op.envKeepB_of_keep h7),
        hxt.trans h8, fresh_transW hfr hst h8 h4 h9, hwg.trans h10,
        fun hz => h11 (hpads hz)⟩)

/-! ## The frame's registers through a region -/

/-- `FrameRegs` reads only `rsp`, `r14`, `r15`, DF, `rbp`, `r12` and the machine constants. -/
theorem frameRegs_of {G : Nat} {x : OpArgs} {t s s' : MachineData} (h : FrameRegs G x t s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.r14 = s.regs.r14) (h3 : s'.regs.r15 = s.regs.r15)
    (h4 : s'.df = false) (h5 : s'.regs.rbp = s.regs.rbp) (h6 : s'.regs.r12 = s.regs.r12) (h7 : Kept s s') :
    FrameRegs G x t s' := by
  obtain ⟨a1, a2, a3, a4, -, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h7
  obtain ⟨j1, j2, j3, j4⟩ := a6
  refine ⟨by rw [h1]; exact a1, by rw [h1]; exact a2, h2.trans a3, h3.trans a4, h4,
    ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩, by rw [h1]; exact a7, by rw [h1]; exact a8, a9,
    by rw [h5]; exact a10, by rw [h6]; exact a11, a12, a13⟩

/-! ## Loads and stores in a cut's memory -/

theorem cut_wr {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64}
    {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp} {q : Nat} {ea v : BitVec 64}
    (hq : q < rws.length) (hea : ea = x.rp + BitVec.ofNat 64 (8 * q)) :
    X86WP.MemWr (SepProp.Satisfies (CutMemS G x R ra t r w e rws Sl)) ea .W64 v
      (SepProp.Satisfies (CutMemS G x R ra t r w e (rws.set q v) Sl)) := by
  subst hea
  have h : CutMemS G x R ra t r w e rws Sl ⊢ ((x.rp + BitVec.ofNat 64 (8 * q)) ↦₆₄ rws.getD q 0#64) ∗
      ((x.rp ↦₆₄* rws.take q) ∗ ((x.rp + BitVec.ofNat 64 (8 * q) + 8#64) ↦₆₄* rws.drop (q + 1)) ∗
        ConLecheX86.Prove.PinsC16.Op.Frm ra t r Sl ∗ memRegion (r - BitVec.ofNat 64 (G + 8)) (G + 8) ∗ (x.b.p ↦ᵣ x.b.L) ∗
        WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗ EnvCells t.regs.r14.toBitVec e ∗ PinTabs ∗ R) := by
    simp only [CutMemS]
    rw [words_cell x.rp rws q hq]
    xent
  refine ConLecheX86.Prove.Store.MemWr.weaken (MemWr.of_pts64 (v := v) h) ?_
  intro m hm
  refine SepProp.Satisfies.mono ?_ hm
  simp only [CutMemS]
  rw [← words_cell_set x.rp rws q hq v]
  xent

/-- A byte of the slice in a cut's memory. -/
theorem cut_rd8 {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64}
    {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp} {c : Nat} {addr : BitVec 64}
    (hc : c + 1 ≤ x.b.L.length) (haddr : addr = x.b.p + BitVec.ofNat 64 c) :
    X86WP.MemRd (SepProp.Satisfies (CutMemS G x R ra t r w e rws Sl)) addr .W8
      (wordOfBytes .W8 ((x.b.L.drop c).take 1)) :=
  rd_at c .W8 (by simp only [CutMemS]; xent) hc haddr

/-- A cut's memory is the caller's frame beside any heap. -/
theorem cut_any {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64}
    {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp} :
    CutMemS G x R ra t r w e rws Sl ⊢ anyHeap ∗ R := by
  simp only [CutMemS]
  refine entails_trans (?_ : _ ⊢ (ConLecheX86.Prove.PinsC16.Op.Frm ra t r Sl ∗ memRegion (r - BitVec.ofNat 64 (G + 8)) (G + 8) ∗
    ((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
      EnvCells t.regs.r14.toBitVec e ∗ PinTabs)) ∗ R) (sepConj_mono_left (entails_anyHeap _))
  xent

/-- The give-up at `cl_exhausted` from a cut's memory. -/
theorem op_giveup {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineData}
    {m : DataMem} {r : BitVec 64} {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Sl : SepProp}
    (hfr : FrameRegs G x t s) (hm : m ⊨ CutMemS G x R ra t r w e rws Sl) :
    pnOpC.Outcome (G + 48) x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨Or.inr (Or.inr rfl), hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1⟩, hm.mono cut_any⟩

/-! ## The stack slot `(%rsp)` of the type-pin loop -/

/-- The store of the name handle into the slot. -/
theorem cut_slot_wr {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64}
    {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {v : BitVec 64} :
    X86WP.MemWr (SepProp.Satisfies (CutMemS G x R ra t r w e rws (memRegion r 8))) r .W64 v
      (SepProp.Satisfies (CutMemS G x R ra t r w e rws (r ↦₆₄ v))) := by
  have h : CutMemS G x R ra t r w e rws (memRegion r 8) ⊢ memRegion r 8 ∗
      (((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 (G + 8)) (G + 8) ∗
        (((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
          EnvCells t.regs.r14.toBitVec e ∗ PinTabs) ∗ R)) := by
    simp only [CutMemS, ConLecheX86.Prove.PinsC16.Op.Frm]
    xent
  refine ConLecheX86.Prove.Store.MemWr.weaken (MemWr.of_region64 (v := v) h) ?_
  intro m hm
  refine SepProp.Satisfies.mono ?_ hm
  simp only [CutMemS, ConLecheX86.Prove.PinsC16.Op.Frm]
  xent

/-- The load of the slot. -/
theorem cut_slot_rd {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64}
    {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {v : BitVec 64} :
    X86WP.MemRd (SepProp.Satisfies (CutMemS G x R ra t r w e rws (r ↦₆₄ v))) r .W64 v := by
  refine MemRd.of_pts64 (F := ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 (G + 8)) (G + 8) ∗
        (((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
          EnvCells t.regs.r14.toBitVec e ∗ PinTabs) ∗ R)) ?_
  simp only [CutMemS, ConLecheX86.Prove.PinsC16.Op.Frm]
  xent

/-- The slot given back as room. -/
theorem cut_slot_drop {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64}
    {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {v : BitVec 64} :
    CutMemS G x R ra t r w e rws (r ↦₆₄ v) ⊢ CutMemS G x R ra t r w e rws (memRegion r 8) := by
  simp only [CutMemS, ConLecheX86.Prove.PinsC16.Op.Frm]
  refine entails_trans (?_ : _ ⊢ (r ↦₆₄ v) ∗
      (((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 (G + 8)) (G + 8) ∗
        (((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
          EnvCells t.regs.r14.toBitVec e ∗ PinTabs) ∗ R))) ?_
  · xent
  refine entails_trans (sepConj_mono_left (pointsTo64_memRegion r v)) ?_
  xent

/-! ## The return -/

/-- A cut's memory at the frame `r = rsp - 40` of the entry `rsp`, given back: the return cell and the callee's
room, then the cells of the result beside the caller's frame. -/
theorem op_ret_mem {G : Nat} {x : OpArgs} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64}
    {w : WholeImg2} {e : Env} {rws : List (BitVec 64)} {Q : SepProp} (hD : G + 48 < 2 ^ 64)
    (hr : r + 40#64 = t.regs.rsp.toBitVec)
    (hQ : ((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
      EnvCells t.regs.r14.toBitVec e ∗ PinTabs) ⊢ Q) :
    CutMemS G x R ra t r w e rws (memRegion r 8) ⊢
      memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 48)) (G + 48) ∗
        (Q ∗ R) := by
  have hr' : r = t.regs.rsp.toBitVec - 40#64 := by rw [← hr]; bv_omega
  subst hr'
  simp only [CutMemS, ConLecheX86.Prove.PinsC16.Op.frm_entry]
  rw [ConLecheX86.Prove.PinsC16.Op.ret_split _ hD]
  refine entails_trans (sepConj_mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
    (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) (sepConj_mono_right (sepConj_mono_left hQ))) ?_
  xent

set_option maxHeartbeats 4000000 in
/-- The entry: prologue, the header lines, the pin blob stored, `,"proofs":[`, then the proof loop or its end. -/
theorem r_entry {k G dL dS dB dI : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hblob : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob"))
    (hG : G = max dL (max dS (max dB dI))) (hD : G + 48 < 2 ^ 64)
    (x : OpArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 G x R ra t).Region (pnOpC.Outcome (G + 48) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, ⟨hsr, hsw⟩, hargsT, haccT⟩ := hpre
  obtain ⟨hdi, hsi, hdx, hcx, hj8, hend, hstore, hsenv, henv, hrws, hrp⟩ := hargs
  obtain ⟨hrL, hwR, hwacc, henvacc, ⟨hpt1, hpt2, hpt3, hpt4, hpt5, hpt6, hpt7⟩⟩ := hacc
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsaved
  xrun hk
  refine ConLecheX86.Prove.PinsC16.Op.wpS_rd x.j .W8 (a := (Kraken.Labels.label! "pn_op__field").toBitVec) (L := Tabs.opField)
    (by simp only [pnOpC, PinTabs]; xent)
    (by simp only [Width.bytes, Tabs.opField_length]; omega)
    (addr := (Kraken.Labels.label! "pn_op__field").toBitVec + s.regs.rcx.toBitVec) (by
      rw [← hcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (fun r0 => ?_)
  xrun hk
  refine ConLecheX86.Prove.PinsC16.Op.wpS_rd (2 * x.j) .W16 (a := (Kraken.Labels.label! "pn_op__hoff").toBitVec) (L := Tabs.opHoff)
    (by simp only [pnOpC, PinTabs]; xent)
    (by simp only [Width.bytes, Tabs.opHoff_length]; omega)
    (addr := (Kraken.Labels.label! "pn_op__hoff").toBitVec + s.regs.rcx.toBitVec * 2#64) (by
      rw [← hcx]; bv_omega) (fun r1 => ?_)
  xrun hk
  refine ConLecheX86.Prove.PinsC16.Op.wpS_rd x.j .W8 (a := (Kraken.Labels.label! "pn_op__hlen").toBitVec) (L := Tabs.opHlen)
    (by simp only [pnOpC, PinTabs]; xent)
    (by simp only [Width.bytes, Tabs.opHlen_length]; omega)
    (addr := (Kraken.Labels.label! "pn_op__hlen").toBitVec + s.regs.rcx.toBitVec) (by
      rw [← hcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (fun r2 => ?_)
  xrun hk
  rw [ConLecheX86.Prove.PinsC16.Op.tab_field hj8, ConLecheX86.Prove.PinsC16.Op.tab_hoff hj8, ConLecheX86.Prove.PinsC16.Op.tab_hlen hj8]
  refine ConLecheX86.Prove.PinsC16.Op.wpS_ent (P' := CutMemS G x R ra t (s.regs.rsp.toBitVec - 40#64) x.b.w x.b.e x.rws
    (memRegion (s.regs.rsp.toBitVec - 40#64) 8)) ?_ ?_
  · rw [ConLecheX86.Prove.PinsC16.Op.prologue_split _ (by omega)]
    simp only [CutMemS, ConLecheX86.Prove.PinsC16.Op.frm_entry, pnOpC, MachineData.noMem, sbx, sbp, s12, s13]
    xent
  have hb8 := ConLecheX86.Prove.PinsC16.Op.tab_bounds hj8
  have hGl : dL ≤ G := by rw [hG]; omega
  have hGs : dS ≤ G := by rw [hG]; omega
  have hGb : dB ≤ G := by rw [hG]; omega
  have hm16 := hend.1
  have hok0 : StOK x t x.b.st x.b.w x.b.e :=
    ⟨hstore, hsenv, WGrow2.refl _, by rw [← s14, ← s15]; exact hwacc, henv, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      Store.Ext.refl _, fresh_refl _ _, ConLecheX86.F2.Prove.Pins.WGeo.refl _, id⟩
  refine ConLecheX86.Prove.PinsC16.Op.wpS_with (P := FrameRegs G x t) ?_ (fun hfr0 => ?_)
  · refine ⟨?_, ?_, s14, s15, hdf, hkept, ?_, ?_, by omega, hsi, ?_, hargsT, haccT⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
      rw [hsp]; bv_omega
    · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      bv_omega
    · have e : s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (G + 8) = s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 48) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      show RdOK (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (G + 8)) (G + 56)
      rw [e]; exact hsr
    · have e : s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (G + 8) = s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 48) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      show WrOK (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (G + 8)) (G + 56)
      rw [e]; exact hsw
    · show s.regs.rdx.toBitVec + BitVec.ofNat 64 (fieldAt.getD x.j 0) <<< 7 + 128#64 = _
      rw [hdx, ConLecheX86.Prove.PinsC16.Op.r12_eq _ hj8]; rfl
  refine cw_lit (c := 0) (off := hoffAt.getD x.j 0) (len := hlenAt.getD x.j 0) (by xtgt) hlit hGl hfr0
    (Nat.zero_le _) (by omega) ?_ hsi rfl ?_ (fun a' s' hg hm => op_E hg hm) ?_
  · show s.regs.rdi.toBitVec = x.b.p + BitVec.ofNat 64 0
    rw [hdi]; simp
  · show (BitVec.ofNat 64 (hlenAt.getD x.j 0)).toNat = hlenAt.getD x.j 0
    rw [BitVec.toNat_ofNat]; omega
  intro s1 a1 a2 a3
  xrun hk
  refine cw_str (c := 0 + hlenAt.getD x.j 0) (by xtgt) hstr hGs
    (frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hok0 a2 a3 (fun a' s' hg hm => op_E hg hm) ?_
  intro s2 n1 str1 ConLecheX86.Prove.PinsC16.Op.b1 ConLecheX86.Prove.PinsC16.Op.b2 ConLecheX86.Prove.PinsC16.Op.b3 ConLecheX86.Prove.PinsC16.Op.b4
  have c2 := ConLecheX86.Prove.PinsC16.Op.cur_le hend a2 ConLecheX86.Prove.PinsC16.Op.b3
  xrun hk
  refine cw_lit (c := 0 + hlenAt.getD x.j 0 + n1) (off := 238) (len := 15) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩) c2 (by omega)
    (by rw [← ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact ConLecheX86.Prove.PinsC16.Op.b4) hsi rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s3 d1 d2 d3
  xrun hk
  refine cw_str (c := 0 + hlenAt.getD x.j 0 + n1 + 15) (by xtgt) hstr hGs
    (frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (stOK_slot hok0) d2 d3
    (fun a' s' hg hm => op_E hg hm) ?_
  intro s4 n2 str2 f1 f2 f3 f4
  have c4 := ConLecheX86.Prove.PinsC16.Op.cur_le hend d2 f3
  xrun hk
  refine cw_lit (c := 0 + hlenAt.getD x.j 0 + n1 + 15 + n2) (off := 253) (len := 9) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩) c4 (by omega)
    (by rw [← ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact f4) hsi rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s5 g1 g2 g3
  xrun hk
  refine cw_blob (c := 0 + hlenAt.getD x.j 0 + n1 + 15 + n2 + 9) (by xtgt) hblob hGb
    (frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (stOK_slot hok0) g2 g3 hsi
    (fun a' s' hg hm => op_E hg hm) ?_
  intro s6 st1 w1 e1 hres1 hok1
  have hrw0 := cut_wr (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec - 40#64) (w := w1)
    (e := e1) (rws := x.rws) (Sl := memRegion (s.regs.rsp.toBitVec - 40#64) 8) (q := ob x)
    (ea := s.regs.rdx.toBitVec + BitVec.ofNat 64 (fieldAt.getD x.j 0) <<< 7 + 128#64)
    (v := s6.regs.rax.toBitVec) (by rw [hrws]; have := ob_le hj8; omega) (by rw [hdx, ConLecheX86.Prove.PinsC16.Op.r12_eq _ hj8]; rfl)
  have hwo0 : WrOK (s.regs.rdx.toBitVec + BitVec.ofNat 64 (fieldAt.getD x.j 0) <<< 7 + 128#64) 8 := by
    rw [hdx, ConLecheX86.Prove.PinsC16.Op.r12_eq _ hj8]
    have := ob_le hj8
    exact hwR.sub _ 8 (by simp only [ob] at this; omega)
  xnormt
  xrun hk
  obtain ⟨nb, ls0, pin, hp, hnb, hls0, hrd0, hbh0, hrax0, hrdx0⟩ := hres1
  dsimp only at hnb hls0 hbh0 hrdx0
  refine cw_lit (c := 0 + hlenAt.getD x.j 0 + n1 + 15 + n2 + 9 + nb) (off := 262) (len := 12) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (by omega) (by omega)
    (by rw [← ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact hrdx0) hsi rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s7 k1 k2 k3
  have hr3 := cut_rd8 (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec - 40#64)
    (w := w1) (e := e1) (rws := x.rws.set (ob x) s6.regs.rax.toBitVec)
    (Sl := memRegion (s.regs.rsp.toBitVec - 40#64) 8) (c := 0 + hlenAt.getD x.j 0 + n1 + 15 + n2 + 9 + nb + 12)
    (addr := s7.regs.rax.toBitVec) (by omega) k3
  have hro3 : RdOK s7.regs.rax.toBitVec 1 := by rw [k3]; exact hrL.sub _ 1 (by omega)
  obtain ⟨hdr, hhdr, hlhdr⟩ := hdr_ok (L := x.b.L) hj8 (c1 := 0 + hlenAt.getD x.j 0) (by omega)
    (by rw [Nat.zero_add]; simpa using a1) ConLecheX86.Prove.PinsC16.Op.b1 ConLecheX86.Prove.PinsC16.Op.b3 ConLecheX86.Prove.PinsC16.Op.b2 d1 (by omega) (by omega) rfl f1 f3 f2 g1 (by omega)
    (by omega)
  have hl2 := ConLecheX86.Prove.PinsC16.Op.linesAt_lit (ConLecheX86.Prove.PinsC16.Op.linesAt_call hlhdr hls0) k1 ConLecheX86.Prove.PinsC16.Op.lit10_b ConLecheX86.Prove.PinsC16.Op.nolf10 (by omega)
  have hpw := prfWords_pin (hp := hp) hj8 hrws
  rw [← hrax0] at hpw
  xrun hk
  · xcut (Cut.prfend (0 + hlenAt.getD x.j 0 + n1 + 15 + n2 + 9 + nb + 12) 0 w1 e1
      (x.rws.set (ob x) s6.regs.rax.toBitVec))
    · refine ⟨frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, k3, trivial, ?_⟩
      exact ⟨st1, hdr, ls0, pin, hp, st1, [lit ",\"proofs\":["], [], [], ⟨hhdr, hrd0, hbh0⟩, hl2,
        Or.inl ⟨rfl, rfl⟩, rfl, by omega, rfl, rfl, hpw, hok1, by omega⟩
    · exact hm
  · xcut (Cut.prf (0 + hlenAt.getD x.j 0 + n1 + 15 + n2 + 9 + nb + 12) 0 w1 e1
      (x.rws.set (ob x) s6.regs.rax.toBitVec))
    · refine ⟨frameRegs_of hfr0 rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, k3, trivial, ?_⟩
      exact ⟨st1, hdr, ls0, pin, hp, st1, [], [], [], ⟨hhdr, hrd0, hbh0⟩, hl2,
        rfl, rfl, by omega, rfl, rfl, hpw, hok1, by omega⟩
    · exact hm
    · have := hend.2.2; omega

set_option maxHeartbeats 4000000 in
/-- The proof loop `pn_op__prf`: one proof blob, then `,` and the next round or the end of the proofs. -/
theorem r_prf {k G dL dS dB dI : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hblob : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob"))
    (hG : G = max dL (max dS (max dB dI))) (_hD : G + 48 < 2 ^ 64)
    (x : OpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c n : Nat) (w : WholeImg2) (e : Env)
    (rws : List (BitVec 64)) :
    (cuts2 G x R ra t).Region (pnOpC.Outcome (G + 48) x R ra t) (.prf c n w e rws) := by
  xenter hk
  obtain ⟨hfr, hbx, h13, st, hdr, lsPin, pin, hp, st1, pre, bs, hprf, hpp, hl, hpre, hbl, hn8, hmap, hpl, hpw,
    hok, hcm⟩ := hpre
  have hGl : dL ≤ G := by rw [hG]; omega
  have hGb : dB ≤ G := by rw [hG]; omega
  have hfr0 := hfr
  obtain ⟨-, -, -, -, hdf, -, -, -, -, hbp, hr12, hargsT, haccT⟩ := hfr
  obtain ⟨-, -, -, -, hj8, hend, -, -, -, hrws, hrp⟩ := hargsT
  obtain ⟨hrL, hwR, -, -, -⟩ := haccT
  xrun hk
  · xend
    exact op_giveup (frameRegs_of hfr0 rfl rfl rfl hdf rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hm
  rename_i hult
  have hn8' : n < 8 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hult
    rw [← h13]; exact hult
  refine cw_blob (c := c) (by xtgt) hblob hGb (frameRegs_of hfr0 rfl rfl rfl hdf rfl rfl ⟨rfl, rfl, rfl, rfl⟩)
    hok hcm hbx hbp (fun a' s' hg hm => op_E hg hm) ?_
  intro s1 st' w' e' hres hok'
  obtain ⟨nb, lsb, b, h, hnb, hlsb, hrdb, hbhb, hraxb, hrdxb⟩ := hres
  dsimp only at hnb hlsb hbhb hrdxb
  have hl256 := hpw.1.1
  have hob := ob_le hj8
  have hE1 := hend.1
  have hea : s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 32#64 =
      x.rp + BitVec.ofNat 64 (8 * (ob x + 4 + n)) := by
    rw [hr12]; bv_omega
  have hrw := cut_wr (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w')
    (e := e') (rws := rws) (Sl := memRegion s.regs.rsp.toBitVec 8) (q := ob x + 4 + n)
    (ea := s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 32#64)
    (v := s1.regs.rax.toBitVec) (by omega) hea
  have hwo : WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 32#64) 8 := by
    rw [hea]; exact hwR.sub _ 8 (by simp only [ob] at hob ⊢; omega)
  have hrd := cut_rd8 (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w')
    (e := e') (rws := rws.set (ob x + 4 + n) s1.regs.rax.toBitVec) (Sl := memRegion s.regs.rsp.toBitVec 8)
    (c := c + nb) (addr := s1.regs.rdx.toBitVec) (by omega) (by rw [hrdxb, ConLecheX86.Prove.PinsC16.Op.add_ofNat_add])
  have hro : RdOK s1.regs.rdx.toBitVec 1 := by
    rw [hrdxb, ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact hrL.sub _ 1 (by omega)
  have hlc := ConLecheX86.Prove.PinsC16.Op.linesAt_call hl hlsb
  have hpw' : PrfWords x (rws.set (ob x + 4 + n) s1.regs.rax.toBitVec) hp (hprf ++ [h]) := by
    rw [hraxb, ← hpl]; exact prfWords_snoc hj8 hpw (by omega)
  have hmap' := ConLecheX86.Prove.PinsC16.Op.mapM_snoc hmap hbhb
  have h13' : (s.regs.r13.toBitVec + 1#64).toNat = n + 1 := by bv_omega
  xnormt
  xrun hk
  · xcut (Cut.prfend (c + nb) (n + 1) w' e' (rws.set (ob x + 4 + n) s1.regs.rax.toBitVec))
    · refine ⟨frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        by rw [hrdxb, ConLecheX86.Prove.PinsC16.Op.add_ofNat_add], h13', ?_⟩
      exact ⟨st', hdr, lsPin, pin, hp, st1, lit ",\"proofs\":[" :: (pre ++ lsb), bs ++ [b], hprf ++ [h], hpp,
        by simpa using hlc, Or.inr ⟨pre, lsb, b, bs, by simp, hpre, hrdb, rfl⟩, by simp [hbl], by omega,
        hmap', by simp [hpl], hpw', hok', by omega⟩
    · exact hm
    · omega
  refine cw_lit (c := c + nb) (off := 274) (len := 2) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    (by omega) (by rw [← ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact hrdxb) hbp rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s2 k1 k2 k3
  have hl2 := ConLecheX86.Prove.PinsC16.Op.linesAt_lit hlc k1 ConLecheX86.Prove.PinsC16.Op.lit11_b ConLecheX86.Prove.PinsC16.Op.nolf11 (by omega)
  xrun hk
  xcut (Cut.prf (c + nb + 2) (n + 1) w' e' (rws.set (ob x + 4 + n) s1.regs.rax.toBitVec))
  · refine ⟨frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩, k3, h13', ?_⟩
    exact ⟨st', hdr, lsPin, pin, hp, st1, pre ++ lsb ++ [lit ","], bs ++ [b], hprf ++ [h], hpp,
      by simpa using hl2, proofsPre_snoc hrdb hpre, by simp [hbl], by omega, hmap', by simp [hpl], hpw', hok',
      by omega⟩
  · exact hm
  · have := hend.2.2; omega

set_option maxHeartbeats 4000000 in
/-- `pn_op__prfend`: the proofs' number stored, `],"typePins":[` read, then the type-pin loop or its end. -/
theorem r_prfend {k G dL dS dB dI : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hG : G = max dL (max dS (max dB dI))) (_hD : G + 48 < 2 ^ 64)
    (x : OpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c n : Nat) (w : WholeImg2) (e : Env)
    (rws : List (BitVec 64)) :
    (cuts2 G x R ra t).Region (pnOpC.Outcome (G + 48) x R ra t) (.prfend c n w e rws) := by
  xenter hk
  obtain ⟨hfr, hbx, h13, st, hdr, lsPin, pin, hp, st1, lsPr, bs, hprf, hpp, hl, hpls, hbl, hn8, hmap, hpl, hpw,
    hok, hcm⟩ := hpre
  have hGl : dL ≤ G := by rw [hG]; omega
  have hfr0 := hfr
  obtain ⟨-, -, -, -, hdf, -, -, -, -, hbp, hr12, hargsT, haccT⟩ := hfr
  obtain ⟨-, -, -, -, hj8, hend, -, -, -, hrws, hrp⟩ := hargsT
  obtain ⟨hrL, hwR, -, -, -⟩ := haccT
  have hl256 := hpw.1.1
  have hob := ob_le hj8
  have hE1 := hend.1
  have hea : s.regs.r12.toBitVec + 8#64 = x.rp + BitVec.ofNat 64 (8 * (ob x + 1)) := by
    rw [hr12]; bv_omega
  have hrw := cut_wr (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w)
    (e := e) (rws := rws) (Sl := memRegion s.regs.rsp.toBitVec 8) (q := ob x + 1)
    (ea := s.regs.r12.toBitVec + 8#64) (v := s.regs.r13.toBitVec) (by omega) hea
  have hwo : WrOK (s.regs.r12.toBitVec + 8#64) 8 := by
    rw [hea]; exact hwR.sub _ 8 (by simp only [ob] at hob ⊢; omega)
  have hv : s.regs.r13.toBitVec = BitVec.ofNat 64 hprf.length := by rw [hpl]; bv_omega
  have htw : TpWords x (rws.set (ob x + 1) s.regs.r13.toBitVec) hp hprf [] := by
    rw [hv]; exact tpWords_init hj8 hpw (by omega)
  xnormt
  xrun hk
  refine cw_lit (c := c) (off := 276) (len := 15) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hcm
    (by omega) hbx hbp rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s2 k1 k2 k3
  have hl2 := ConLecheX86.Prove.PinsC16.Op.linesAt_lit hl k1 ConLecheX86.Prove.PinsC16.Op.lit12_b ConLecheX86.Prove.PinsC16.Op.nolf12 (by omega)
  have hrd := cut_rd8 (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w)
    (e := e) (rws := rws.set (ob x + 1) s.regs.r13.toBitVec) (Sl := memRegion s.regs.rsp.toBitVec 8)
    (c := c + 15) (addr := s2.regs.rax.toBitVec) (by omega) k3
  have hro : RdOK s2.regs.rax.toBitVec 1 := by
    rw [k3]; exact hrL.sub _ 1 (by omega)
  xrun hk
  · xcut (Cut.tpend (c + 15) 0 w e (rws.set (ob x + 1) s.regs.r13.toBitVec))
    · refine ⟨frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩, k3, trivial, ?_⟩
      exact ⟨st, hdr, lsPin, pin, hp, st1, lsPr ++ [lit "],\"typePins\":["], bs, hprf, st, [], [], [], hpp,
        by simpa using hl2, hpls, by omega, hmap, Or.inl ⟨by simp, rfl⟩, rfl, by omega, ConLecheX86.Prove.PinsC16.Op.mapM_nil_sb st,
        by omega, rfl, htw, hok, by omega⟩
    · exact hm
  · xcut (Cut.tp (c + 15) 0 w e (rws.set (ob x + 1) s.regs.r13.toBitVec))
    · refine ⟨frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩, k3, trivial, ?_⟩
      exact ⟨st, hdr, lsPin, pin, hp, st1, lsPr ++ [lit "],\"typePins\":["], bs, hprf, st, [], [], [], hpp,
        by simpa using hl2, hpls, by omega, hmap, rfl, rfl, by omega, ConLecheX86.Prove.PinsC16.Op.mapM_nil_sb st,
        by omega, rfl, htw, hok, by omega⟩
    · exact hm
    · have := hend.2.2; omega

set_option maxHeartbeats 4000000 in
/-- The type-pin loop `pn_op__tp`: `{"name":` the name `,"type":` the blob, the pair stored, then `},` and the
next round, or `}` and the end. -/
theorem r_tp {k G dL dS dB dI : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hblob : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob"))
    (hid : pnIdnameC.Meets dI (Kraken.Labels.label! "pn_idname"))
    (hG : G = max dL (max dS (max dB dI))) (_hD : G + 48 < 2 ^ 64)
    (x : OpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c i : Nat) (w : WholeImg2) (e : Env)
    (rws : List (BitVec 64)) :
    (cuts2 G x R ra t).Region (pnOpC.Outcome (G + 48) x R ra t) (.tp c i w e rws) := by
  xenter hk
  obtain ⟨hfr, hbx, h13, st, hdr, lsPin, pin, hp, st1, lsPr, bs, hprf, st2, pre, ps, htps, hpp, hl, hpls, hbl8,
    hmapP, hpre, hps, hi4, hmapT, hpl, hhl, htw, hok, hcm⟩ := hpre
  have hGl : dL ≤ G := by rw [hG]; omega
  have hGb : dB ≤ G := by rw [hG]; omega
  have hGi : dI ≤ G := by rw [hG]; omega
  have hfr0 := hfr
  obtain ⟨-, -, -, -, hdf, -, hsrd, hswr, -, hbp, hr12, hargsT, haccT⟩ := hfr
  obtain ⟨-, -, -, -, hj8, hend, -, -, -, hrws, hrp⟩ := hargsT
  obtain ⟨hrL, hwR, -, -, -⟩ := haccT
  have hl256 := htw.1.1.1
  have hob := ob_le hj8
  have hE1 := hend.1
  have hspe : s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 8) + BitVec.ofNat 64 (G + 8) = s.regs.rsp.toBitVec :=
    BitVec.sub_add_cancel _ _
  have hwsl : WrOK s.regs.rsp.toBitVec 8 := by
    have := hswr.sub (G + 8) 8 (by omega); rwa [hspe] at this
  have hrsl : RdOK s.regs.rsp.toBitVec 8 := by
    have := hsrd.sub (G + 8) 8 (by omega); rwa [hspe] at this
  xrun hk
  · xend
    exact op_giveup (frameRegs_of hfr0 rfl rfl rfl hdf rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hm
  rename_i hult
  have hi4' : i < 4 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hult
    rw [← h13]; exact hult
  refine cw_lit (c := c) (off := 291) (len := 8) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hcm
    (by omega) hbx hbp rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s1 k1 k2 k3
  xrun hk
  refine cw_idname (c := c + 8) (by xtgt) hid hGi
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hok (by omega) k3
    (fun a' s' hg hm => op_E hg hm) ?_
  intro s2 st3 w3 e3 hres hok3
  obtain ⟨n, str, nm, hn, hrs, hnL, hno, hnm, hnh, hrax2, hrdx2⟩ := hres
  dsimp only at hrs hnL hno hnh hrdx2
  have c2 := ConLecheX86.Prove.PinsC16.Op.cur_le hend (by omega) hno
  have hsw := cut_slot_wr (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w3)
    (e := e3) (rws := rws) (v := s2.regs.rax.toBitVec)
  xnormt
  xrun hk
  refine cw_lit (c := c + 8 + n) (off := 299) (len := 9) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) c2
    (by omega) (by rw [← ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact hrdx2) hbp rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s3 k4 k5 k6
  xrun hk
  refine cw_blob (c := c + 8 + n + 9) (by xtgt) hblob hGb
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hok3 k5 k6 hbp
    (fun a' s' hg hm => op_E hg hm) ?_
  intro s4 st4 w4 e4 hres4 hok4
  obtain ⟨nb, lsb, b, hb, hnb, hlsb, hrdb, hbhb, hraxb, hrdxb⟩ := hres4
  dsimp only at hnb hlsb hbhb hrdxb
  have hsr := cut_slot_rd (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w4)
    (e := e4) (rws := rws) (v := s2.regs.rax.toBitVec)
  have hea : s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 96#64 =
      x.rp + BitVec.ofNat 64 (8 * (ob x + 12 + i)) :=
    ConLecheX86.Prove.PinsC16.Op.slot_ea hr12 h13 (by decide) (by omega)
  have hrw := cut_wr (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w4)
    (e := e4) (rws := rws) (Sl := s.regs.rsp.toBitVec ↦₆₄ s2.regs.rax.toBitVec) (q := ob x + 12 + i)
    (ea := s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 96#64)
    (v := s4.regs.rax.toBitVec <<< 32 ||| s2.regs.rax.toBitVec) (by omega) hea
  have hwo : WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 + 96#64) 8 := by
    rw [hea]; exact hwR.sub _ 8 (by simp only [ob] at hob ⊢; omega)
  have hca : s4.regs.rdx.toBitVec + 1#64 = x.b.p + BitVec.ofNat 64 (c + 8 + n + 9 + nb + 1) := by
    rw [hrdxb, ConLecheX86.Prove.PinsC16.Op.add_ofNat_add, ConLecheX86.Prove.PinsC16.Op.add_ofNat_add, ← Nat.add_assoc]
  have hrd := cut_rd8 (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w4)
    (e := e4) (rws := rws.set (ob x + 12 + i) (s4.regs.rax.toBitVec <<< 32 ||| s2.regs.rax.toBitVec))
    (Sl := s.regs.rsp.toBitVec ↦₆₄ s2.regs.rax.toBitVec)
    (c := c + 8 + n + 9 + nb + 1) (addr := s4.regs.rdx.toBitVec + 1#64) (by omega) hca
  have hro : RdOK (s4.regs.rdx.toBitVec + 1#64) 1 := by
    rw [hca]; exact hrL.sub _ 1 (by omega)
  obtain ⟨l, hlstr, hl3⟩ := tp_line hl k1 hrs hno (by omega) k4 (by omega) (by omega)
  have hlc := ConLecheX86.Prove.PinsC16.Op.linesAt_call hl3 hlsb
  have hv : s4.regs.rax.toBitVec <<< 32 ||| s2.regs.rax.toBitVec = pack hn hb := by
    rw [hraxb, hrax2]; exact ConLecheX86.Prove.PinsC16.Op.pack_or (nameH_lt hok.1.1.img.wf hnh)
  have htw' : TpWords x (rws.set (ob x + 12 + i) (s4.regs.rax.toBitVec <<< 32 ||| s2.regs.rax.toBitVec)) hp hprf
      (htps ++ [(hn, hb)]) := by
    rw [hv, ← hhl]; exact tpWords_snoc (p := (hn, hb)) hj8 htw (by omega) (by omega)
  have hmapT' := ConLecheX86.Prove.PinsC16.Op.mapM_snoc hmapT (tpH_eq hnm hnh hbhb)
  have h13' := ConLecheX86.Prove.PinsC16.Op.r13_succ h13 (by omega)
  xnormt
  xrun hk
  · refine cw_lit (c := c + 8 + n + 9 + nb) (off := 308) (len := 3) (by xtgt) hlit hGl
      (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (by omega)
      (by omega) (by rw [← ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact hrdxb) hbp rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
    intro s5 k7 k8 k9
    have hl4 := ConLecheX86.Prove.PinsC16.Op.linesAt_lit hlc k7 ConLecheX86.Prove.PinsC16.Op.lit15_b ConLecheX86.Prove.PinsC16.Op.nolf15 (by omega)
    xrun hk
    xcut (Cut.tp (c + 8 + n + 9 + nb + 3) (i + 1) w4 e4
      (rws.set (ob x + 12 + i) (s4.regs.rax.toBitVec <<< 32 ||| s2.regs.rax.toBitVec)))
    · refine ⟨frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩, k9, h13', ?_⟩
      exact ⟨st4, hdr, lsPin, pin, hp, st1, lsPr, bs, hprf, st2, pre ++ l :: lsb ++ [lit "},"], ps ++ [(str, b)],
        htps ++ [(hn, hb)], hpp, by simpa using hl4, hpls, hbl8, hmapP, typePinsPre_snoc hlstr hrdb hpre,
        by simp [hps], by omega, hmapT', hpl, by simp [hhl], htw', hok4, by omega⟩
    · exact hm.mono cut_slot_drop
    · have := hend.2.2; omega
  refine cw_lit (c := c + 8 + n + 9 + nb) (off := 311) (len := 2) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    (by omega) (by rw [← ConLecheX86.Prove.PinsC16.Op.add_ofNat_add]; exact hrdxb) hbp rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s5 k7 k8 k9
  have hl4 := ConLecheX86.Prove.PinsC16.Op.linesAt_lit hlc k7 ConLecheX86.Prove.PinsC16.Op.lit16_b ConLecheX86.Prove.PinsC16.Op.nolf16 (by omega)
  xrun hk
  xcut (Cut.tpend (c + 8 + n + 9 + nb + 2) (i + 1) w4 e4
    (rws.set (ob x + 12 + i) (s4.regs.rax.toBitVec <<< 32 ||| s2.regs.rax.toBitVec)))
  · refine ⟨frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩, k9, h13', ?_⟩
    exact ⟨st4, hdr, lsPin, pin, hp, st1, lsPr, bs, hprf, st2, pre ++ l :: lsb ++ [lit "}"], ps ++ [(str, b)],
      htps ++ [(hn, hb)], hpp, by simpa using hl4, hpls, hbl8, hmapP,
      Or.inr ⟨pre, l, lsb, str, b, ps, by simp, hpre, hlstr, hrdb, rfl⟩,
      by simp [hps], by omega, hmapT', hpl, by simp [hhl], htw', hok4, by omega⟩
  · exact hm.mono cut_slot_drop
  · omega

set_option maxHeartbeats 4000000 in
/-- `pn_op__tpend`: the type pins' number stored, `]` read, the epilogue and the return with M6's op. -/
theorem r_tpend {k G dL dS dB dI : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hG : G = max dL (max dS (max dB dI))) (hD : G + 48 < 2 ^ 64)
    (x : OpArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c i : Nat) (w : WholeImg2) (e : Env)
    (rws : List (BitVec 64)) :
    (cuts2 G x R ra t).Region (pnOpC.Outcome (G + 48) x R ra t) (.tpend c i w e rws) := by
  xenter hk
  obtain ⟨hfr, hbx, h13, st, hdr, lsPin, pin, hp, st1, lsPr, bs, hprf, st2, lsTp, ps, htps, hpp, hl, hpls, hbl8,
    hmapP, htpl, hps, hi4, hmapT, hpl, hhl, htw, hok, hcm⟩ := hpre
  have hGl : dL ≤ G := by rw [hG]; omega
  have hfr0 := hfr
  obtain ⟨hsp, -, h14, h15, hdf, hkept, hsrd, -, -, hbp, hr12, hargsT, haccT⟩ := hfr
  obtain ⟨-, -, -, -, hj8, hend, -, -, -, hrws, hrp⟩ := hargsT
  obtain ⟨hrL, hwR, -, -, -⟩ := haccT
  have hl256 := htw.1.1.1
  have hob := ob_le hj8
  have hE1 := hend.1
  have hea : s.regs.r12.toBitVec + 16#64 = x.rp + BitVec.ofNat 64 (8 * (ob x + 2)) :=
    ConLecheX86.Prove.PinsC16.Op.blk_ea hr12 (by decide) (by omega)
  have hrw := cut_wr (G := G) (x := x) (R := R) (ra := ra) (t := t) (r := s.regs.rsp.toBitVec) (w := w)
    (e := e) (rws := rws) (Sl := memRegion s.regs.rsp.toBitVec 8) (q := ob x + 2)
    (ea := s.regs.r12.toBitVec + 16#64) (v := s.regs.r13.toBitVec) (by omega) hea
  have hwo : WrOK (s.regs.r12.toBitVec + 16#64) 8 := by
    rw [hea]; exact hwR.sub _ 8 (by simp only [ob] at hob ⊢; omega)
  have hv : s.regs.r13.toBitVec = BitVec.ofNat 64 htps.length := by rw [hhl]; exact ConLecheX86.Prove.PinsC16.Op.bv_eq_ofNat h13
  xnormt
  xrun hk
  refine cw_lit (c := c) (off := 313) (len := 2) (by xtgt) hlit hGl
    (frameRegs_of hfr0 rfl rfl rfl (by first | rfl | exact hdf) rfl rfl ⟨rfl, rfl, rfl, rfl⟩) hcm
    (by omega) hbx hbp rfl rfl (fun a' s' hg hm => op_E hg hm) ?_
  intro s2 k1 k2 k3
  have hl2 := ConLecheX86.Prove.PinsC16.Op.linesAt_lit hl k1 ConLecheX86.Prove.PinsC16.Op.lit17_b ConLecheX86.Prove.PinsC16.Op.nolf17 (by omega)
  have q8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := ConLecheX86.Prove.PinsC16.Op.rd_frame hsrd (by omega)
  have q16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := ConLecheX86.Prove.PinsC16.Op.rd_frame hsrd (by omega)
  have q24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := ConLecheX86.Prove.PinsC16.Op.rd_frame hsrd (by omega)
  have q32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := ConLecheX86.Prove.PinsC16.Op.rd_frame hsrd (by omega)
  have q40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := ConLecheX86.Prove.PinsC16.Op.rd_frame hsrd (by omega)
  obtain ⟨hob1, hob2, hob3⟩ := opBlock_of hj8 htw (by omega) (by omega)
  rw [← hv] at hob1 hob2 hob3
  obtain ⟨hhdr, hrdpin, hbhpin⟩ := hpp
  obtain ⟨l1, l2, l3, s2', s3', rfl, h1, h2, h3⟩ := hhdr
  have hres : OpRes x st (rws.set (ob x + 2) s.regs.r13.toBitVec) s2.regs.rax.toBitVec :=
    ⟨c + 2, lit "\x7b" :: l1 :: l2 :: l3 :: lit "\"pin\":" :: (lsPin ++ lsPr ++ (lsTp ++ [lit "]"])),
      ⟨opNameAt.getD x.j "", pin, bs, ps⟩, ⟨opNameAt.getD x.j "", hp, hprf, htps⟩, by simpa using hl2,
      rdOp_reads h1 h2 h3 hrdpin hpls htpl, rfl, opH_eq ⟨by simp; omega, by simp; omega⟩ hbhpin hmapP hmapT,
      hob1, hob2, hob3, k3⟩
  simp only [CutMemS, ConLecheX86.Prove.PinsC16.Op.Frm]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨by show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; exact ConLecheX86.Prove.PinsC16.Op.add48 _, by first | rfl | exact hdf,
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, ⟨c + 2, k2, k3⟩⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono (op_ret_mem hD hsp.symm ?_) hm
  exact Entails.sepExists_right st (Entails.sepExists_right w (Entails.sepExists_right e
    (Entails.sepExists_right (rws.set (ob x + 2) s.regs.r13.toBitVec) (SepProp.pure_intro ⟨hres, hok⟩))))

/-! ## The whole function -/

theorem pn_op_meets_code {k dL dS dB dI : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hblob : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob"))
    (hid : pnIdnameC.Meets dI (Kraken.Labels.label! "pn_idname")) :
    pnOpC.Meets (48 + max dL (max dS (max dB dI))) (Kraken.Labels.label! "pn_op") := by
  have e48 : 48 + max dL (max dS (max dB dI)) = max dL (max dS (max dB dI)) + 48 := by omega
  rw [e48]
  intro x R ra t hcall hargs hacc hstk
  have hD := ConLecheX86.F2.Prove.Pins.Ref.call_bound hcall
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 (max dL (max dS (max dB dI))) x R ra t).runs_label
    (fun
      | .entry => r_entry hk hlit hstr hblob rfl hD x R ra t
      | .prf c n w e rws => r_prf hk hlit hblob rfl hD x R ra t c n w e rws
      | .prfend c n w e rws => r_prfend hk hlit rfl hD x R ra t c n w e rws
      | .tp c i w e rws => r_tp hk hlit hblob hid rfl hD x R ra t c i w e rws
      | .tpend c i w e rws => r_tpend hk hlit rfl hD x R ra t c i w e rws)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, hargs, hacc⟩
    hmem

/-- **`pn_op`, the pinned text.** -/
theorem pn_op_meets {k dL dS dB dI : Nat}
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hblob : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob"))
    (hid : pnIdnameC.Meets dI (Kraken.Labels.label! "pn_idname"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_op k) :
    pnOpC.Meets (48 + max dL (max dS (max dB dI))) (Kraken.Labels.label! "pn_op") :=
  pn_op_meets_code (code_eq_text2 ▸ hk) hlit hstr hblob hid

end ConLecheX86.F2.Prove.PinsC16.Op
