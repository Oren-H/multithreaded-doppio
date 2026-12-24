import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.F2.Prove.F1.PaIndC
import ConLecheX86.Prove.F1.PaIndArgs
import ConLecheX86.F2.Prove.F1.PvRecsStr
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.PvTele
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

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

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc DeclsOK)

/-! ## The model's side -/

/-- A name's decode is a name node's. -/
theorem viewN_of_dec_r10 {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    (st.viewN? h).isSome = true := by
  cases hv : st.viewN? h with
  | some _ => rfl
  | none => rw [Store.decodeN, hv] at hd; simp at hd

/-- A term's decode is a term node's. -/
theorem viewE_of_dec_r10 {st : Store} {h : Handle} (hd : (st.decodeE h).isSome = true) :
    (st.viewE? h).isSome = true := by
  cases hv : st.viewE? h with
  | some _ => rfl
  | none => rw [Store.decodeE, hv] at hd; simp at hd

/-! ## The facts `pa_ind`'s arguments need from the cut -/

/-- The blocks and lists of LREC's inductive record lie apart, for the block offsets the LREC words give (the
hypothesis `hA` of `PaIndArgs.args_of_lrec`). -/
def ApartAt_r10 (wi : LImg) (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec) : Prop :=
  ∀ ot oc oR, Obj.ListIn wi.c.IA.b wi.c.IA.n 20 (wi.lr.getD 2 0#64) (wi.lr.getD 3 0#64) ot →
    Obj.ListIn wi.c.IA.b wi.c.IA.n 10 (wi.lr.getD 4 0#64) (wi.lr.getD 5 0#64) oc →
    Obj.ListIn wi.c.IA.b wi.c.IA.n 15 (wi.lr.getD 6 0#64) (wi.lr.getD 7 0#64) oR →
    IndApart wi.c.IA.W wi.c.LA.b wi.c.RA.b ot oc oR ts.length cs.length rs.length

/-- Word `j ≠ 1` of LREC with word 1 read as 0 is LREC's word `j`. -/
theorem sg_r10 {L : List (BitVec 64)} {j : Nat} (h : 1 ≠ j) : (L.set 1 0#64).getD j 0#64 = L.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- The apartness in the form `Obj.IndApartAt` of LREC's first eight words with word 1 read as 0
(`PgSpec.IndAt`) is `ApartAt_r10`. -/
theorem apartAt_of_take_r10 {wi : LImg} {ts : List IndTypeRec} {cs : List IndCtorRec} {rs : List IndRecRec}
    (h : ∀ ot oc oR,
      Obj.ListIn wi.c.IA.b wi.c.IA.n 20 (((wi.lr.set 1 0#64).take 8).getD 2 0#64)
        (((wi.lr.set 1 0#64).take 8).getD 3 0#64) ot →
      Obj.ListIn wi.c.IA.b wi.c.IA.n 10 (((wi.lr.set 1 0#64).take 8).getD 4 0#64)
        (((wi.lr.set 1 0#64).take 8).getD 5 0#64) oc →
      Obj.ListIn wi.c.IA.b wi.c.IA.n 15 (((wi.lr.set 1 0#64).take 8).getD 6 0#64)
        (((wi.lr.set 1 0#64).take 8).getD 7 0#64) oR →
      IndApart wi.c.IA.W wi.c.LA.b wi.c.RA.b ot oc oR ts.length cs.length rs.length) :
    ApartAt_r10 wi ts cs rs := by
  simp only [PaIndArgs.tk (j := 2) (by decide), PaIndArgs.tk (j := 3) (by decide),
    PaIndArgs.tk (j := 4) (by decide), PaIndArgs.tk (j := 5) (by decide), PaIndArgs.tk (j := 6) (by decide),
    PaIndArgs.tk (j := 7) (by decide), sg_r10 (j := 2) (by decide), sg_r10 (j := 3) (by decide),
    sg_r10 (j := 4) (by decide), sg_r10 (j := 5) (by decide), sg_r10 (j := 6) (by decide),
    sg_r10 (j := 7) (by decide)] at h
  exact h

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
/-- The memory after a call whose post opens five ghost values under a pure fact. -/
theorem sat_open5_r10 {α β γ δ ε : Type} {A B F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F)) :
    ∃ a b c d e, φ a b c d e ∧ m ⊨ A ∗ B ∗ (C a b c d e ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, e, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d e⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, e, hh.1, h, hh.2, hk⟩

theorem wpS_open5_r10 {α β γ δ ε : Type} {pr : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp}
    (h : ∀ a b c d e, φ a b c d e → wpS pr Q E s (Satisfies (A ∗ B ∗ (C a b c d e ∗ F)))) :
    wpS pr Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, e, hφ, hm'⟩ := sat_open5_r10 hm; h a b c d e hφ m hm'

/-! ## The image after `pa_ind` -/

/-- The reader's image after `pa_ind`: INDBUF, LISTBUF, RULEBUF and ORD with their new words, the new declaration
area; everything else (LREC included) as before. -/
def wiAfter_r10 (wi : LImg) (IW LW RW OW : List (BitVec 64)) (d' : DeclImg) : LImg :=
  { wi with c := { wi.c with LA := { wi.c.LA with W := LW }, IA := { wi.c.IA with W := IW },
                             RA := { wi.c.RA with W := RW } },
            ow := OW, d := d' }

omit [XHost] in
theorem xcap_after_r10 (wi : LImg) (IW LW RW OW : List (BitVec 64)) (d' : DeclImg) :
    (wiAfter_r10 wi IW LW RW OW d').xcap = wi.xcap := rfl

omit [XHost] in
/-- `LOK` of the image after `pa_ind` (the buffers keep their lengths; the store is the same). -/
theorem lok_after_r10 {p p' : PState} {wi : LImg} {IW LW RW OW : List (BitVec 64)} {d' : DeclImg}
    (h : LOKc cap p wi) (hst : p'.st = p.st) (hnm : p'.names = p.names) (hI : IW.length = wi.c.IA.W.length)
    (hL : LW.length = wi.c.LA.W.length) (hR : RW.length = wi.c.RA.W.length) (hO : OW.length = wi.ow.length)
    (hbb : d'.bb = wi.d.bb) (hbcap : d'.bcap = wi.d.bcap) (hdb : d'.db = wi.d.db) (hcap : d'.cap = wi.d.cap) :
    LOKc cap p' (wiAfter_r10 wi IW LW RW OW d') := by
  obtain ⟨hlit, hlr, ⟨⟨hLn, hLb⟩, ⟨hIn, hIb⟩, ⟨hRn, hRb⟩⟩, hsb, hc28, hxle, hord, hlw, hnn0, hib0, hbb64, hdb64, hdcap32⟩ := h
  refine ⟨?_, hlr, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsb, hc28, hxle, ?_, ?_, ?_, hib0, ?_, ?_,
    by show d'.cap < 2 ^ 32; rw [hcap]; exact hdcap32⟩
  · show LitResOK p'.st wi.lit
    rw [hst]; exact hlit
  · show wi.c.LA.n ≤ LW.length
    lia
  · show wi.c.LA.b.toNat + 8 * LW.length < 2 ^ 64
    lia
  · show wi.c.IA.n ≤ IW.length
    lia
  · show wi.c.IA.b.toNat + 8 * IW.length < 2 ^ 64
    lia
  · show wi.c.RA.n ≤ RW.length
    lia
  · show wi.c.RA.b.toNat + 8 * RW.length < 2 ^ 64
    lia
  · show wi.ob.toNat + 8 * OW.length < 2 ^ 64
    lia
  · show LW.length < 2 ^ 32
    lia
  · rw [hnm]; exact hnn0
  · show d'.bb.toNat + 8 * d'.bcap < 2 ^ 64
    rw [hbb, hbcap]; exact hbb64
  · show d'.db.toNat + 32 * d'.cap < 2 ^ 64
    rw [hdb, hcap]; exact hdb64

/-- `LAcc` of the image after `pa_ind`. -/
theorem lacc_after_r10 {S : BitVec 64} {wi : LImg} {IW LW RW OW : List (BitVec 64)} {d' : DeclImg}
    (h : LAccC cap S wi) (hI : IW.length = wi.c.IA.W.length) (hL : LW.length = wi.c.LA.W.length)
    (hR : RW.length = wi.c.RA.W.length) (hO : OW.length = wi.ow.length) :
    LAccC cap S (wiAfter_r10 wi IW LW RW OW d') := by
  obtain ⟨h1, ⟨o1, o2, ⟨aL1, aL2⟩, ⟨aI1, aI2⟩, ⟨aR1, aR2⟩, o6⟩, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, ⟨o1, o2, ⟨?_, aL2⟩, ⟨?_, aI2⟩, ⟨?_, aR2⟩, o6⟩, h3, h4, ?_, h6, h7⟩
  · show WrOK wi.c.LA.b (8 * LW.length)
    rw [hL]; exact aL1
  · show WrOK wi.c.IA.b (8 * IW.length)
    rw [hI]; exact aI1
  · show WrOK wi.c.RA.b (8 * RW.length)
    rw [hR]; exact aR1
  · show WrOK wi.ob (8 * OW.length)
    rw [hO]; exact h5

/-- `DeclAcc` of the new declaration area (same places, same capacities). -/
theorem declAcc_after_r10 {S : BitVec 64} {ds ds' : Array DeclH} {d d' : DeclImg} (h : DeclAcc S d)
    (hd : DeclsOK ds d) (hd' : DeclsOK ds' d') (hdb : d'.db = d.db) (hcap : d'.cap = d.cap) (hbb : d'.bb = d.bb)
    (hbcap : d'.bcap = d.bcap) : DeclAcc S d' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · show WrOK d'.db (8 * d'.dw.length)
    rw [hdb, hd'.dlen, hcap, ← hd.dlen]; exact h2
  · show WrOK d'.bb (8 * d'.bw.length)
    rw [hbb, hd'.blen, hbcap, ← hd.blen]; exact h3

/-! ## The machine's side -/

/-- The callee's stack at a call from a cut of `pg_line` (`rsp` = `r`, the entry's `rsp` `r + 72`): its grant
`dc` and the return cell lie in the entry's grant of `dc + 80`. -/
theorem stk_call_r10 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr) :
    StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
theorem any_absorb_r10 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r10 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r10 " ident : tactic
macro_rules
  | `(tactic| xdrop_r10 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r10 $h; xdrop_r10 h'))

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
