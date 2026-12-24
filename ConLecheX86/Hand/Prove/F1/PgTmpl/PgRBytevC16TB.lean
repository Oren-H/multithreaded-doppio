import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR2C16TB
import ConLecheX86.Hand.Prove.F1.PsHexCuts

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

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- What the caller keeps of `ps_hex`'s post. -/
def hexQ'_bv (x : PsStrC16.StrArgs) (_ s : MachineData) : SepProp :=
  ∃∗ buf' : List (BitVec 8),
    ⌜ConLecheX86.Hand.Prove.F1.PsHex.HexRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec buf'⌝ ∗
      ((x.sl ↦₆₄* [x.base, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))

/-- The `ps_hex` contract with the lend of `strOwn_r2` (`meets_lend`). -/
def hexLC_bv : Contract PsStrC16.StrArgs := lendC ConLecheX86.Hand.Prove.F1.PsHex.psHexC strOwn_r2 strQ_r2 hexQ'_bv

theorem hexL_bv {dc : Nat} (hhex : ConLecheX86.Hand.Prove.F1.PsHex.psHexC.Meets dc (Kraken.Labels.label! "ps_hex")) :
    hexLC_bv.Meets dc (Kraken.Labels.label! "ps_hex") := by
  refine meets_lend hhex strOwn_r2
    (fun x _ => ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗ ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes))
    strQ_r2 hexQ'_bv ?_ ?_ ?_ ?_
  · intro x _
    exact Lends.sepConj (Lends.pointsTo64 _ _) (Lends.sepConj (Lends.pointsTo64 _ _)
      (Lends.sepConj (lends_roAll_r2 _ _) (lends_roAll_r2 _ _)))
  · intro x t
    simp only [ConLecheX86.Hand.Prove.F1.PsHex.psHexC, PsStrC16.psStrC, strQ_r2]
    xent
  · intro x t s
    simp only [ConLecheX86.Hand.Prove.F1.PsHex.psHexC, hexQ'_bv]
    refine Lend.post_sepExists fun buf' => ?_
    exact Entails.trans (Entails.of_eq
      (Q := (⌜ConLecheX86.Hand.Prove.F1.PsHex.HexRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec buf'⌝ ∗
      ((x.sl ↦₆₄* [x.base, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))) ∗ ((x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap))) (by ac_rfl))
      (sepConj_mono_right (entails_anyHeap _))
  · intro x t s
    simp only [hexQ'_bv]
    exact SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _)
        (SepProp.NoRO.pointsToBytes _ _))

/-- A call's post with the lend's part `O` in front of one ghost value: opened. -/
theorem wpS_open1o_bv {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ C a) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ (∃∗ a, ⌜φ a⌝ ∗ C a)) ∗ F))) := by
  intro m hm
  have e0 : (A ∗ B ∗ ((O ∗ (∃∗ a, ⌜φ a⌝ ∗ C a)) ∗ F)) = (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ (O ∗ F))) := by ac_rfl
  rw [e0] at hm
  obtain ⟨a, hφ, hm'⟩ := sat_open1_r2 hm
  have e1 : (A ∗ B ∗ (C a ∗ (O ∗ F))) = (A ∗ B ∗ ((O ∗ C a) ∗ F)) := by ac_rfl
  rw [e1] at hm'
  exact h a hφ m hm'

omit [XHost] in
/-- `ps_hex`'s result at the value whose opening quote is byte `a` of the line. -/
theorem hex_step_bv {L : List (BitVec 8)} {a : Nat} {x : PsStrC16.StrArgs} {rax rdx : BitVec 64}
    {buf' : List (BitVec 8)} (hL : x.L = L.drop (a + 1)) (ha : a < L.length)
    (hq : L[a]? = some 0x22#8) (hnl : 0x0A#8 ∉ L.take a)
    (h : ConLecheX86.Hand.Prove.F1.PsHex.HexRes x rax rdx buf') :
    ∃ (n : Nat) (s : String) (v : ByteArray), rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 v.size ∧ 0 < n ∧
      a + 1 + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + 1 + n) ∧
      parseValue (line (L.drop a)) = some (.str s, line (L.drop (a + 1 + n))) ∧ Spec.hexValue? s = some v ∧
      v.size ≤ x.cap ∧ buf'.length = x.cap ∧ bytesU (buf'.take v.size) = v.data.toList := by
  obtain ⟨n, s, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hout : PsStr.StrOut ⟨x.p, x.L, x.sl, x.w0, x.w1, x.S, x.base, x.buf⟩ (BitVec.ofNat 64 s.utf8ByteSize) rdx n s :=
    ⟨h1, h2, h3, h5, rfl⟩
  obtain ⟨e1, -, e3, e4, e5, -, e7⟩ := str_out_step_pj hL ha hq hnl hout
  exact ⟨n, s, v, e1, h6, e3, e4, e5, e7, h4, h7, h8, h9⟩

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
