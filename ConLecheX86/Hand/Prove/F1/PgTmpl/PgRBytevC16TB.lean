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

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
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

theorem r_bytev' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hhex : ConLecheX86.Hand.Prove.F1.PsHex.psHexC.Meets dc (Kraken.Labels.label! "ps_hex"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.bytev g r cv) := by
  xenter hk
  obtain ⟨⟨hF, hLI, hR12, hpl, hw0, hw2, hr26, hLM, hcv, hAt, hdi, hbx, hbp⟩, ha9⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hF0
  have hLI0 := hLI
  obtain ⟨⟨himg, hVok, hD, hLOK⟩, ⟨hSA, hVA, hIA, hDA, hLAcc⟩, hdec, hidx, hgc, hgnl⟩ := hLI0
  have hcvL : cv < x.L.length := hAt.1
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hlr12 : g.wi.lr.length = 12 := hLOK.lr
  have hhexL := hexL_bv hhex
  refine wpS_rd_r2 (a := x.base) (L := x.L) cv .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [FMem]; xent) (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub cv 1 (by omega)
  xrun hk
  · xend
    simp only [FMem] at hm
    exact give_r2' h14 h15 hdf hkept (by have h1 := give_mem_r2 hm; xdrop_r2 h1)
  rename_i hq
  have hq' : x.L[cv]? = some 0x22#8 := byte_eq_r2 hcvL hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv + 1) := nolf_succ_pj hAt.2.1 hq' (by decide)
  simp only [FMem, PCells, qw, wcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
  rw [lrecS_r2 _ _ hlr12, ← h14, ← h15, lend_split_r2 x.base x.L (j := cv + 1) (by omega)]
  xcallHe hhexL with (⟨x.base + BitVec.ofNat 64 (cv + 1), x.L.drop (cv + 1), s.regs.r14.toBitVec + 1296#64,
    wd g.wi.lr 2, wd g.wi.lr 3, s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := fr1)
  case hd => omega
  case hmem =>
    simp only [hexLC_bv, lendC, strOwn_r2, strQ_r2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, ObjList.lineInv_drop ⟨by obtain ⟨⟨e, he, hlen⟩, h64⟩ := hLA; exact ⟨e, he, by omega⟩, hL64⟩
      hnl1, hLOK.sbuf, hLOK.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_one_r2]
  case hacc =>
    have hW := hLAcc.1
    rw [← h14] at hW
    refine ⟨?_, hLAcc.2.2.2.2.2.2, ?_, ?_, hLAcc.2.2.1, ?_⟩
    · rw [List.length_drop]; exact hrL.sub (cv + 1) (x.L.length - (cv + 1)) (by omega)
    · exact RdOK.of_wr (hW.sub 1616 8 (by omega))
    · exact hW.sub 1296 16 (by omega)
    · exact RdOK.of_wr (hW.sub 2176 8 (by omega))
  case hstk => exact stk_call_r2 hsp hstk
  case hend =>
    intro ra' a' s' hends hm'
    repeat (replace hm' := any_absorb_r2 hm')
    simp only [hexLC_bv, lendC, ConLecheX86.Hand.Prove.F1.PsHex.psHexC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    have hg : GiveUpAt s a' s' := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hends
      exact ⟨g1, g2, g3, g4, g5⟩
    exact Runs.done (Or.inl (gend_r2' h14 h15 hkept hg hm'))
  case hret =>
    intro s' hres
    simp only [hexLC_bv, lendC, hexQ'_bv]
    refine wpS_open1o_bv (fun buf' hsr => ?_)
    obtain ⟨n, str, v, hdx, hax, hn0, hnL, hnl2, hpv, hval, hvc, hsb', hby⟩ :=
      hex_step_bv rfl hcvL hq' hAt.2.1 hsr
    have hax2 : s'.regs.rax.toBitVec = BitVec.ofNat 64 v.size := hax
    have hdx2 : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (cv + 1) + BitVec.ofNat 64 n := hdx
    have hsb' : buf'.length = cap := hsb'
    have hvc' : v.size ≤ cap := hvc
    have hcap28 := hLOK.cap28
    have hcL : cv + 1 + n < x.L.length := lt_of_nolf_r2 hLA hnl2
    have h24 : keyCode r = 24 := (line_byteval_pk hr26 ha9 hval g.idx).2
    xrun hk
    xcut (.rdx ⟨cv + 1 + n, g.kvs ++ [(keySpell r, .str str)], g.idx, .expr (.byteArrayVal v),
      strImg_r2 g.wi g.wi.sbase s'.regs.rax.toBitVec buf', g.s16, g.s24⟩)
    · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, ?_, ?_, hR12⟩, ?_, ?_⟩
      · refine linv_mk_r2 _ _ _ _ _ _ hLI rfl ⟨hLOK.lit, rfl, hLOK.areas, hsb', hLOK.cap28, hLOK.xle, hLOK.ord, hLOK.lw32, hLOK.nn0, hLOK.ib0, hLOK.bb64, hLOK.db64,
            hLOK.dcap32⟩
          hLAcc ?_ ?_ hcL hnl2
        · rw [dlm_append_pj, hdec, hpl]
          exact (line_byteval_pk hr26 ha9 hval g.idx).1
        · exact ⟨fun h1 _ => hidx.1 h1 (by rw [hpl]; decide), fun h1 => hidx.2 h1⟩
      · refine ⟨?_, ?_, rfl, hby⟩
        · show (wd g.wi.lr 0).toNat = 24
          rw [← h24]; exact hw0
        · show (s'.regs.rax.toBitVec).toNat = _
          rw [hax2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · exact hLM (.str str) (cv + 1 + n) (by omega) (by omega) hnl2 hpv
      · show s'.regs.rdx.toBitVec = _
        rw [hdx2, addr_add_r2]
    · simp only [FMem, PCells, qw, wcells_r2, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, strImg_r2, set23_r2,
        pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, LImg.xcap]
      simp only [strOwn_r2, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
        BitVec.reduceAdd, Reg64s.get64, afterCall, LImg.xcap] at hm
      rw [lend_split_r2 x.base x.L (j := cv + 1) (by omega), ← h14, ← h15]
      xsep hm
    · exact pm_lt_r2 (by omega) (by omega) (by decide)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
