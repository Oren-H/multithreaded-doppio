import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR1C16TB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.IdPack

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
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The measure falls when the cursor moves forward (any ranks below `K`). -/
theorem pm_lt_r1 {x : RArgs V cap pre} {a b ra rb : Nat} (hab : a < b) (hb : b ≤ x.L.length + 1)
    (hra : ra < K V cap pre x) : pm V cap pre x b ra < pm V cap pre x a rb := by
  unfold pm
  have h1 : x.L.length + 1 - b < x.L.length + 1 - a := by omega
  have := lex_lt_of_lt (W := K V cap pre x) (r := rb) hra h1
  simpa [lex] using this

/-- The measure falls when the cursor stays or moves forward and the rank falls. -/
theorem pm_le_r1 {x : RArgs V cap pre} {a b ra rb : Nat} (hab : a ≤ b) (hr : ra < rb) :
    pm V cap pre x b ra < pm V cap pre x a rb := by
  unfold pm
  have h1 : (x.L.length + 1 - b) * K V cap pre x ≤ (x.L.length + 1 - a) * K V cap pre x :=
    Nat.mul_le_mul_right _ (by omega)
  omega

omit [XHost] in
/-- `testl $3, %r12d` with r12 = the index code and the call's flags: zero only for no index key. -/
theorem r12_and3_r1 {c : Nat} (hc : c ≤ 3) {f : Nat} (hf : f < 4)
    (h : BitVec.setWidth 32 (BitVec.ofNat 64 (c + 256 * f)) &&& 3#32 = 0#32) : c = 0 := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> revert h <;> decide

omit [XHost] in
/-- `orl %ecx, %r12d` with no index key yet and ecx = the index key's code. -/
theorem r12_or_r1 {kc : Nat} (hk1 : 1 ≤ kc) (hk3 : kc ≤ 3) {f : Nat} (hf : f < 4) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (0 + 256 * f)) ||| BitVec.ofNat 32 kc) =
      BitVec.ofNat 64 (kc + 256 * f) := by
  rcases (by omega : kc = 1 ∨ kc = 2 ∨ kc = 3) with rfl | rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> decide

/-- The parse state's cells with LREC apart. -/
theorem pcells_r1 (x : RArgs V cap pre) (B S : BitVec 64) (wi : GImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ (((S + 1280#64) ↦₆₄* wi.lr) ∗ LRest_r1 cap S wi))) := by
  have e : PCells V (W cap pre) B S (qw V cap pre x wi) =
      ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
        (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl
  rw [e, lcellsC_r1]

/-- A give-up of `pg_line` at a give-up label reached at `st` (`r14`, `r15`, DF, the constants as at `t`). -/
theorem pg_give_r1' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r1' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩, hm⟩

/-- An index key's code is the kind of its number. -/
theorem idx_kind_r1 {r : Nat} (hr : r < 27) (ha : keyAct r = 1) : 1 ≤ keyCode r ∧ keyCode r ≤ 3 ∧ ∀ i : GIds, idxFar i (ikOf (keyCode r)) = farAt i.fs (keyCode r) := by
  have h : ∀ r < 27, keyAct r = 1 → keyCode r = 1 ∨ keyCode r = 2 ∨ keyCode r = 3 := by decide
  rcases h r hr ha with h | h | h <;> rw [h] <;> exact ⟨by decide, by decide, fun _ => rfl⟩

/-- The maps' image that comes back from the reading of the line's own number. -/
theorem wpS_openIds {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : GIds → Prop} {C : GIds → SepProp}
    (h : ∀ i, φ i → wpS p Q E s (Satisfies (A ∗ B ∗ (C i ∗ F)))) : wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ i, ⌜φ i⌝ ∗ C i) ∗ F))) := by
  intro m hm
  obtain ⟨h1, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨i, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ i⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact h i hh.1 m ⟨h1, hh.2, hk⟩

theorem r_member' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hid : psIdOwnC.Meets dc (Kraken.Labels.label! "ps_id"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.member g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hco, hbx⟩ := hpre
  have hinv' := hinv
  obtain ⟨hok, hacc, hdec, hw1, hcl, hno, hkp⟩ := hinv'
  have hrK : RdOK PgTables.keysAddr (8 * PgTables.keysW.length) := by
    rw [PgTables.keysW_length]; exact hacc.2.2.2.1.2.2.2.2.2.2.1.1
  simp only [FMem] at hmem ⊢
  rw [lend_split_r1 x.base x.L (j := g.c) (by omega), ro_split_r1]
  xrunH hk
  xcallHe hkey with (⟨x.base + BitVec.ofNat 64 g.c, x.L.drop g.c, PgTables.keysAddr, PgTables.keysW, 27⟩ : Key.Args)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    have := PgTables.keysW_length
    refine ⟨hbx, lineInv_drop_r1 hLA hno, rfl, ?_, ?_, ?_⟩
    · show (27#64 : BitVec 64).toNat % 2 ^ 32 = 27
      rfl
    · show (27 : Nat) < 2 ^ 31
      omega
    · show 4 * 27 ≤ PgTables.keysW.length
      omega
  case hacc => exact ⟨rd_drop_r1 hrL (by omega), hrK⟩
  case hstk => exact stk_call_r1 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r1' h14 h15 hkept hends (by xdrop_r1 hm')))
  case hret =>
    intro s1 hres1
    obtain ⟨n, cs, r, hdx1, hax1, hr, hn2, hnl, hnoN, hq, hps, hpv, hlet, hlen, hpk⟩ :=
      key_step_pj (L := x.L) (a := g.c) rfl (by omega) hno hres1
    have hdx1' : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g.c + BitVec.ofNat 64 n := hdx1
    have hax1' : s1.regs.rax.toBitVec = BitVec.ofNat 64 r := hax1
    have hr' : r < 27 := hr
    have hnL : g.c + n < x.L.length := lt_of_nolf_r1 hLA hnoN
    simp only [Key.keyC]
    rw [lend_resplit_r1 x.base x.L (c := g.c) (n := n) (by omega)]
    xrunH hk
    xcallHe hws with (⟨x.base + BitVec.ofNat 64 (g.c + n), x.L.drop (g.c + n)⟩ : LineArgs) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r1 hLA hnoN⟩
      show s1.regs.rdx.toBitVec = _
      rw [hdx1', addr_add_r1]
    case hacc => exact rd_drop_r1 hrL (by omega)
    case hstk => exact stk_call_r1 hsp hstk hdc
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres2
      obtain ⟨k1, hdx2, hkl2, hnoK2, hsk2, -⟩ := ws_step_pj (by omega) hnoN hres2
      have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (g.c + n) + BitVec.ofNat 64 k1 := hdx2
      simp only [SkipWs.skipWsC]
      xrunH hk
      refine wpS_rd_r1 (a := x.base + BitVec.ofNat 64 (g.c + n)) (L := x.L.drop (g.c + n)) k1 .W8
        (addr := s2.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx2'
        (fun r2 => ?_)
      have hrd2 : RdOK s2.regs.rdx.toBitVec 1 := by
        rw [hdx2', addr_add_r1]; exact hrL.sub (g.c + n + k1) 1 (by omega)
      xrunH hk
      ·
        xend
        exact pg_give_r1' h14 h15 rfl hkept (by have h1 := give_mem_r1 hm; xdrop_r1 h1)
      · rename_i hc
        rw [byte_drop_r1 hkl2] at hc
        have hb2 : x.L[g.c + n + k1]? = some 0x3A#8 := by rw [List.getElem?_eq_getElem hkl2, hc]
        have hno2 : 0x0A#8 ∉ x.L.take (g.c + n + k1 + 1) := nolf_succ_pj hnoK2 hb2 (by decide)
        rw [lend_resplit_r1 x.base x.L (c := g.c + n) (n := k1 + 1) (by omega), ← Nat.add_assoc]
        xcallHe hws with (⟨x.base + BitVec.ofNat 64 (g.c + n + k1 + 1), x.L.drop (g.c + n + k1 + 1)⟩ : LineArgs)
          (frame := F3)
        case hd => omega
        case hmem =>
          simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          refine ⟨?_, lineInv_drop_r1 hLA hno2⟩
          show s2.regs.rdx.toBitVec + 1#64 = _
          rw [hdx2', addr_add_r1, addr_add_r1, ← Nat.add_assoc]
        case hacc => exact rd_drop_r1 hrL (by omega)
        case hstk => exact stk_call_r1 hsp hstk hdc
        case hend => intro _ _ _ h; exact h.elim
        case hret =>
          intro s3 hres3
          obtain ⟨k2, hdx3, hkl3, hnoK3, hsk3, -⟩ := ws_step_pj (by omega) hno2 hres3
          have hdx3' : s3.regs.rdx.toBitVec =
              x.base + BitVec.ofNat 64 (g.c + n + k1 + 1) + BitVec.ofNat 64 k2 := hdx3
          simp only [SkipWs.skipWsC]
          have ha5 : s1.regs.rax.toBitVec <<< 5 + PgTables.keysAddr =
              BitVec.ofNat 64 (32 * r) + PgTables.keysAddr := by rw [hax1', shl5_r1 hr']
          have hrd16 := keyrow_rdok_r1 (r := r) (o := 16) hr' (by omega) hrK
          rw [← ha5] at hrd16
          have hrd20 := keyrow_rdok_r1 (r := r) (o := 20) hr' (by omega) hrK
          rw [← ha5] at hrd20
          refine wpS_keyrow_r1 hr' (by xent) ha5 (fun ra1 ra2 => ?_)
          have hks : String.ofList cs = keySpell r := keySpell_pk hr' hlet hlen hpk
          rw [hks] at hps
          obtain ⟨hlm, hwsv⟩ := lmem_key_pj hco hps hq hsk2 hb2 hsk3 hkl3 hnoK3 ⟨by omega, by omega, by omega⟩
          xrunH hk
          ·
            rename_i hne
            have hne1 := act_ne1_r1 hne
            xcut (.payload g r (g.c + n + k1 + 1 + k2))
            · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hr', hne1, hlm,
                by omega, ⟨hkl3, hnoK3, hwsv⟩, ?_, ?_, ?_, ?_⟩
              · show BitVec.setWidth 64 (BitVec.ofNat 32 (keyAct r)) = _
                exact sw_r1 (keyAct_lt_r1 r)
              · show BitVec.setWidth 64 (BitVec.ofNat 32 (keyCode r)) = _
                exact sw_r1 (keyCode_lt_r1 r)
              · show s3.regs.rdx.toBitVec = _
                rw [hdx3', addr_add_r1]
              · show s1.regs.rax.toBitVec <<< 5 + PgTables.keysAddr = _
                rw [ha5, BitVec.add_comm]
            · simp only [FMem]
              rw [lend_split_r1 x.base x.L (j := g.c) (by omega), lend_resplit_r1 x.base x.L (c := g.c) (n := n) (by omega),
                lend_resplit_r1 x.base x.L (c := g.c + n) (n := k1 + 1) (by omega), ← Nat.add_assoc, ro_split_r1]
              xsep hm
            · exact pm_lt_r1 (by omega) (by omega) (by unfold K; omega)
          ·
            xend
            exact pg_give_r1' h14 h15 rfl hkept (by have h1 := give_mem_r1 hm; xdrop_r1 h1)
          ·
            rename_i hact0 _ hz _
            have hact := act_eq1_r1 hact0
            rw [h12] at hz
            have hidx0 := r12_and3_r1 (idxCode_le_r1 g.idx) x.fl_lt hz
            have hnone := idx_none_r1 hidx0
            obtain ⟨hκ1, hκ3, hfar⟩ := idx_kind_r1 hr' hact
            rw [pcells_r1 x t.regs.r15.toBitVec t.regs.r14.toBitVec g.wi, ← h14]
            xcallHe hid with (⟨x.p, x.q.img, g.wi.ids, x.base, x.L, g.c + n + k1 + 1 + k2, keyCode r⟩ : IdPA) (frame := F4)
            case hd => omega
            case hmem =>
              simp only [psIdOwnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [lend_split_r1 x.base x.L (j := g.c) (by omega), lend_resplit_r1 x.base x.L (c := g.c) (n := n) (by omega),
                lend_resplit_r1 x.base x.L (c := g.c + n) (n := k1 + 1) (by omega), ← Nat.add_assoc]
              xent
            case hal => exact hal
            case hdf => rfl
            case hargs =>
              refine ⟨?_, hLA, hnoK3, Nat.le_of_lt hkl3, hκ1, hκ3, ?_, hok.1, by rw [hkp.2.1.cs]; exact hkp.2.2⟩
              · show s3.regs.rdx.toBitVec = _
                rw [hdx3', addr_add_r1]
              · show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (keyCode r)) + 256#64)) = BitVec.ofNat 64 (keyCode r + 256)
                rw [sw_r1 (keyCode_lt_r1 r)]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            case hacc => exact ⟨hrL, by rw [show _ = s.regs.r14 from rfl, h14]; exact hacc.1.state, hacc.2.2.1⟩
            case hstk => exact stk_call_r1 hsp hstk hdc
            case hend =>
              intro ra' a' s' hends hm'
              exact Runs.done (Or.inl (pg_end_r1' h14 h15 hkept hends (by xdrop_r1 hm')))
            case hret =>
              intro s5 hres5
              simp only [psIdOwnC]
              refine wpS_openIds (fun ids' hφ => ?_)
              obtain ⟨hsame, hok5, hown⟩ := hφ
              obtain ⟨nn, hres5⟩ := hres5
              obtain ⟨v, hv⟩ : ∃ v, v = ConLecheX86.F2.Prove.F1.Gap.numOf (x.L.drop (g.c + n + k1 + 1 + k2)) := ⟨_, rfl⟩
              rw [← hv] at hres5 hown
              have hnum := hres5.num
              have hdx5' : s5.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (g.c + n + k1 + 1 + k2 + nn) := hres5.rdx
              have hnn := hnum.pos
              have hcvn := hnum.le
              have hnoN5 := hnum.nolf
              have hpv5 := hnum.value
              have hlr : g.wi.lr.length = 12 := hok.2.2.2.lr
              have hwS : WrOK (s.regs.r14.toBitVec + 1280#64) 96 := by
                rw [h14]; exact hacc.2.2.2.1.2.1.sub 1280 96 (by omega)
              obtain ⟨hdecv, hlc, hk1, hk3⟩ := line_idx_pk hr' hact (nat_num_r1 v) g.pl
              obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hlrE⟩ := len12_r1 hlr
              have hset : [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] =
                  g.wi.lr.set 1 s5.regs.rax.toBitVec := by rw [hlrE]; rfl
              rw [hlrE]
              simp only [pointsToWords64_cons, pointsToWords64_nil]
              xnormt
              xrunH hk
              rw [lrec_cells_r1 s.regs.r14.toBitVec]
              generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hwS ⊢
              xrunH hk
              xcut (.rdx
                { g with
                  c := g.c + n + k1 + 1 + k2 + nn, kvs := g.kvs ++ [(keySpell r, .num (v : Int))],
                  idx := some (ikOf (keyCode r), s5.regs.rax.toBitVec.toNat),
                  wi := { g.wi with ids := ids', lr := [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] } })
              · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
                  ⟨⟨hok5, hok.2.1, hok.2.2.1, { hok.2.2.2 with lr := rfl }⟩, ⟨hacc.1, hacc.2.1, hsame.acc hacc.2.2.1, hacc.2.2.2⟩, ?_, ⟨?_, fun h => by simp at h⟩, lt_of_nolf_r1 hLA hnoN5,
                    hnoN5, ⟨hkp.1, hkp.2.1.trans hsame, hkp.2.2⟩⟩, ?_, ?_⟩, hlm (.num (v : Int)) (g.c + n + k1 + 1 + k2 + nn) (by omega) hcvn hnoN5 hpv5, ?_⟩
                · obtain ⟨idxN, plN, hdN, hiN, hpN⟩ := hdec
                  rw [hnone] at hiN
                  have hinN : idxN = none := by cases idxN with | none => rfl | some _ => exact hiN.elim
                  subst hinN
                  obtain ⟨hdecv', -, -, -⟩ := line_idx_pk hr' hact (nat_num_r1 v) plN
                  refine ⟨some (ikOf (keyCode r), v), plN, ?_, ⟨rfl, by rw [hfar]; exact hown⟩, hsame.pl hpN⟩
                  rw [dlm_append_pj, hdN]
                  exact hdecv'
                · intro _ _; rfl
                · show PlAt x.base x.L { g.wi.toLImg with lr := [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] }
                    [l0, s5.regs.rax.toBitVec, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] g.pl
                  rw [hset]
                  exact plAt_set1_r1 hpl
                · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec ||| BitVec.ofNat 32 (keyCode r)) =
                    BitVec.ofNat 64 (idxCode (some (ikOf (keyCode r), s5.regs.rax.toBitVec.toNat)) + 256 * x.fl)
                  rw [h12, hidx0, show idxCode (some (ikOf (keyCode r), s5.regs.rax.toBitVec.toNat)) = idxCode (some (ikOf (keyCode r), v)) by cases ikOf (keyCode r) <;> rfl, hlc]
                  exact r12_or_r1 hk1 hk3 x.fl_lt
                · exact hdx5'
              · simp only [FMem, pcells_r1, lrest_set_r1, pointsToWords64_cons, pointsToWords64_nil]
                xnormt
                rw [← h14, lrec_cells_r1, hlq, ro_split_r1]
                xsep hm
              · have h1 := lt_of_nolf_r1 hLA hnoN5
                exact pm_lt_r1 (show g.c < g.c + n + k1 + 1 + k2 + nn by omega) (Nat.le_succ_of_le (Nat.le_of_lt h1)) (by unfold K; omega)

theorem r_rdx' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.rdx g) := by
  xenter hk
  obtain ⟨hall, hca, hdx⟩ := hpre
  xrunH hk
  xcut (.after g)
  · exact ⟨hall, hca, hdx⟩
  · exact hm
  · simp only [pm]; omega

theorem r_after' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.after g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hca, hbx⟩ := hpre
  have hinv' := hinv
  obtain ⟨hok, hacc, hdec, hw1, hcl, hno, hkp⟩ := hinv'
  simp only [FMem] at hmem ⊢
  xrunH hk
  rw [lend_split_r1 x.base x.L (j := g.c) (by omega)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 g.c, x.L.drop g.c⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hbx, lineInv_drop_r1 hLA hno⟩
  case hacc => exact rd_drop_r1 hrL (by omega)
  case hstk => exact stk_call_r1 hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨kk, hdx, hkl, hnoK, hsk, -⟩ := ws_step_pj (by omega) hno hres
    have hdx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g.c + BitVec.ofNat 64 kk := hdx
    simp only [SkipWs.skipWsC]
    xrunH hk
    refine wpS_rd_r1 (a := x.base + BitVec.ofNat 64 g.c) (L := x.L.drop g.c) kk .W8
      (addr := s'.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx'
      (fun r1 => ?_)
    have hrd1 : RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hdx', addr_add_r1]; exact hrL.sub (g.c + kk) 1 (by omega)
    have hdc1 : g.c + kk < x.L.length := hkl
    xrunH hk
    ·
      rename_i hc
      rw [byte_drop_r1 hkl] at hc
      xcut (.lend g (g.c + kk))
      · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, hpl, h12⟩, hca, hsk, by omega, hkl,
          hnoK, ?_⟩
        show s'.regs.rdx.toBitVec = _
        rw [hdx', addr_add_r1]
      · simp only [FMem]
        rw [lend_split_r1 x.base x.L (j := g.c) (by omega)]
        xsep hm
      · exact pm_le_r1 (by omega) (by omega)
    ·
      rename_i hc
      rw [byte_drop_r1 hkl] at hc
      have hb1 : x.L[g.c + kk]? = some 0x2C#8 := by rw [List.getElem?_eq_getElem hkl, hc]
      have hno1 : 0x0A#8 ∉ x.L.take (g.c + kk + 1) := nolf_succ_pj hnoK hb1 (by decide)
      have e1 : ((x.base + BitVec.ofNat 64 g.c) ↦ᵣ x.L.drop g.c) =
          (((x.base + BitVec.ofNat 64 g.c) ↦ᵣ (x.L.drop g.c).take (kk + 1)) ∗
            ((x.base + BitVec.ofNat 64 (g.c + kk + 1)) ↦ᵣ x.L.drop (g.c + kk + 1))) := by
        rw [lend_split_r1 _ _ (j := kk + 1) (by simp only [List.length_drop]; omega), addr_add_r1, List.drop_drop,
          ← Nat.add_assoc]
      rw [e1]
      xcallHe hws with (⟨x.base + BitVec.ofNat 64 (g.c + kk + 1), x.L.drop (g.c + kk + 1)⟩ : LineArgs)
        (frame := F2)
      case hd => omega
      case hmem =>
        simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, lineInv_drop_r1 hLA hno1⟩
        show s'.regs.rdx.toBitVec + 1#64 = _
        rw [hdx', addr_add_r1, addr_add_r1, ← Nat.add_assoc]
      case hacc => exact rd_drop_r1 hrL (by omega)
      case hstk => exact stk_call_r1 hsp hstk hdc
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s2 hres2
        obtain ⟨kk2, hdx2, hkl2, hnoK2, hsk2, -⟩ := ws_step_pj (by omega) hno1 hres2
        have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (g.c + kk + 1) + BitVec.ofNat 64 kk2 := hdx2
        simp only [SkipWs.skipWsC]
        xrunH hk
        xcut (.member { g with c := g.c + kk + 1 + kk2 })
        · refine ⟨⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
            ⟨hok, hacc, hdec, hw1, hkl2, hnoK2, hkp⟩, hpl, h12⟩,
            lconta_comma_pj hca hsk hb1 hsk2 hkl2 hnoK2, ?_⟩
          show s2.regs.rdx.toBitVec = _
          rw [hdx2', addr_add_r1]
        · simp only [FMem]
          rw [lend_split_r1 x.base x.L (j := g.c) (by omega), e1]
          xsep hm
        · exact pm_lt_r1 (by omega) (by omega) (by unfold K; omega)

end ConLecheX86.F2.Prove.F1.Gap.PgL
