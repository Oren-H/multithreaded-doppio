import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR4C16TB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.ObjStep
import ConLecheX86.F2.Prove.F1.Gap.ListPack
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR5C16TB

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

/-- A list that is checked and dropped is one of names (decided). -/
theorem kind7_r4 : ∀ k ∈ objKindsL, ∀ j ∈ List.range (nrows k), drowVk k j = 7 → drowId k j = 1 := by decide +kernel

/-- The kind of the numbers in an object's row (`movl 28(%rax)`). -/
theorem wpS_drowkind_r4 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {k j : Nat} (h : P ⊢ PgTables.TabImg ∗ F)
    (ha : PgTables.TabAcc) (hk : IsObjKind k) (hj : j < nrows k)
    (c : MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 28#64) .W32 (BitVec.ofNat 32 (drowId k j)) →
      RdOK (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 28#64) 4 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  obtain ⟨F', h'⟩ := tab_desc_pk h
  have hl := PgTables.descW_length
  obtain ⟨-, h1, -, h8, h208⟩ := desc_hdr_pk hk
  obtain ⟨-, a2⟩ := halves_pk (kdesc k / 8 + 2 + 4 * j + 3) h' (by omega)
  have e : PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16 + 32 * j) + 28#64 = PgTables.descAddr + BitVec.ofNat 64 (8 * (kdesc k / 8 + 2 + 4 * j + 3) + 4) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  rw [e] at c
  exact c a2 (by rw [← e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact (tab_rdok_pk ha).2 _ (by omega))

theorem sw_kind_r4 (k j : Nat) : BitVec.setWidth 64 (BitVec.ofNat 32 (drowId k j)) = BitVec.ofNat 64 (drowId k j) := by
  have h : drowId k j < 2 ^ 32 := Nat.div_lt_of_lt_mul (BitVec.isLt _)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- `vimg_r4` of the reader's cells, the maps' image as it is. -/
abbrev vimg_r4 (wi : GImg) (f : BitVec 64) (W' : List (BitVec 64)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.vimg_r4 wi.toLImg f W', wi.ids⟩

/-- A give-up of `pg_line` at `cl_reject`. -/
theorem pg_give_r4' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t st : MachineData} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r4' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : ConLecheX86.Prove.Exit.GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
    ⟨hends.2.2.2.2.1.trans hkept.1, hends.2.2.2.2.2.1.trans hkept.2.1, hends.2.2.2.2.2.2.1.trans hkept.2.2.1,
      hends.2.2.2.2.2.2.2.trans hkept.2.2.2⟩⟩, hm⟩

/-- The cut memory, all but the caller's frame given up. -/
theorem fmem_any_r4 {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t : MachineData}
    {q : PImg V (W cap pre)} {s16 s24 r : BitVec 64} {m : Mem 64} (hm : m ⊨ FMem V cap pre dc x R ra t q s16 s24 r) :
    m ⊨ anyHeap ∗ R := by
  simp only [FMem] at hm
  have h0 := SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm
  repeat (first | with_reducible exact h0 | replace h0 := any_absorb_r4 h0)

/-- The measure goes down when the cursor moves forward. -/
theorem pm_lt_r4 (x : RArgs V cap pre) {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length + 1)
    (hr1 : r1 < K V cap pre x) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  unfold pm
  have h1 : x.L.length + 1 - b + 1 ≤ x.L.length + 1 - a := by omega
  have h2 := Nat.mul_le_mul_right (K V cap pre x) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem K_ge_r4 (x : RArgs V cap pre) : 2 ^ 29 ≤ K V cap pre x := by
  unfold K; omega

/-- The tables' access facts, from the parse state's. -/
theorem tabAcc_r4 {B S : BitVec 64} {q : PImg V (W cap pre)} (h : PAcc V (W cap pre) B S q) : PgTables.TabAcc :=
  h.2.2.2.1.2.2.2.2.2.2.1

theorem pcells_r4 (x : RArgs V cap pre) (B S : BitVec 64) (wi : GImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) = ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S wi.ids)) ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

theorem pok_v_r4 {x : RArgs V cap pre} {p : PState} {wi : GImg} {f : BitVec 64}
    {W' : List (BitVec 64)} (h : POK V (W cap pre) p (qw V cap pre x wi))
    (hW : W'.length = wi.c.LA.W.length) : POK V (W cap pre) p (qw V cap pre x (vimg_r4 wi f W')) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (vimg_r4 wi f W').c.OK := by
    obtain ⟨⟨a1, a2⟩, a3⟩ := h4.areas
    refine ⟨⟨?_, ?_⟩, a3⟩
    · show wi.c.LA.n ≤ W'.length
      rw [hW]; exact a1
    · show wi.c.LA.b.toNat + 8 * W'.length < 2 ^ 64
      rw [hW]; exact a2
  have hw32 : (vimg_r4 wi f W').c.LA.W.length < 2 ^ 32 := by
    show W'.length < 2 ^ 32
    rw [hW]; exact h4.lw32
  exact ⟨h1, h2, h3, { h4 with areas := ha, lw32 := hw32 }⟩

theorem pacc_v_r4 {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg}
    {f : BitVec 64} {W' : List (BitVec 64)} (h : PAcc V (W cap pre) B S (qw V cap pre x wi))
    (hW : W'.length = wi.c.LA.W.length) : PAcc V (W cap pre) B S (qw V cap pre x (vimg_r4 wi f W')) := by
  obtain ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨la1, la2⟩, o4⟩, a3⟩, hn⟩ := h
  refine ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨?_, la2⟩, o4⟩, a3⟩, hn⟩
  show WrOK wi.c.LA.b (8 * W'.length)
  rw [hW]; exact la1

/-- Region `obj`: the kind's descriptor in `rbp`, `{`, `ps_skip_ws`, no row seen, to `omem`. -/
theorem r_obj' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (r cv : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.obj g r cv) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hpl, hw0, hz, hr26, hlm, hgc, hat,
    hdi, hbx, hbp⟩, ha4⟩ := hpre
  have hat' := hat
  obtain ⟨hcvL, hcvlf, hcvws⟩ := hat'
  obtain ⟨hok, hdk, -⟩ := line_obj_pk hr26 ha4
  have hFT : FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec ⊢ PgTables.TabImg ∗ ?FT := by
    simp only [FMem, W, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
    xent
  obtain ⟨-, -, rd24⟩ := keys_rd_pk hFT hr26
  have r24 : MemRd (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec).Satisfies
      (s.regs.rbp.toBitVec + 24#64) Width.W32 (BitVec.ofNat 32 (keyDesc r)) := by
    rw [hbp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact rd24
  have hacc := hinv.2.1
  have r0 := rd_at (Q := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec)
    (addr := s.regs.rdi.toBitVec) cv .W8 (by simp only [FMem]; xent) (by simp only [Width.bytes]; omega) hdi
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L cv (by omega)] at r0
  generalize hb0 : x.L.getD cv 0#8 = b0 at r0
  have hrd0 : RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub cv 1 (by omega)
  have htab := (tab_rdok_pk (tabAcc_r4 hacc)).1 r hr26 24 (by omega)
  have hrd24 : RdOK (s.regs.rbp.toBitVec + 24#64) 4 := by
    rw [hbp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact htab
  xrunH hk
  · xend
    exact pg_give_r4' h14 h15 hdf hkept (fmem_any_r4 hm)
  · rename_i hq
    have hq' : b0 = 0x7B#8 := by simpa using hq
    have hcv7 : x.L[cv]? = some 0x7B#8 := by
      rw [List.getElem?_eq_getElem hcvL, ← hq', ← hb0, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hcvL, Option.getD_some]
    have hno1 : 0x0A#8 ∉ x.L.take (cv + 1) := by
      rw [List.take_add_one, List.mem_append]
      rintro (h' | h')
      · exact hcvlf h'
      · rw [hcv7] at h'; simp at h'
    simp only [FMem]
    rw [lend_split_r4 x.base x.L (j := cv + 1) (by omega)]
    xcallHe hws with (⟨x.base + BitVec.ofNat 64 (cv + 1), x.L.drop (cv + 1)⟩ : LineArgs) (frame := Fob1)
    case hd => omega
    case hmem =>
      simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, lineInv_drop_r4 hLA hno1⟩
      show s.regs.rdi.toBitVec + 1#64 = _
      rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    case hacc =>
      show RdOK _ (x.L.drop (cv + 1)).length
      rw [List.length_drop]; exact hrL.sub (cv + 1) (x.L.length - (cv + 1)) (by omega)
    case hstk => exact stk_call_r4 hsp hstk hdc
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨kk, hdx, hkL, hnoK, hskw, -⟩ := ws_step_pj (by omega) hno1 hres
      simp only [SkipWs.skipWsC]
      xrunH hk
      have hkd : kdesc (keyCode r) < 2 ^ 32 := by have := kdesc_le_r4 (keyCode r); omega
      xcut (.omem g ⟨keyCode r, r, cv, cv + 1 + kk, [], 0, (okind (keyCode r)).init, true⟩)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12,
          ⟨hpl, hr26, ha4, rfl, hok, hlm, hcv7, hat, (by show cv < cv + 1 + kk; omega),
            (by show cv + 1 + kk < x.L.length; omega), hnoK, hw0, oenc_init_r4 hok hz, .start _ _,
            Nat.two_pow_pos _, fun j _ h => by simp at h, ?_⟩, (by first | trivial | rfl), ocont_open_pj hcv7 hskw, ?_⟩
        · show BitVec.setWidth 64 (BitVec.ofNat 32 (keyDesc r)) + (Kraken.Labels.label! "pg_line__desc").toBitVec =
            PgTables.descAddr + BitVec.ofNat 64 (kdesc (keyCode r))
          rw [hdk, BitVec.add_comm]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        · show s'.regs.rdx.toBitVec = _
          have hdx' : s'.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (cv + 1) + BitVec.ofNat 64 kk := hdx
          rw [hdx', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      · simp only [FMem]
        rw [lend_split_r4 x.base x.L (j := cv + 1) (by omega)]
        xsep hm
      · exact pm_lt_r4 x (by omega) (by omega) (by have := K_ge_r4 (pre := pre) x; omega)

set_option maxHeartbeats 4000000 in
/-- Region `omem`: `pi_key` on the descriptor's rows, the seen bit, `:`, the row's value kind dispatched to
`oval vk`, or (value kind 7) the list read by `pi_natlist` and dropped, to `oafter`. -/
theorem r_omem' {k : Nat} (hk : XInfixAt tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (hlist : idListG.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.omem g o) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, h13, hoc, hbx⟩ := hpre
  have hob' := hob
  obtain ⟨hpl, hr26, ha4, hkc, hok, hlm, hcv7, hat, hcvc, hcL, hclf, hw0, henc, hdm, hslt, hsrc, hbp⟩ := hob'
  obtain ⟨-, hn1, hn7, hk8, hk208⟩ := desc_hdr_pk hok
  have hacc := hinv.2.1
  have hFT : FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec ⊢ PgTables.TabImg ∗ ?FT := by
    simp only [FMem, W, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def]
    xent
  obtain ⟨rdn, -, -⟩ := desc_rd_pk hFT hok
  have rn : MemRd (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec).Satisfies
      s.regs.rbp.toBitVec Width.W32 (BitVec.ofNat 32 (nrows o.k)) := by rw [hbp]; exact rdn
  have hkd : kdesc o.k < 1664 := by have := kdesc_le_r4 o.k; omega
  have hrdn : RdOK s.regs.rbp.toBitVec 4 := by
    rw [hbp]; exact (tab_rdok_pk (tabAcc_r4 hacc)).2 (kdesc o.k) (by omega)
  xrunH hk
  simp only [FMem, W, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, PgTables.TabImg_def]
  rw [desc_split_pk hok, lend_split_r4 x.base x.L (j := o.c) (by omega)]
  xcallHe hkey with (⟨x.base + BitVec.ofNat 64 o.c, x.L.drop o.c,
    PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16), PgTables.descW.drop (kdesc o.k / 8 + 2), nrows o.k⟩ :
      Key.Args) (frame := Fom1)
  case hd => omega
  case hmem =>
    simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hbx, lineInv_drop_r4 hLA hclf, ?_, ?_, (by show nrows o.k < 2 ^ 31; omega), ?_⟩
    · show s.regs.rbp.toBitVec + 16#64 = _
      rw [hbp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (nrows o.k))).toNat % 2 ^ 32 = nrows o.k
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · show 4 * nrows o.k ≤ (PgTables.descW.drop (kdesc o.k / 8 + 2)).length
      rw [List.length_drop, PgTables.descW_length]; omega
  case hacc =>
    refine ⟨?_, ?_⟩
    · show RdOK _ (x.L.drop o.c).length
      rw [List.length_drop]; exact hrL.sub o.c (x.L.length - o.c) (by omega)
    · show RdOK _ (8 * (PgTables.descW.drop (kdesc o.k / 8 + 2)).length)
      rw [List.length_drop, PgTables.descW_length]
      exact (tabAcc_r4 hacc).2.1.sub (kdesc o.k + 16) _ (by omega)
  case hstk => exact stk_call_r4 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (pg_end_r4' (s := (callEntry s ra').noMem) h14 h15 hkept hends ?_))
    simp only [sepConj_assoc] at hm'
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb_r4 hm')
  case hret =>
    intro s1 hres
    obtain ⟨n, cs, j, hdx, hax, hj, hn2, hnL, hnlf, hq, hps, hpv, hlet, h15c, hpk⟩ :=
      key_step_pj (L := x.L) (a := o.c) rfl (by omega) hclf hres
    have hspell := descSpell_pk hok hj hlet h15c hpk
    have hj' : j < nrows o.k := hj
    obtain ⟨hbit, hvk1, hvk7, hoff, hrw, f, hf, hmask, hfok⟩ := desc_row_pk hok hj'
    have hfw : WrOK s.regs.rsp.toBitVec 72 := frame_wr_r4 hsp hstk hdc
    simp only [Key.keyC]
    xrunH hk
    have hax' : s1.regs.rax.toBitVec = BitVec.ofNat 64 j := hax
    have hrow : s.regs.rbp.toBitVec + s1.regs.rax.toBitVec <<< 5 + 16#64 =
        PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) := by
      rw [hbp, hax']
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    rw [hrow]
    refine wpS_drow_r4 (by rw [PgTables.TabImg_def, desc_split_pk hok]; xent) (tabAcc_r4 hacc) hok hj'
      (fun rb rv ro hb16 hb20 hb24 => ?_)
    rw [hbit] at rb
    xrunH hk
    · xend
      exact pg_give_r4' h14 h15 rfl hkept (by r4_drop hm)
    rename_i _ hseen0 _
    have hs32 : o.seen < 2 ^ 32 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) hn7
      have h128 : (2 : Nat) ^ 7 = 128 := rfl
      omega
    have hj32 : j < 32 := by omega
    have hsw : BitVec.setWidth 32 s.regs.r13.toBitVec = BitVec.ofNat 32 o.seen := by
      rw [h13]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hsw] at hseen0
    have hseen : o.seen.testBit j = false := (seen_and_r4 hs32 hj32).1 hseen0
    have hdx' : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (o.c + n) := by
      have e : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 o.c + BitVec.ofNat 64 n := hdx
      rw [e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [lend_drop_split_r4 x.base x.L (i := o.c) (n := n) (by omega)]
    xcallHe hws with (⟨x.base + BitVec.ofNat 64 (o.c + n), x.L.drop (o.c + n)⟩ : LineArgs) (frame := Fom2)
    case hd => omega
    case hmem =>
      simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨?_, lineInv_drop_r4 hLA hnlf⟩
      exact hdx'
    case hacc =>
      show RdOK _ (x.L.drop (o.c + n)).length
      rw [List.length_drop]; exact hrL.sub (o.c + n) (x.L.length - (o.c + n)) (by omega)
    case hstk => exact stk_call_r4 hsp hstk hdc
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres2
      obtain ⟨e1, hdx2, he1L, hnoE, hskE, -⟩ := ws_step_pj (by omega) hnlf hres2
      have hdx2' : s2.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (o.c + n) + BitVec.ofNat 64 e1 := hdx2
      simp only [SkipWs.skipWsC]
      xrunH hk
      refine wpS_rd_r4 (a := x.base + BitVec.ofNat 64 (o.c + n)) (L := x.L.drop (o.c + n)) e1 .W8
        (addr := s2.regs.rdx.toBitVec) (by xent) (by simp only [Width.bytes, List.length_drop]; omega) hdx2'
        (fun r1 => ?_)
      have hrd1 : RdOK s2.regs.rdx.toBitVec 1 := by
        rw [hdx2', BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrL.sub (o.c + n + e1) 1 (by omega)
      rw [show Width.W8.bytes = 1 from rfl, Key.load8 _ e1 (by rw [List.length_drop]; omega)] at r1
      generalize hbc : (x.L.drop (o.c + n)).getD e1 0#8 = bc at r1
      xrunH hk
      · xend
        exact pg_give_r4' h14 h15 rfl hkept (by r4_drop hm)
      rename_i hcol0
      have hc2 : x.L[o.c + n + e1]? = some 0x3A#8 := getD_drop_r4 (by omega) (hbc.trans hcol0)
      have hno2 : 0x0A#8 ∉ x.L.take (o.c + n + e1 + 1) := nolf_succ_pj hnoE hc2 (by decide)
      rw [lend_drop_split_r4 x.base x.L (i := o.c + n) (n := e1 + 1) (by omega)]
      xcallHe hws with (⟨x.base + BitVec.ofNat 64 (o.c + n + (e1 + 1)), x.L.drop (o.c + n + (e1 + 1))⟩ : LineArgs)
        (frame := Fom3)
      case hd => omega
      case hmem =>
        simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, lineInv_drop_r4 hLA hno2⟩
        show s2.regs.rdx.toBitVec + 1#64 = _
        rw [hdx2']
        simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_assoc]
      case hacc =>
        show RdOK _ (x.L.drop (o.c + n + (e1 + 1))).length
        rw [List.length_drop]; exact hrL.sub (o.c + n + (e1 + 1)) (x.L.length - (o.c + n + (e1 + 1))) (by omega)
      case hstk => exact stk_call_r4 hsp hstk hdc
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s3 hres3
        obtain ⟨e2, hdx3, he2L, hnoE2, hskE2, -⟩ := ws_step_pj (a := o.c + n + (e1 + 1)) (by omega) hno2 hres3
        have hdx3' : s3.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (o.c + n + (e1 + 1) + e2) := by
          have e : s3.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (o.c + n + (e1 + 1)) + BitVec.ofNat 64 e2 := hdx3
          rw [e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        simp only [SkipWs.skipWsC]
        xrunH hk
        refine wpS_drow_r4 (by rw [PgTables.TabImg_def, desc_split_pk hok]; xent) (tabAcc_r4 hacc) hok hj'
          (fun _ rv' ro' _ hb20' hb24' => ?_)
        refine wpS_drowkind_r4 (by rw [PgTables.TabImg_def, desc_split_pk hok]; xent) (tabAcc_r4 hacc) hok hj' (fun rk' hb28' => ?_)
        have hspell' : parseStringRest (line (x.L.drop (o.c + 1))) =
            some (descSpell o.k j, line (x.L.drop (o.c + n))) := by rw [← hspell]; exact hps
        obtain ⟨hOM, hws'⟩ := omem_key_pj hoc hspell' hq hskE hc2 hskE2 (by omega) hnoE2
          ⟨by omega, by omega, by omega⟩
        have hAt : At x.L (o.c + n + (e1 + 1) + e2) := ⟨he2L, hnoE2, hws'⟩
        xrunH hk stops ["pg_line__onat", "pg_line__obool", "pg_line__olist", "pg_line__ostr", "pg_line__obinfo",
          "pg_line__ohints"]
        any_goals (
          first
            | xcut (.oval 1 { g with s16 := PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) } o j (o.c + n + (e1 + 1) + e2))
            | xcut (.oval 2 { g with s16 := PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) } o j (o.c + n + (e1 + 1) + e2))
            | xcut (.oval 3 { g with s16 := PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) } o j (o.c + n + (e1 + 1) + e2))
            | xcut (.oval 4 { g with s16 := PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) } o j (o.c + n + (e1 + 1) + e2))
            | xcut (.oval 5 { g with s16 := PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) } o j (o.c + n + (e1 + 1) + e2))
            | xcut (.oval 6 { g with s16 := PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) } o j (o.c + n + (e1 + 1) + e2))
          · rename_i hv
            have hv' := congrArg BitVec.toNat hv
            simp only [BitVec.toNat_ofNat] at hv'
            refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob,
              ⟨hj', hseen, hOM, by omega, hAt, ?_, ?_, rfl⟩, by omega, (by first | trivial | omega),
              (by first | trivial | omega), ?_⟩
            · exact hdx3'
            · rw [sw_off_r4]
            · rw [hsw]; exact ⟨seen_or_r4 hs32 hj32, sw_kind_r4 _ _⟩
          · simp only [FMem, W, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, PgTables.TabImg_def]
            rw [desc_split_pk hok, lend_split_r4 x.base x.L (j := o.c) (by omega),
              lend_drop_split_r4 x.base x.L (i := o.c) (n := n) (by omega),
              lend_drop_split_r4 x.base x.L (i := o.c + n) (n := e1 + 1) (by omega)]
            xsep hm
          · exact pm_lt_r4 x (by omega) (by omega) (by have := K_ge_r4 (pre := pre) x; omega))
        rename_i hn1 hn2 hn3 hn4 hn5 hn6
        have hv7 : drowVk o.k j = 7 := by
          have := vk_ne_r4 hn1; have := vk_ne_r4 hn2; have := vk_ne_r4 hn3
          have := vk_ne_r4 hn4; have := vk_ne_r4 hn5; have := vk_ne_r4 hn6
          omega
        have hlok : LOKc cap x.p g.wi := hinv.1.2.2.2
        have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.1.2
        have hW := hlacc.1
        rw [← h14] at hW
        have hw760 : WrOK (s.regs.r14.toBitVec + 760#64) 8 := hW.sub 760 8 (by omega)
        have hLAok := hlok.areas.1
        have hlbw : WrOK g.wi.c.LA.b (8 * g.wi.c.LA.W.length) := hlacc.2.1.2.2.1.1
        have hslot : WrOK s.regs.rsp.toBitVec 16 := stk_slot_r4 hsp hstk hdc
        have hslotR : RdOK s.regs.rsp.toBitVec 16 := RdOK.of_wr hslot
        simp only [pcells_r4, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, mr16_r4]
        rw [← h14, lend_drop_split_r4 x.base x.L (i := o.c + n + (e1 + 1)) (n := e2) (by omega)]
        simp only [sepConj_sepExists, sepExists_sepConj]
        refine wpS_ex_r4 (fun d0 => wpS_ex_r4 (fun d1 => ?_))
        xnormt
        xrunH hk
        have hκ : drowId o.k j = 1 := kind7_r4 o.k (objKind_mem_pk hok) j (List.mem_range.mpr hj') hv7
        xcallHe hlist with (⟨⟨x.base + BitVec.ofNat 64 (o.c + n + (e1 + 1) + e2), x.L.drop (o.c + n + (e1 + 1) + e2), s.regs.rsp.toBitVec, d0, d1,
          s.regs.r14.toBitVec, g.wi.c.LA.b, g.wi.c.LA.W, g.wi.c.LA.n, g.wi.c.fuel⟩, drowId o.k j, g.wi.ids⟩ : ListGA) (frame := Fom4)
        case hd => omega
        case hmem =>
          simp only [idListG, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          refine ⟨hdx3', lineInv_drop_r4 hLA hnoE2, rfl, rfl, hLAok.1, ?_, by rw [hκ]; exact Nat.le_refl _, by rw [hκ]; exact (show 1 ≤ 3 by decide), ?_, hinv.1.1.2,
            LineIn.drop hinv.2.2.2.2.2.2.has (by omega)⟩
          · show 8 * g.wi.c.LA.W.length < 2 ^ 64
            have := hLAok.2; omega
          · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (drowId o.k j))) = _
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        case hacc =>
          exact ⟨⟨rd_drop_r4 hrL (by omega), hslot, hlbw, hw760, RdOK.of_wr (hW.sub 768 8 (by omega)),
            hW.sub 64 8 (by omega)⟩, hinv.2.1.2.2.1.2.1, hW, hinv.2.1.2.2.1.2.2⟩
        case hstk => exact stk_call_r4 hsp hstk hdc
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (pg_end_r4' h14 h15 hkept hends (by r4_drop hm')))
        case hret =>
          intro s4 hres4
          try simp only [idListG]
          refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun us xs f hres2 => ?_)
          obtain ⟨nl, hdx4, hnL, hnnl, hpv, -, -, hxs19, hxsl, hf⟩ := hres2
          have hxsl' : g.wi.c.LA.n + xs.length ≤ g.wi.c.LA.W.length := hxsl
          simp only [NatList.Cells]
          xrunH hk
          have hnL' : nl ≤ (x.L.drop (o.c + n + (e1 + 1) + e2)).length := hnL
          have hnnl' : 0x0A#8 ∉ (x.L.drop (o.c + n + (e1 + 1) + e2)).take nl := hnnl
          have hpv' : parseValue (line (x.L.drop (o.c + n + (e1 + 1) + e2))) =
              some (.arr (us.map NatList.numJ), (line (x.L.drop (o.c + n + (e1 + 1) + e2))).drop nl) := hpv
          obtain ⟨hpos, hcvn, hnolf', hpv2⟩ := arr_step_r4 (a := (o.c + n + (e1 + 1) + e2)) (by omega) hnoE2 hnL' hnnl' hpv'
          have hcvnL : (o.c + n + (e1 + 1) + e2) + nl < x.L.length := lt_of_nolf_r4 hLA hnolf'
          have hOC := hOM _ ((o.c + n + (e1 + 1) + e2) + nl) (by omega) (by omega) hnolf' hpv2
          have hWl : (NatList.put g.wi.c.LA.W g.wi.c.LA.n xs).length = g.wi.c.LA.W.length :=
            put_length_r4 _ _ _ hxsl'
          obtain ⟨okvsP, hP⟩ := hdm.2
          obtain ⟨st', henc', hdmP, hget, hsame, hslt'⟩ :=
            oenc_drop_po (wi' := vimg_r4 g.wi f (NatList.put g.wi.c.LA.W g.wi.c.LA.n xs)) hok hj' henc hP hslt
              hseen hv7 (natList_numJ_r4 us) (keep_put_po g.wi.c.LA xs g.wi.c.LA.n (Nat.le_refl _) hxsl') rfl rfl
          have hdm' := hdm.step hok hj' hseen hslt (v := .arr (us.map NatList.numJ)) (rvN := .none) (rv := .none)
            (by rw [hv7]; simp [rvOf, natList_numJ_r4 us]) rfl hdmP hget hsame
          have hsrc' := src_step_po (j := j) hsrc (by omega) hsame
          have hdx4' : s4.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((o.c + n + (e1 + 1) + e2) + nl) := by
            have e : s4.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (o.c + n + (e1 + 1) + e2) + BitVec.ofNat 64 nl := hdx4
            rw [e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          xcut (.oafter { g with s16 := PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j), wi := vimg_r4 g.wi f (NatList.put g.wi.c.LA.W g.wi.c.LA.n xs) }
            { o with c := (o.c + n + (e1 + 1) + e2) + nl, okvs := o.okvs ++ [(descSpell o.k j, Json.arr (us.map NatList.numJ))], seen := o.seen ||| 2 ^ j, st := st' })
          · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
              ⟨pok_v_r4 hinv.1 hWl, pacc_v_r4 hinv.2.1 hWl, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
                hinv.2.2.2.2.2.1,
                ⟨LKeepCB.transC hinv.2.2.2.2.2.2.1 ⟨⟨rfl, rfl, by show f.toNat ≤ g.wi.c.fuel.toNat; dsimp only at hf; omega⟩, rfl, rfl, rfl, rfl⟩, hinv.2.2.2.2.2.2.2⟩⟩,
              h12, ⟨hpl, hr26, ha4, hkc, hok, hlm, hcv7, hat, (by show o.cv < (o.c + n + (e1 + 1) + e2) + nl; omega), hcvnL, hnolf', hw0,
                henc', hdm', hslt', hsrc', hbp⟩, ?_, hOC, hdx4'⟩
            rw [hsw]; exact seen_or_r4 hs32 hj32
          · simp only [FMem, pcells_r4, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, mr16_r4, xcap_v_r4]
            simp only [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.vimg_r4]
            simp only [W, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, PgTables.TabImg_def, sepConj_sepExists,
              sepExists_sepConj]
            rw [desc_split_pk hok, lend_split_r4 x.base x.L (j := o.c) (by omega),
              lend_drop_split_r4 x.base x.L (i := o.c) (n := n) (by omega),
              lend_drop_split_r4 x.base x.L (i := o.c + n) (n := e1 + 1) (by omega),
              lend_drop_split_r4 x.base x.L (i := o.c + n + (e1 + 1)) (n := e2) (by omega), hWl, ← h14]
            refine sat_ex_r4 (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n))
              (sat_ex_r4 (BitVec.ofNat 64 xs.length) ?_)
            xsep hm
          · exact pm_lt_r4 x (by omega) (by omega) (by have := K_ge_r4 (pre := pre) x; omega)

end ConLecheX86.F2.Prove.F1.Gap.PgL
