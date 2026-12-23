import ConLecheX86.F2.Prove.F1.Rn.RnParseCuts
import ConLecheX86.F2.Prove.F1.FrParseCopyC16
import ConLecheX86.F2.Prove.F1.FrParseHeadC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Link.Renum (DenseAt)
open ConLecheX86.Prove.F1 (line bytesU rd_at)
open ConLecheX86.Prove.F1.Lines (enc splitLines)
open ConLecheX86.Prove.F1.PgView (LImg)
open ConLecheX86.Prove.F1.PgLine (recOf plCode)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.RenumLines (streamR linesR)
open ConLecheX86.Prove.F1.Rn
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.FrViewC16 (FrArgs)
open ConLecheX86.F2.Prove.Twin (frParseCT)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB lineFcB)

namespace ConLecheX86.F2.Prove.F1.Rn.RnParse

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-! ## The frame -/

omit [XHost] in
theorem absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
/-- The frame's grant of `dc + 32` bytes below the entry's `rsp` `r + 24`. -/
theorem grant_frame (r : BitVec 64) (dc : Nat) (hd : dc + 32 < 2 ^ 64) :
    memRegion (r + 24#64 - BitVec.ofNat 64 (dc + 32)) (dc + 32) =
      memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc))) := by
  rw [region_top_split (n := 8) (by omega) hd, show dc + 32 - 8 = dc + 24 by omega,
    show r + 24#64 - BitVec.ofNat 64 8 = r + 16#64 by bv_omega,
    region_top_split (r := r + 16#64) (n := 8) (by omega) (by omega), show dc + 24 - 8 = dc + 16 by omega,
    show r + 16#64 - BitVec.ofNat 64 8 = r + 8#64 by bv_omega,
    ConLecheX86.F2.Prove.F1.FrParseC16.grant_fh r dc (by omega)]

/-- The call's memory with TAIL's region in front. -/
def EntryRest (x : FrArgs V (Wv cap pre)) (B S : BitVec 64) : SepProp :=
  (x.base ↦ᵣ x.B) ∗ ((S + 744#64) ↦₆₄ x.tb) ∗ ((S + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗
    (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (Wv cap pre).ro ∗ PCells V (Wv cap pre) B S x.q ∗
    TabCells S zeroTabs

theorem pre_front (room : Room) (x : FrArgs V (Wv cap pre)) (t : MachineData) :
    (rnParseCT V (Wv cap pre) room).pre x t.noMem =
      (memRegion x.tb x.pb ∗ EntryRest V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec) := by
  simp only [rnParseCT, rnFrontCT, frParseCT, EntryRest]
  ac_rfl

/-- The memory after the prologue, as the cuts hold it. -/
theorem mem_entry {dc : Nat} (hdc : dc + 40 < 2 ^ 64) {x : FrArgs V (Wv cap pre)} {R TL : SepProp} {ra : Int64}
    {t : MachineData} {r : BitVec 64} {m : Mem 64}
    (hm : m ⊨ (r - 16#64) ↦₆₄ t.regs.rbp.toBitVec ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dc + 16)) (dc + 16) ∗
      (r - 8#64) ↦₆₄ t.regs.rbx.toBitVec ∗ r ↦₆₄ ra.toBitVec ∗
        (TL ∗ EntryRest V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec) ∗ R) :
    m ⊨ RnMem V cap pre dc x R ra t TL zeroTabs x.q (r - 24#64) := by
  have e : r - 16#64 = (r - 24#64) + 8#64 := by bv_omega
  have e3 : r - 8#64 = (r - 24#64) + 16#64 := by bv_omega
  have e4 : r - 24#64 + 24#64 = r := by bv_omega
  rw [e, ConLecheX86.F2.Prove.F1.FrParseC16.grant_fh _ _ (by omega), e3] at hm
  simp only [EntryRest] at hm
  simp only [RnMem]
  rw [e4]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : FrArgs V (Wv cap pre)) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V cap pre room dc x R ra t).Region ((rnParseCT V (Wv cap pre) room).Outcome (dc + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hal, ⟨⟨⟨hdi, hsi, hBl, hok⟩, hdense⟩, hpos, h16⟩,
    ⟨⟨hrB, hrT, hrP, hrtb, hwtb, hrN, hacc⟩, htacc⟩, ⟨hsr, hsw⟩, hdc⟩ := hpre
  have hpb := x.hpb
  have hM : ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 32)) (dc + 32) ∗
        ((rnParseCT V (Wv cap pre) room).pre x t.noMem ∗ R)) =
      (memRegion x.tb x.pb ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 32)) (dc + 32) ∗
          (EntryRest V cap pre x s.regs.r15.toBitVec s.regs.r14.toBitVec ∗ R))) := by
    rw [pre_front, h14, h15]; ac_rfl
  rw [hM]
  refine wpS_open_region (by omega) fun T hT => ?_
  simp only [EntryRest]
  xrun hk
  · xend
    refine Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, Kept.intro⟩, ?_⟩
    simp only [sepConj_assoc] at hm
    replace hm := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
    repeat (first | exact hm | replace hm := absorb hm)
  · rename_i hc
    have hc' : x.B.length + 65 ≤ x.pb := by
      rw [hsi] at hc
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat] at hc
      omega
    have hstk : StackAt (dc + 32) t.regs.rsp.toBitVec := by rw [← hsp]; exact ⟨hsr, hsw⟩
    xcut (.copy 0 T)
    · refine ⟨⟨by rw [← hsp]; bv_omega, by bv_omega, h12, h13, h14, h15, hdf, hpos, hBl, hok, hdense, hrB, h14 ▸ hrT,
        h14 ▸ hrP, hrtb, hwtb, h15 ▸ h14 ▸ hacc, h14 ▸ htacc, hstk, hdc⟩, hc', hpos, rfl, by rw [hsi, Nat.sub_zero],
        hdi.trans (by simp), by simp, hT, rfl⟩
    · refine mem_entry V cap pre hdc ?_
      rw [hbx, hbp, h14, h15] at hm
      simp only [EntryRest]
      xsep hm
    · omega

/-- TAIL's part of the cuts' memory in front. -/
theorem rnMem_front (dc : Nat) (x : FrArgs V (Wv cap pre)) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp)
    (T3 : TabImg) (q : PImg V (Wv cap pre)) (r : BitVec 64) :
    RnMem V cap pre dc x R ra t TL T3 q r = (TL ∗ RnMem V cap pre dc x R ra t emp T3 q r) := by
  simp only [RnMem, emp_sepConj]
  ac_rfl

/-- The input's bytes in front of the cuts' memory. -/
theorem rnMem_bytes (dc : Nat) (x : FrArgs V (Wv cap pre)) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp)
    (T3 : TabImg) (q : PImg V (Wv cap pre)) (r : BitVec 64) :
    RnMem V cap pre dc x R ra t TL T3 q r ⊢ (x.base ↦ᵣ x.B) ∗ (((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r 8 ∗
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
      ((((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ TL ∗
        (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (Wv cap pre).ro ∗
        PCells V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∗ TabCells t.regs.r14.toBitVec T3) ∗ R)) := by
  apply Entails.of_eq
  simp only [RnMem]
  ac_rfl

/-- A byte store into TAIL at offset `off`. -/
theorem wr_tail {dc : Nat} {x : FrArgs V (Wv cap pre)} {R : SepProp} {ra : Int64} {t : MachineData} {T3 : TabImg}
    {q : PImg V (Wv cap pre)} {r : BitVec 64} {T : List (BitVec 8)} {a : BitVec 64} {off : Nat} (v : BitVec 8)
    (ha : a = x.tb + BitVec.ofNat 64 off) (hoff : off + 1 ≤ T.length) :
    X86WP.MemWr (Satisfies (RnMem V cap pre dc x R ra t (x.tb ↦ₛ T) T3 q r)) a .W8 v
      (Satisfies (RnMem V cap pre dc x R ra t (x.tb ↦ₛ replaceWindow T off 1 (bytesW .W8 v)) T3 q r)) := by
  subst ha
  rw [rnMem_front, rnMem_front V cap pre dc x R ra t (x.tb ↦ₛ replaceWindow T off 1 (bytesW .W8 v))]
  exact MemWr.of_bytes_at (P := (x.tb ↦ₛ T) ∗ RnMem V cap pre dc x R ra t emp T3 q r) (a := x.tb) (bs := T) (off := off)
    (w := .W8) (v := v) (entails_refl _) (by simpa using hoff)

/-- A byte load from TAIL at offset `off`. -/
theorem rd_tail {dc : Nat} {x : FrArgs V (Wv cap pre)} {R : SepProp} {ra : Int64} {t : MachineData} {T3 : TabImg}
    {q : PImg V (Wv cap pre)} {r : BitVec 64} {T : List (BitVec 8)} {a : BitVec 64} {off : Nat}
    (ha : a = x.tb + BitVec.ofNat 64 off) (hoff : off + 1 ≤ T.length) :
    X86WP.MemRd (Satisfies (RnMem V cap pre dc x R ra t (x.tb ↦ₛ T) T3 q r)) a .W8
      (wordOfBytes .W8 ((T.drop off).take 1)) := by
  subst ha
  rw [rnMem_front]
  exact MemRd.of_bytes_at (entails_refl _) (by simpa using hoff)

set_option maxHeartbeats 4000000 in
theorem r_copy {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : FrArgs V (Wv cap pre)) (R : SepProp)
    (ra : Int64) (t : MachineData) (i : Nat) (T : List (BitVec 8)) :
    (cuts V cap pre room dc x R ra t).Region ((rnParseCT V (Wv cap pre) room).Outcome (dc + 32) x R ra t) (.copy i T) := by
  xenter hk
  obtain ⟨hR, hc, hi, hbx, hcx, hsi, hdi, hTl, hTk⟩ := hpre
  have hpb := x.hpb
  have r0 := rd_at (addr := s.regs.rsi.toBitVec) i .W8
    (rnMem_bytes V cap pre dc x R ra t (x.tb ↦ₛ T) zeroTabs x.q s.regs.rsp.toBitVec) (by simp only [Width.bytes]; omega) hsi
  have hrd : X86WP.RdOK s.regs.rsi.toBitVec 1 := by rw [hsi]; exact hR.rB.sub i 1 (by omega)
  have hwd : X86WP.WrOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hR.wT.sub i 1 (by omega)
  have w0 := wr_tail V cap pre (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (T3 := zeroTabs) (q := x.q)
    (r := s.regs.rsp.toBitVec) (T := T) (wordOfBytes .W8 (List.take 1 (List.drop i x.B))) hdi (by omega)
  xrun hk
  ·
    rename_i hz
    have hi1 : i + 1 < x.B.length := by
      rcases Nat.lt_or_ge (i + 1) x.B.length with h | h
      · exact h
      · exfalso
        rw [hcx, show x.B.length - i = 1 by omega] at hz
        exact absurd hz (by decide)
    xcut (.copy (i + 1) (replaceWindow T i 1 (bytesW .W8 (wordOfBytes .W8 (List.take 1 (List.drop i x.B))))))
    · refine ⟨⟨hR.rsp, hR.al, hR.r12, hR.r13, hR.r14, hR.r15, hR.df, hR.pos, hR.len, hR.ok, hR.dense, hR.rB, hR.r744,
        hR.r2168, hR.rT, hR.wT, hR.acc, hR.tacc, hR.stk, hR.hdc⟩, hc, hi1, hbx, ?_, ?_, ?_, ?_, ?_⟩
      · show s.regs.rcx.toBitVec - 1#64 = _
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := hR.len; omega
      · show s.regs.rsi.toBitVec + 1#64 = _
        rw [hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      · (try simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, bytesW_length,
          Width.bytes]); omega
      · rw [ConLecheX86.Prove.F1.take1_of_lt hi, ConLecheX86.F2.Prove.F1.FrParseC16.wob8_fc,
          ConLecheX86.F2.Prove.F1.FrParseC16.bytesW8_fc]
        exact ConLecheX86.F2.Prove.F1.FrParseC16.take_rw_fc hi (by omega) hTk rfl
    · exact hm
    · omega
  ·
    rename_i hz
    have hie : i + 1 = x.B.length := by
      rw [hcx] at hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      have := hR.len; omega
    obtain ⟨T1, hT1⟩ : ∃ T1, T1 = replaceWindow T i 1 (bytesW .W8 (wordOfBytes .W8 (List.take 1 (List.drop i x.B)))) :=
      ⟨_, rfl⟩
    rw [← hT1]
    have hl1 : T1.length = x.pb := by
      rw [hT1]
      (try simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, bytesW_length,
        Width.bytes]); omega
    have ht1 : T1.take (i + 1) = x.B := by
      rw [hT1, ConLecheX86.Prove.F1.take1_of_lt hi, ConLecheX86.F2.Prove.F1.FrParseC16.wob8_fc,
        ConLecheX86.F2.Prove.F1.FrParseC16.bytesW8_fc,
        ConLecheX86.F2.Prove.F1.FrParseC16.take_rw_fc hi (by omega) hTk rfl, hie, List.take_length]
    have hb1 : wordOfBytes .W8 (List.take 1 (List.drop i T1)) = x.B[i] := by
      have hi1 : i < T1.length := by omega
      rw [ConLecheX86.Prove.F1.take1_of_lt hi1, ConLecheX86.F2.Prove.F1.FrParseC16.wob8_fc]
      have e : (T1.take (i + 1))[i]? = x.B[i]? := by rw [ht1]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi] at e
      exact Option.some.inj e
    have hgl : x.B.getLast? = some x.B[i] := by
      rw [List.getLast?_eq_getElem?, show x.B.length - 1 = i by omega, List.getElem?_eq_getElem hi]
    have r1 := rd_tail V cap pre (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (T3 := zeroTabs) (q := x.q)
      (r := s.regs.rsp.toBitVec) (T := T1) hdi (by omega)
    have hdi1 : s.regs.rdi.toBitVec + 1#64 = x.tb + BitVec.ofNat 64 (i + 1) := by
      rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have w1 := wr_tail V cap pre (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (T3 := zeroTabs) (q := x.q)
      (r := s.regs.rsp.toBitVec) (T := T1) (10#8) hdi1 (by omega)
    have hrd1 : X86WP.RdOK s.regs.rdi.toBitVec 1 := X86WP.RdOK.of_wr hwd
    have hwd1 : X86WP.WrOK (s.regs.rdi.toBitVec + 1#64) 1 := by rw [hdi1]; exact hR.wT.sub (i + 1) 1 (by omega)
    have hreg : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
        s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → Reg V cap pre dc x t s' :=
      fun s' h1 h2 h3 h4 h5 h6 => ⟨by rw [h1]; exact hR.rsp, by rw [h1]; exact hR.al, h2.trans hR.r12, h3.trans hR.r13,
        h4.trans hR.r14, h5.trans hR.r15, h6.trans hR.df, hR.pos, hR.len, hR.ok, hR.dense, hR.rB, hR.r744,
        hR.r2168, hR.rT, hR.wT, hR.acc, hR.tacc, hR.stk, hR.hdc⟩
    xrun hk
    ·
      rename_i hlf
      rw [hb1] at hlf
      have hcp : copyOf x.B = x.B := by
        simp only [copyOf, ConLecheX86.Prove.F1.FrParseC16.tailOf, hgl, hlf, ite_true, List.append_nil, List.drop_zero]
      xcut (.lf T1)
      · refine ⟨hreg _ rfl rfl rfl rfl rfl rfl, hc, hbx, ?_, hl1, ?_⟩
        · rw [hcp, ← hie]; exact hdi1
        · rw [hcp, ← hie, ht1]
      · exact hm
      · omega
    ·
      rename_i hlf
      rw [hb1] at hlf
      have hne : x.B[i] ≠ 0x0A#8 := by
        intro h; rw [h] at hlf; exact absurd hlf (by decide)
      have hcp : copyOf x.B = x.B ++ [0x0A#8] := by
        simp only [copyOf, ConLecheX86.Prove.F1.FrParseC16.tailOf, hgl, Option.some.injEq, hne, ite_false, List.drop_zero]
      have hcl : (copyOf x.B).length = i + 2 := by rw [hcp, List.length_append, List.length_singleton, ← hie]
      xcut (.lf (replaceWindow T1 (i + 1) 1 (bytesW .W8 10#8)))
      · refine ⟨hreg _ rfl rfl rfl rfl rfl rfl, hc, hbx, ?_, ?_, ?_⟩
        · show s.regs.rdi.toBitVec + 2#64 = _
          rw [hcl, hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        · (try simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, bytesW_length,
            Width.bytes]); omega
        · rw [hcl, ConLecheX86.F2.Prove.F1.FrParseC16.bytesW8_fc,
            ConLecheX86.F2.Prove.F1.FrParseC16.take_rw_fc (C := copyOf x.B) (i := i + 1) (by omega) (by omega) ?_ (b := 10#8) ?_,
            List.take_of_length_le (by omega)]
          · rw [ht1, hcp, List.take_append, hie, List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
          · simp only [hcp]
            rw [List.getElem_append_right (by omega)]
            simp [hie]
      · exact hm
      · omega

/-! ## The calls -/

/-- The kept facts at another state with the same frame. -/
theorem Reg.at_state {dc : Nat} {x : FrArgs V (Wv cap pre)} {t s s' : MachineData} (hR : Reg V cap pre dc x t s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.r12 = s.regs.r12) (h3 : s'.regs.r13 = s.regs.r13)
    (h4 : s'.regs.r14 = s.regs.r14) (h5 : s'.regs.r15 = s.regs.r15) (h6 : s'.df = false) : Reg V cap pre dc x t s' :=
  ⟨by rw [h1]; exact hR.rsp, by rw [h1]; exact hR.al, h2.trans hR.r12, h3.trans hR.r13, h4.trans hR.r14,
    h5.trans hR.r15, h6, hR.pos, hR.len, hR.ok, hR.dense, hR.rB, hR.r744, hR.r2168, hR.rT, hR.wT, hR.acc, hR.tacc,
    hR.stk, hR.hdc⟩

omit [XHost] in
theorem lines_le_enc (ls : List (List UInt8)) : ls.length ≤ (enc ls).length := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons l ls ih => rw [enc_cons_length]; simp only [List.length_cons]; omega

omit [XHost] in
theorem copy_length_le (B : List (BitVec 8)) : (copyOf B).length ≤ B.length + 1 := by
  rw [copyOf, ConLecheX86.Prove.F1.FrParseC16.tailOf_length]; split <;> omega

/-- The post of a lent call opened, with two and with three ghost values: the lent bytes go to the frame. -/
theorem openL2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B O F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ ∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) := by
  have e : (A ∗ B ∗ ((O ∗ ∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) =
      ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ (A ∗ B ∗ (O ∗ F))) := by ac_rfl
  rw [e]
  rintro m ⟨hh, hp, hk⟩
  rw [sepExists_sepConj] at hp; obtain ⟨a, hp⟩ := hp; dsimp only at hp
  rw [sepExists_sepConj] at hp; obtain ⟨b, hp⟩ := hp; dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  have e2 : (C a b ∗ (A ∗ B ∗ (O ∗ F))) = (A ∗ B ∗ (C a b ∗ (O ∗ F))) := by ac_rfl
  rw [e2] at hp
  exact h a b hp.1 m ⟨hh, hp.2, hk⟩

theorem open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) := by
  have := openL2 (p := p) (Q := Q) (E := E) (s := s) (A := A) (B := B) (O := emp) (F := F) (φ := φ) (C := C) (fun a b hφ => by rw [emp_sepConj]; exact h a b hφ)
  rwa [emp_sepConj] at this

theorem openL3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B O F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) := by
  have e : (A ∗ B ∗ ((O ∗ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) =
      ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ (A ∗ B ∗ (O ∗ F))) := by ac_rfl
  rw [e]
  rintro m ⟨hh, hp, hk⟩
  rw [sepExists_sepConj] at hp; obtain ⟨a, hp⟩ := hp; dsimp only at hp
  rw [sepExists_sepConj] at hp; obtain ⟨b, hp⟩ := hp; dsimp only at hp
  rw [sepExists_sepConj] at hp; obtain ⟨c, hp⟩ := hp; dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  have e2 : (C a b c ∗ (A ∗ B ∗ (O ∗ F))) = (A ∗ B ∗ (C a b c ∗ (O ∗ F))) := by ac_rfl
  rw [e2] at hp
  exact h a b c hp.1 m ⟨hh, hp.2, hk⟩

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` is `r + 24`). -/
theorem stk_call {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 24#64) (hstk : StackAt (dc + 32) tr) :
    StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 24#64 - BitVec.ofNat 64 (dc + 32) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- A give-up of a callee called at `s`: `rn_parse`'s end. -/
theorem end_call {room : Room} {dc : Nat} {x : FrArgs V (Wv cap pre)} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hends : GiveUpAt s a st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (rnParseCT V (Wv cap pre) room).Outcome (dc + 32) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.intro⟩, hm⟩

macro "drop_all " h:ident : tactic =>
  `(tactic| (simp only [sepConj_assoc] at $h:ident; repeat (first | exact $h:ident | replace $h:ident := absorb $h:ident)))

omit [XHost] in
theorem tabCells_eq (S : BitVec 64) (T3 : TabImg) :
    TabCells S T3 = (ConLecheX86.Prove.Store.pointsToWords32 (S + 54525952#64) T3.names ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 58720256#64) T3.levels ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 62914560#64) T3.exprs) := rfl

/-- The tables when the header is read: name 0 and level 0 are bound. -/
def startTabs : TabImg := ⟨zeroTab.set 0 1#32, zeroTab.set 0 1#32, zeroTab⟩

omit [XHost] in
theorem startTabs_ok : TabsOK .start startTabs := ⟨TabOK.start, TabOK.start, TabOK.zeros⟩

set_option maxHeartbeats 8000000 in
theorem r_lf {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgReadCT V cap pre).Meets dc (Kraken.Labels.label! "pg_line")) (x : FrArgs V (Wv cap pre)) (R : SepProp)
    (ra : Int64) (t : MachineData) (T : List (BitVec 8)) :
    (cuts V cap pre room dc x R ra t).Region ((rnParseCT V (Wv cap pre) room).Outcome (dc + 32) x R ra t) (.lf T) := by
  xenter hk
  obtain ⟨hR, hc, hbx, hdi, hTl, hTk⟩ := hpre
  have h14 := hR.r14; have h15 := hR.r15
  have hz : zeroTabs = ⟨zeroTab, zeroTab, zeroTab⟩ := by unfold zeroTabs; rfl
  have hzl : zeroTab.length = 1048576 := zeroTab_length
  have hw1 : WrOK (s.regs.r14.toBitVec + 54525952#64) 4 := by
    rw [h14]; have := hR.tacc.1.sub 0 4 (by unfold tabLen; omega); simpa [tabAt] using this
  have hw2 : WrOK (s.regs.r14.toBitVec + 58720256#64) 4 := by
    rw [h14]; have := hR.tacc.2.1.sub 0 4 (by unfold tabLen; omega); simpa [tabAt] using this
  have hlrd := lend_read V cap pre hV hpg
  obtain ⟨hd, rest, hsl, hLAT, hlineT, hLsAT, hlenT⟩ :=
    ConLecheX86.Prove.F1.FrParseC16.tail_head hR.pos hTl hc hTk x.pb_lt
  have hacc' : PAcc V (Wv cap pre) s.regs.r15.toBitVec s.regs.r14.toBitVec x.q := by rw [h14, h15]; exact hR.acc
  simp only [RnMem]
  rw [← h14, ← h15, hz, tabCells_eq]
  xrun hk
  xcallHe hlrd with (⟨x.p, x.q, x.tb, T, true⟩ : PgArgs V (Wv cap pre)) (frame := G1)
  case hd => have := hR.hdc; omega
  case hmem =>
    simp only [lendC, rdOwn, rdQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine entails_trans (ConLecheX86.F2.Prove.F1.FrParseC16.dup_fk (X := ?dupK1) (Wv cap pre).roPlain ?dupK1a ?dupK1b) ?dupK1c
    case dupK1a => xent
    case dupK1b => xent
    case dupK1c => xent
  case hal => exact hR.al
  case hdf => exact hR.df
  case hargs => exact ⟨hbx, rfl, hLAT, hR.ok⟩
  case hacc => exact ⟨by rw [hTl]; exact hR.rT, hacc'⟩
  case hstk => exact stk_call hR.rsp hR.stk
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (end_call V cap pre h14 h15 hends ?_))
    drop_all hm'
  case hret =>
    intro s1 hres1
    simp only [lendC, rdOwn, rdQ']
    refine openL3 (fun wi1 pl idx hφ1 => ?_)
    obtain ⟨hrec1, hpl1, -, hok1, hacc1, hkp1⟩ := hφ1
    have hres1' : s1.regs.rdx.toBitVec = x.tb + BitVec.ofNat 64 ((line T).length + 1) := hres1
    xrun hk
    have hcl := copy_length_le x.B
    have hle := lines_le_enc rest
    have hlenT' : hd.length + 1 + (enc rest).length = (copyOf x.B).length := hlenT
    xcut (.line rest (hd.length + 1) T x.p (withWi V x.q wi1) .start startTabs)
    · refine ⟨hR.at_state V cap pre rfl rfl rfl rfl rfl rfl, ?_, ?_, hTl, by omega, hLsAT, ?_, hok1, ?_, Grow2.refl _, hkp1,
        ⟨rfl, rfl, rfl, rfl⟩, startTabs_ok, CountsAt.start hR.dense hok1.1⟩
      · show s1.regs.rdx.toBitVec = _
        rw [hres1', hlineT]
      · show s.regs.rdi.toBitVec = _
        rw [hdi, hlenT']
      · rw [hsl, ConLecheX86.Prove.F1.RenumLines.streamR_cons, headStepR_of (hlineT ▸ hrec1) hpl1]
      · rw [← h14, ← h15]; exact hacc1
    · simp only [RnMem]
      rw [← h14, ← h15, tabCells_eq]
      show m ⊨ _
      unfold startTabs
      xsep hm
    · omega

/-- A return of `rn_parse`: what the contract's outcome asks, from the memory at the cut's `rsp` `r`. -/
theorem ret {room : Room} {dc : Nat} (hdc : dc + 40 < 2 ^ 64) {x : FrArgs V (Wv cap pre)} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} {T : List (BitVec 8)} (hT : T.length = x.pb) (p' : PState)
    (q' : PImg V (Wv cap pre)) (m' : RenMap) (T3 : TabImg)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (hres : streamR (applyLineMF2 room) (x.p, .start) (splitLines (bytesU x.B)) = .ok (p', m') ∧
      POK V (Wv cap pre) p' q' ∧ PAcc V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧
      Grow2 x.q.img q'.img ∧ (Wv cap pre).keep x.q.wi q'.wi ∧ IdKeep x.q.ids q'.ids)
    (hm : st.dmem ⊨ RnMem V cap pre dc x R ra t (x.tb ↦ₛ T) T3 q' r) :
    (rnParseCT V (Wv cap pre) room).Outcome (dc + 32) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, ?_⟩, Kept.intro, trivial⟩
  apply sysv_ret_mem (by omega)
  rw [hr, grant_frame r dc (by omega)]
  simp only [rnParseCT, rnFrontCT, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right p' (Entails.sepExists_right q' (Entails.sepExists_right m' (Entails.sepExists_right T3
      (SepProp.pure_intro hres)))))))) ?_
  have hb : (x.tb ↦ₛ T) ⊢ memRegion x.tb x.pb := by rw [← hT]; exact pointsToBytes_memRegion _ _
  rw [rnMem_front] at hm
  have hm1 := Satisfies.mono (sepConj_mono_left hb) hm
  simp only [RnMem, emp_sepConj] at hm1
  refine Satisfies.mono ?_ hm1
  refine Entails.trans (Q := (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
      memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
      (((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
        ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗
        (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (Wv cap pre).ro ∗
        PCells V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∗ TabCells t.regs.r14.toBitVec T3) ∗ R))))
    (Entails.of_eq (by ac_rfl)) ?_
  refine Entails.trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))) (Entails.of_eq (by ac_rfl))

set_option maxHeartbeats 8000000 in
theorem r_line {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgReadCT V cap pre).Meets dc (Kraken.Labels.label! "pg_line"))
    (hrl : (rnLineCT V cap pre).Meets dc (Kraken.Labels.label! "rn_line"))
    (hap : (pgApplyCT V cap pre room).Meets dc (Kraken.Labels.label! "pg_apply")) (x : FrArgs V (Wv cap pre))
    (R : SepProp) (ra : Int64) (t : MachineData) (ls : List (List UInt8)) (o : Nat) (T : List (BitVec 8)) (p' : PState)
    (q' : PImg V (Wv cap pre)) (m' : RenMap) (T3 : TabImg) :
    (cuts V cap pre room dc x R ra t).Region ((rnParseCT V (Wv cap pre) room).Outcome (dc + 32) x R ra t)
      (.line ls o T p' q' m' T3) := by
  xenter hk
  obtain ⟨hR, hbx, hbp, hTl, hol, hLs, hfold, hok, hacc, hgr, hkp, hid, htabs, hcnt⟩ := hpre
  have h14 := hR.r14; have h15 := hR.r15
  have hpb := x.hpb
  have hstk := hR.stk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hR.rsp] at hsr hsw
  have hlrd := lend_read V cap pre hV hpg
  have hlap := lend_apply V cap pre hV hap
  simp only [RnMem]
  rw [← h14, ← h15]
  cases ls with
  | nil =>
    have heq : s.regs.rbx.toBitVec = s.regs.rbp.toBitVec := by rw [hbx, hbp]; rfl
    xrun hk
    xend
    refine ret V cap pre hR.hdc hTl p' q' m' T3 hR.rsp rfl hR.df ⟨rfl, rfl, hR.r12, hR.r13, h14, h15⟩
      ⟨hfold, hok, hacc, hgr, hkp, hid⟩ ?_
    simp only [RnMem]
    rw [← h14, ← h15]
    exact hm
  | cons l rest =>
    obtain ⟨hLA, hline, hLsA⟩ := linesAt_head hLs
    have hen := enc_cons_length l rest
    have hoT : o ≤ T.length := by omega
    have hne : s.regs.rbx.toBitVec ≠ s.regs.rbp.toBitVec := by
      rw [hbx, hbp, hen]
      intro h
      have h1 := congrArg (fun a => (a - x.tb).toNat) h
      simp only [ConLecheX86.Prove.F1.off_toNat (show o < 2 ^ 64 by omega),
        ConLecheX86.Prove.F1.off_toNat (show o + (l.length + 1 + (enc rest).length) < 2 ^ 64 by omega)] at h1
      omega
    have hacc' : PAcc V (Wv cap pre) s.regs.r15.toBitVec s.regs.r14.toBitVec q' := by rw [h14, h15]; exact hacc
    have htacc : TabAcc s.regs.r14.toBitVec := by rw [h14]; exact hR.tacc
    have hrL : RdOK (x.tb + BitVec.ofNat 64 o) (T.drop o).length := by
      rw [List.length_drop, hTl]; exact hR.rT.sub _ _ (by omega)
    rw [ConLecheX86.F2.Prove.F1.FrParseC16.own_split_fk x.tb T hoT]
    xrun hk
    xcallHe hlrd with (⟨p', q', x.tb + BitVec.ofNat 64 o, T.drop o, false⟩ : PgArgs V (Wv cap pre)) (frame := G1)
    case hd => have := hR.hdc; omega
    case hmem =>
      simp only [lendC, rdOwn, rdQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine entails_trans (ConLecheX86.F2.Prove.F1.FrParseC16.dup_fk (X := ?dupK1) (Wv cap pre).roPlain ?dupK1a ?dupK1b) ?dupK1c
      case dupK1a => xent
      case dupK1b => xent
      case dupK1c => xent
    case hal => exact hR.al
    case hdf => exact hR.df
    case hargs => exact ⟨hbx, rfl, hLA, hok⟩
    case hacc => exact ⟨hrL, hacc'⟩
    case hstk => exact stk_call hR.rsp hR.stk
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (end_call V cap pre h14 h15 hends ?_))
      drop_all hm'
    case hret =>
      intro s1 hres1
      simp only [lendC, rdOwn, rdQ']
      refine openL3 (fun wi1 pl idx hφ1 => ?_)
      obtain ⟨hrec1, hpl1, hat1, hok1, hacc1, hkp1⟩ := hφ1
      have hres1' : s1.regs.rdx.toBitVec = x.tb + BitVec.ofNat 64 o + BitVec.ofNat 64 ((line (T.drop o)).length + 1) := hres1
      xrun hk
      xcallHe hrl with (⟨p', withWi V q' wi1, x.tb + BitVec.ofNat 64 o, T.drop o, pl, idx, m', T3⟩ : RlArgs V cap pre)
        (frame := G2)
      case hd => have := hR.hdc; omega
      case hmem =>
        simp only [rnLineCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hR.al
      case hdf => rfl
      case hargs => exact ⟨rfl, hat1, code_ne_header hpl1, htabs, hcnt, hok1⟩
      case hacc => exact ⟨hacc1, htacc⟩
      case hstk => exact stk_call hR.rsp hR.stk
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (end_call V cap pre h14 h15 hends ?_))
        drop_all hm'
      case hret =>
        intro s2 _
        simp only [rnLineCT]
        refine open2 (fun wi2 T3' hφ2 => ?_)
        obtain ⟨hat2, hfree, htabs2, hok2, hacc2, hkp2⟩ := hφ2
        xrun hk
        xcallHe hlap with (⟨p', withWi V (withWi V q' wi1) wi2, x.tb + BitVec.ofNat 64 o, T.drop o, renPl m' pl,
          renIdx m' idx⟩ : ApArgs V cap pre) (frame := G3)
        case hd => have := hR.hdc; omega
        case hmem =>
          simp only [lendC, apOwn, apQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xent
        case hal => exact hR.al
        case hdf => rfl
        case hargs => exact ⟨rfl, hat2, by rw [plCode_renPl]; exact code_ne_header hpl1, hok2⟩
        case hacc => exact ⟨hrL, hacc2⟩
        case hstk => exact stk_call hR.rsp hR.stk
        case hend =>
          intro ra' a' s' hends hm'
          refine Runs.done (Or.inl (end_call V cap pre h14 h15 hends ?_))
          drop_all hm'
        case hret =>
          intro s3 _
          simp only [lendC, apOwn, apQ']
          refine openL2 (fun p2 q2 hφ3 => ?_)
          obtain ⟨happ, hok3, hacc3, hgr3, hkp3, hid3⟩ := hφ3
          xrun hk
          xcut (.line rest (o + (l.length + 1)) T p2 q2 (after m' idx) T3')
          · refine ⟨hR.at_state V cap pre rfl rfl rfl rfl rfl rfl, ?_, ?_, hTl, by omega, ?_, ?_, hok3, ?_,
              PsView.Grow2.trans' hgr hgr3, (Wv cap pre).keep_trans hkp (LKeepCB.trans hkp1 (LKeepCB.trans hkp2 hkp3)),
              hid.trans' hid3, htabs2, CountsAt.step hcnt hat1 hok1.1 hok3.1 happ⟩
            · show s1.regs.rdx.toBitVec = _
              rw [hres1', hline, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
            · show s.regs.rbp.toBitVec = _
              rw [hbp, hen]; congr 2; omega
            · rw [← List.drop_drop]; exact hLsA
            · rw [hfold, ConLecheX86.Prove.F1.RenumLines.linesR_cons, lineStepR_of (hline ▸ hrec1) hat1 hfree happ]
            · rw [← h14, ← h15]; exact hacc3
          · simp only [RnMem]
            rw [← h14, ← h15, ConLecheX86.F2.Prove.F1.FrParseC16.own_split_fk x.tb T hoT]
            xsep hm
          · simp only [List.length_cons]; omega

/-- **`rn_parse` meets its contract**: for every input of 1 byte to 16 MiB, every placement of the code and every
caller's frame, given the contracts of `pg_line`'s read, of `rn_line` and of `pg_apply`. -/
theorem rn_parse_meets_code {k : Nat} (hk : XInfixAt code k) (room : Room) {dc : Nat} (hdc : dc + 40 < 2 ^ 64)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgReadCT V cap pre).Meets dc (Kraken.Labels.label! "pg_line"))
    (hrl : lineC.Meets dc (Kraken.Labels.label! "rn_line"))
    (hap : (pgApplyCT V cap pre room).Meets dc (Kraken.Labels.label! "pg_apply")) :
    (rnParseCT V (Wv cap pre) room).Meets (dc + 32) (Kraken.Labels.label! "rn_parse") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hrl' := rn_line_lift V cap pre hrl
  exact (cuts V cap pre room dc x R ra t).runs_label
    (fun
      | .entry => r_entry V cap pre hk room dc x R ra t
      | .copy i T => r_copy V cap pre hk room dc x R ra t i T
      | .lf T => r_lf V cap pre hk room dc hV hpg x R ra t T
      | .line ls o T p' q' m' T3 => r_line V cap pre hk room dc hV hpg hrl' hap x R ra t ls o T p' q' m' T3)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, hal, hargs, hacc, hstk, hdc⟩ hmem

end ConLecheX86.F2.Prove.F1.Rn.RnParse
