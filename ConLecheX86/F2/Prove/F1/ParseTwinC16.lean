import ConLecheX86.F2.Prove.F1.FrParseCutsC16
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.FrParseHeadC16
import ConLecheX86.F2.Prove.F1.FrParseCopyC16
import ConLecheX86.F2.Prove.F1.FrParseCallsC16
import ConLecheX86.F2.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open ConLecheX86.Prove.F1.FrParseC16 hiding Cut FrMem FrRegs code_eq_text cuts
open_if_ns ConLecheX86.F2.Prove.F1.FrParseC16
open ConLecheX86.F2.Prove.Twin
open ConLecheX86.Prove.Twin (entails_sepConj_emp entails_of_sepConj_emp pure_mono)

namespace ConLecheX86.F2.Prove.F1.FrParseTwinC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1
variable {V : Tables2} {W : RestView} [XHost]

/-- A return of `fr_parse`: what the contract's outcome asks, from the memory at the cut's `rsp` `r`. -/
theorem fr_ret_fhT {room : Room} {dc : Nat} (hdc : dc + 56 < 2 ^ 64) {x : FrArgs V W} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} (p' : PState) (q' : PImg V W)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : streamM room x.p (splitLines (bytesU x.B)) = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeep x.q.ids q'.ids)
    (hm : st.dmem ⊨ FrMem dc x R ra t (memRegion x.tb x.pb) q' r) :
    (frParseCT V W room).Outcome (dc + 48) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  rw [hr, grant_frame_fh r dc (by omega)]
  simp only [frParseCT, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right p' (Entails.sepExists_right q' (SepProp.pure_intro hres)))))) ?_
  simp only [FrMem] at hm
  refine Satisfies.mono ?_ hm
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))

/-- A give-up by a jump of `fr_parse` itself (`r14`, `r15`, DF and `Kept` as at the entry), from the memory at a
cut. -/
theorem fr_end_fhT {room : Room} {dc : Nat} {x : FrArgs V W} {R : SepProp} {ra : Int64} {t st : MachineData}
    {TL : SepProp} {q : PImg V W} {r : BitVec 64}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ FrMem dc x R ra t TL q r) :
    (frParseCT V W room).Outcome (dc + 48) x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, ?_⟩
  simp only [FrMem] at hm
  exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
    (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm))))))))

/-- The cut table of `fr_parse`, for the callees' grant `dc`, the ghost `x`, the caller's frame `R`, the return
address `ra` and the entry state `t`. -/
def cutsT (room : Room) (dc : Nat) (x : FrArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V W) where
  lab
    | .entry => "fr_parse"
    | .scan .. => "fr_parse__scan"
    | .split .. => "fr_parse__split"
    | .ctest .. => "fr_parse__ctest"
    | .lf .. => "fr_parse__lf"
    | .done .. => "fr_parse__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frParseCT V W room).args x s ∧ (frParseCT V W room).acc x s ∧
        StackAt (dc + 48) s.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64
    | .scan a => fun s => FrRegs dc x t s ∧ 65 ≤ x.B.length ∧ a + 65 ≤ x.B.length ∧
        s.regs.rax.toBitVec = x.base + BitVec.ofNat 64 a ∧ s.regs.r12.toBitVec = x.base
    | .split qo => fun s => FrRegs dc x t s ∧ SplitPt x.B qo ∧ qo ≤ x.B.length ∧
        s.regs.r12.toBitVec = x.base + BitVec.ofNat 64 qo
    | .ctest qo i T => fun s => FrRegs dc x t s ∧ SplitPt x.B qo ∧ qo ≤ x.B.length ∧
        s.regs.r12.toBitVec = x.base + BitVec.ofNat 64 qo ∧ x.B.length - qo + 65 ≤ x.pb ∧
        i ≤ x.B.length - qo ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.B.length - qo - i) ∧
        s.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (qo + i) ∧
        s.regs.rdi.toBitVec = x.tb + BitVec.ofNat 64 i ∧
        T.length = x.pb ∧ T.take i = (x.B.drop qo).take i
    | .lf qo T => fun s => FrRegs dc x t s ∧ SplitPt x.B qo ∧ qo ≤ x.B.length ∧
        s.regs.r12.toBitVec = x.base + BitVec.ofNat 64 qo ∧ x.B.length - qo + 65 ≤ x.pb ∧
        s.regs.rdi.toBitVec = x.tb + BitVec.ofNat 64 (tailOf x.B qo).length ∧
        T.length = x.pb ∧ T.take (tailOf x.B qo).length = tailOf x.B qo
    | .done p' q' => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        s.df = false ∧ Kept t s ∧ StackAt (dc + 48) t.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64 ∧
        ConLecheX86.F2.Prove.F1.Lines.streamM room x.p (splitLines (bytesU x.B)) = .ok p' ∧ POK V W p' q' ∧
        PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
        ConLecheX86.Prove.Twin.IdKeep x.q.ids q'.ids
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 48)) (dc + 48) ∗ ((frParseCT V W room).pre x t.noMem ∗ R))
    | .scan _ | .split _ => fun s => Satisfies (FrMem dc x R ra t (memRegion x.tb x.pb) x.q s.regs.rsp.toBitVec)
    | .ctest _ _ T | .lf _ T => fun s => Satisfies (FrMem dc x R ra t (x.tb ↦ₛ T) x.q s.regs.rsp.toBitVec)
    | .done _ q' => fun s => Satisfies (FrMem dc x R ra t (memRegion x.tb x.pb) q' s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 * x.B.length + 10
    | .scan a => fun _ => x.B.length + 4 + a
    | .split _ => fun _ => x.B.length + 3
    | .ctest qo i _ => fun _ => 2 + (x.B.length - qo - i)
    | .lf _ _ => fun _ => 1
    | .done _ _ => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entryT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : FrArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cutsT room dc x R ra t).Region ((frParseCT V W room).Outcome (dc + 48) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hBl, hok⟩, ⟨hrB, hrT, hrP, hrtb, hwtb, hrN, hacc⟩, ⟨hsr, hsw⟩, hdc⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hstk : StackAt (dc + 48) t.regs.rsp.toBitVec := by rw [← hsp]; exact ⟨hsr, hsw⟩
  have hrT' : RdOK (t.regs.r14.toBitVec + 744#64) 8 := by rw [← h14]; exact hrT
  have hrP' : RdOK (t.regs.r14.toBitVec + 2168#64) 8 := by rw [← h14]; exact hrP
  have hacc' : PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q := by rw [← h14, ← h15]; exact hacc
  xrun hk
  ·
    rename_i hz
    have hB : x.B = [] := by
      rw [hsi] at hz
      have : x.B.length = 0 := by
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at this
        omega
      exact List.eq_nil_of_length_eq_zero this
    xcut (.done x.p x.q)
    · refine ⟨by rw [hsp], h14, h15, hdf, hkept, hstk, hdc, by rw [hB]; rfl, hok, hacc', Grow2.refl _, W.keep_refl _, ConLecheX86.Prove.Twin.IdKeep.refl' _⟩
    · rw [h13, h12, hbp, hbx] at hm
      exact mem_entry_fh (room := room) hdc hm
    · omega
  · rename_i hz hlt
    have hpos : 0 < x.B.length := Nat.pos_of_ne_zero fun h => by rw [hsi, h] at hz; simp at hz
    xcut (.split 0)
    · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, hdi, ?_, hpos, hBl, hok, hrB, hrT', hrP', hrtb, hwtb, hrN, hacc', hstk, hdc⟩,
        Or.inl rfl, Nat.zero_le _, hdi⟩
      · dsimp only; rw [← hsp]; bv_omega
      · dsimp only; bv_omega
      · dsimp only; rw [hdi, hsi]
    · rw [h13, h12, hbp, hbx] at hm
      exact mem_entry_fh (room := room) hdc hm
    · omega
  · rename_i hz hlt
    have hpos : 0 < x.B.length := Nat.pos_of_ne_zero fun h => by rw [hsi, h] at hz; simp at hz
    have h65 : 65 ≤ x.B.length := by
      rw [hsi] at hlt
      refine Nat.le_of_not_lt fun h => ?_
      have h' : (BitVec.ofNat 64 x.B.length).ult 65#64 = true := by
        simp [BitVec.ult, Nat.mod_eq_of_lt hBl]; omega
      rw [h'] at hlt; exact absurd hlt (by decide)
    xcut (.scan (x.B.length - 65))
    · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, hdi, ?_, hpos, hBl, hok, hrB, hrT', hrP', hrtb, hwtb, hrN, hacc', hstk, hdc⟩,
        h65, by omega, ?_, hdi⟩
      · dsimp only; rw [← hsp]; bv_omega
      · dsimp only; bv_omega
      · dsimp only; rw [hdi, hsi]
      · rw [hdi, hsi]
        apply BitVec.eq_of_toNat_eq
        simp only [Width.bits, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBl]
        omega
    · rw [h13, h12, hbp, hbx] at hm
      exact mem_entry_fh (room := room) hdc hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_scanT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : FrArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (a : Nat) :
    (cutsT room dc x R ra t).Region ((frParseCT V W room).Outcome (dc + 48) x R ra t) (.scan a) := by
  xenter hk
  obtain ⟨hF, h65, ha, hrax, h12⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hpos, hBl, hok, hrB, hrT, hrP, hrtb, hwtb, hrN, hacc, hstk, hdc⟩ := hF'
  have r0 := rd_at (Q := FrMem dc x R ra t (memRegion x.tb x.pb) x.q s.regs.rsp.toBitVec)
    (addr := s.regs.rax.toBitVec) a .W8 (by simp only [FrMem]; xent) (by simp only [Width.bytes]; omega) hrax
  have hrd : X86WP.RdOK s.regs.rax.toBitVec 1 := by rw [hrax]; exact hrB.sub a 1 (by omega)
  xrun hk
  ·
    xcut (.split 0)
    · exact ⟨hF, Or.inl rfl, Nat.zero_le _, h12⟩
    · exact hm
    · omega
  ·
    rename_i _ hne
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [hrax, hbx] at hne
      simp at hne
    xcut (.scan (a - 1))
    · refine ⟨hF, h65, by omega, ?_, h12⟩
      rw [hrax]
      apply BitVec.eq_of_toNat_eq
      simp only [Width.bits, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · exact hm
    · omega
  ·
    rename_i hc
    xcut (.split (a + 1))
    · refine ⟨hF, Or.inr ⟨by omega, byte_lf_fh (by omega) hc⟩, by omega, ?_⟩
      rw [hrax, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · exact hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_splitT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : FrArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (qo : Nat) :
    (cutsT room dc x R ra t).Region ((frParseCT V W room).Outcome (dc + 48) x R ra t) (.split qo) := by
  xenter hk
  obtain ⟨hF, hsplit, hqo, h12⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hpos, hBl, hok, hrB, hrT, hrP, hrtb, hwtb, hrN, hacc, hstk, hdc⟩ := hF'
  have hcx : s.regs.rbp.toBitVec - s.regs.r12.toBitVec = BitVec.ofNat 64 (x.B.length - qo) := by
    rw [hbp, h12]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [frmem_tl_fh]
  refine wpS_open_region (by have := x.hpb; omega) fun T hT => ?_
  rw [← frmem_tl_fh]
  have hrd : X86WP.RdOK (s.regs.r14.toBitVec + 744#64) 8 := by rw [h14]; exact hrT
  have hrd2 : X86WP.RdOK (s.regs.r14.toBitVec + 2168#64) 8 := by rw [h14]; exact hrP
  have hpb := x.hpb
  simp only [FrMem]
  rw [← h14]
  xrun hk
  · xend
    exact fr_end_fhT h14 h15 hdf hkept (by simp only [FrMem]; rw [← h14]; exact hm)
  · xend
    exact fr_end_fhT h14 h15 hdf hkept (by simp only [FrMem]; rw [← h14]; exact hm)
  · rename_i hc1 hc2
    rw [hcx] at hc1 hc2
    have hlt1 : x.B.length - qo < x.pb := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (show x.B.length - qo < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.pb < 2 ^ 64 by omega)] at hc1; omega
    have hlt2 : x.B.length - qo + 65 ≤ x.pb := by
      simp [BitVec.ult, BitVec.toNat_add, Nat.mod_eq_of_lt (show x.B.length - qo < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.pb < 2 ^ 64 by omega)] at hc2
      omega
    xcut (.ctest qo 0 T)
    · exact ⟨hF, hsplit, hqo, h12, hlt2, Nat.zero_le _, by rw [hcx, Nat.sub_zero],
        by simpa using h12, rfl, hT, rfl⟩
    · simp only [FrMem]; rw [← h14]; exact hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_ctestT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : FrArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (qo i : Nat) (T : List (BitVec 8)) :
    (cutsT room dc x R ra t).Region ((frParseCT V W room).Outcome (dc + 48) x R ra t) (.ctest qo i T) := by
  xenter hk
  obtain ⟨hR, hsp, hqn, h12, hcap, hin, hcx, hsi, hdi, hTl, hTk⟩ := hpre
  obtain ⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc, hstk, hdc⟩ := hR
  have hc := x.hpb
  rcases Nat.lt_or_ge i (x.B.length - qo) with hi | hi
  · have r0 := rd_at (Q := FrMem dc x R ra t (x.tb ↦ₛ T) x.q s.regs.rsp.toBitVec) (addr := s.regs.rsi.toBitVec)
      (qo + i) .W8 (by simp only [FrMem]; xent) (by simp only [Width.bytes]; omega) hsi
    have hrd : X86WP.RdOK s.regs.rsi.toBitVec 1 := by rw [hsi]; exact hrB.sub (qo + i) 1 (by omega)
    have hwd : X86WP.WrOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hwT.sub i 1 (by omega)
    have w0 := wr_tl_fc (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := x.q) (r := s.regs.rsp.toBitVec)
      (T := T) (wordOfBytes .W8 (List.take 1 (List.drop (qo + i) x.B))) hdi (by omega)
    xrun hk
    ·
      rename_i hz
      exfalso
      rw [hcx] at hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      omega
    ·
      xcut (.ctest qo (i + 1)
        (replaceWindow T i 1 (bytesW .W8 (wordOfBytes .W8 (List.take 1 (List.drop (qo + i) x.B))))))
      · refine ⟨⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc,
          hstk, hdc⟩, hsp, hqn, h12, hcap, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · show s.regs.rcx.toBitVec - 1#64 = _
          rw [hcx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        · show s.regs.rsi.toBitVec + 1#64 = _
          rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show s.regs.rdi.toBitVec + 1#64 = _
          rw [hdi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · (try simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, bytesW_length,
            Width.bytes]); omega
        · rw [take1_of_lt (by omega), wob8_fc, bytesW8_fc]
          exact take_rw_fc (by simp only [List.length_drop]; omega) (by omega) hTk (by simp)
      · exact hm
      · omega
  · have hie : i = x.B.length - qo := by omega
    have hbp1 : s.regs.rbp.toBitVec - 1#64 = x.base + BitVec.ofNat 64 (x.B.length - 1) := by
      rw [hbp]
      have e : BitVec.ofNat 64 x.B.length = BitVec.ofNat 64 (x.B.length - 1) + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
      rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have r1 := rd_at (Q := FrMem dc x R ra t (x.tb ↦ₛ T) x.q s.regs.rsp.toBitVec)
      (addr := s.regs.rbp.toBitVec - 1#64)
      (x.B.length - 1) .W8 (by simp only [FrMem]; xent) (by simp only [Width.bytes]; omega) hbp1
    have hrd1 : X86WP.RdOK (s.regs.rbp.toBitVec - 1#64) 1 := by
      rw [hbp1]; exact hrB.sub (x.B.length - 1) 1 (by omega)
    have hwd : X86WP.WrOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hwT.sub i 1 (by omega)
    have w1 := wr_tl_fc (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := x.q) (r := s.regs.rsp.toBitVec)
      (T := T) (10#8) hdi (by omega)
    have hlb : wordOfBytes .W8 (List.take 1 (List.drop (x.B.length - 1) x.B)) = x.B[x.B.length - 1] := by
      rw [take1_of_lt (by omega), wob8_fc]
    have hgl : x.B.getLast? = some x.B[x.B.length - 1] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hdq : (x.B.drop qo).length = i := by simp only [List.length_drop]; omega
    xrun hk
    ·
      rename_i hz
      rw [hlb] at hz
      have htl : tailOf x.B qo = x.B.drop qo := by
        simp only [tailOf, hgl, hz, ite_true, List.append_nil]
      xcut (.lf qo T)
      · refine ⟨⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc,
          hstk, hdc⟩, hsp, hqn, h12, hcap, ?_, hTl, ?_⟩
        · rw [htl, hdq]; exact hdi
        · rw [htl, hdq, hTk, List.take_of_length_le (by omega)]
      · exact hm
      · omega
    ·
      rename_i hz
      rw [hlb] at hz
      have hne : x.B[x.B.length - 1] ≠ 0x0A#8 := by
        intro h; rw [h] at hz; exact absurd hz (by decide)
      have htl : tailOf x.B qo = x.B.drop qo ++ [0x0A#8] := by
        simp only [tailOf, hgl, Option.some.injEq, hne, ite_false]
      xcut (.lf qo (replaceWindow T i 1 (bytesW .W8 10#8)))
      · refine ⟨⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc,
          hstk, hdc⟩, hsp, hqn, h12, hcap, ?_, ?_, ?_⟩
        · show s.regs.rdi.toBitVec + 1#64 = _
          rw [htl, List.length_append, hdq, hdi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_singleton]; omega
        · (try simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, bytesW_length,
            Width.bytes]); omega
        · have hC : (x.B.drop qo ++ [0x0A#8]).length = i + 1 := by
            rw [List.length_append, hdq, List.length_singleton]
          have hCt : T.take i = (x.B.drop qo ++ [0x0A#8]).take i := by
            rw [hTk, List.take_append, hdq, Nat.sub_self, List.take_zero, List.append_nil]
          rw [htl, hC, bytesW8_fc, take_rw_fc (by omega) (by omega) hCt (b := 10#8) ?_,
            List.take_of_length_le (by omega)]
          simp only [List.getElem_append_right (show (x.B.drop qo).length ≤ i by omega), hdq, Nat.sub_self]
          rfl
      · exact hm
      · omega
    ·
      rename_i hz
      exfalso
      rw [hcx, show x.B.length - qo - i = 0 by omega] at hz
      exact absurd hz (by decide)

/-- **`pgQ'_fk` at the twin.** What the caller keeps of `pg_line`'s
post restates that post's pure part, so the added conjunct has to appear here too: without it
`post3_fk` has the pure part on one side of the turnstile and not the other. -/
def pgQ'_fkT (room : Room) (a : PgArgs V W) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜stepOf room a.first a.p (line a.L) = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 a.q.img q'.img ∧ W.keep a.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeep a.q.ids q'.ids⌝ ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q'

/-- **`lsQ'_fk` at the twin,** for the same reason as `pgQ'_fkT`. -/
def lsQ'_fkT (room : Room) (a : LsArgs V W) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜ConLecheX86.F2.Prove.F1.Lines.linesM room a.p a.ls = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 a.q.img q'.img ∧ W.keep a.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeep a.q.ids q'.ids⌝ ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q'

theorem lend_pg_fkT {room : Room} {dc : Nat} (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line")) :
    (lendC (pgLineCT V W room) pgOwn_fk pgQ_fk (pgQ'_fkT room)).Meets dc (Kraken.Labels.label! "pg_line") :=
  meets_lend hpg pgOwn_fk (fun a _ => a.base ↦ᵣ a.L) pgQ_fk (pgQ'_fkT room)
    (fun _ _ => lends_bytes_fk _ _) (fun _ _ => entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post3_fk)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_pcells_fk hV _ _ _))

theorem lend_ps_fkT {room : Room} {dc : Nat} (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hps : (psLinesCT V W room).Meets dc (Kraken.Labels.label! "ps_lines")) :
    (lendC (psLinesCT V W room) lsOwn_fk lsQ_fk (lsQ'_fkT room)).Meets dc (Kraken.Labels.label! "ps_lines") :=
  meets_lend hps lsOwn_fk (fun a _ => a.base ↦ᵣ a.L) lsQ_fk (lsQ'_fkT room)
    (fun _ _ => lends_bytes_fk _ _) (fun _ _ => entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post4_fk)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_pcells_fk hV _ _ _))

/-! ## The region's other helpers -/

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `fr_parse`'s end. -/
theorem fr_end_fkT {room : Room} {dc : Nat} {x : FrArgs V W} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (frParseCT V W room).Outcome (dc + 48) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩, hm⟩

theorem r_lfT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hps : (psLinesCT V W room).Meets dc (Kraken.Labels.label! "ps_lines"))
    (x : FrArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (qo : Nat) (T : List (BitVec 8)) :
    (cutsT room dc x R ra t).Region ((frParseCT V W room).Outcome (dc + 48) x R ra t) (.lf qo T) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hnlt, hok, hrB, hr744, hrP, hrT, hwT, hrN, hacc, hstk,
    hdc⟩,
    hsplit, hqo, h12, hcap, hdi, hTl, htk⟩ := hpre
  have hr744' : RdOK (s.regs.r14.toBitVec + 744#64) 8 := by rw [h14]; exact hr744
  have hacc' : PAcc V W s.regs.r15.toBitVec s.regs.r14.toBitVec x.q := by rw [h14, h15]; exact hacc
  have hlps := lend_ps_fkT hV hps
  have hlpg := lend_pg_fkT hV hpg
  simp only [FrMem]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hne
    have hq0 : qo ≠ 0 := by
      rintro rfl; rw [h12, hbx] at hne; simp at hne
    have hqlt : qo + 64 ≤ x.B.length := by
      rcases hsplit with h | h
      · exact absurd h hq0
      · exact h.1
    obtain ⟨hd, rest, hml, hLA, hline, hLsA, hlen⟩ := main_lines hsplit (Nat.pos_of_ne_zero hq0) hnlt
    obtain ⟨hTLA, htlen⟩ := tail_lines (by omega) hTl hcap htk x.pb_lt
    have hj : hd.length + 1 ≤ x.B.length := by omega
    xcallHe hpg with (⟨x.p, x.q, x.base, x.B, true⟩ : PgArgs V W) (frame := F1)
    case hd => omega
    case hmem =>
      simp only [pgLineCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨hbx, rfl, hLA, hok⟩
    case hacc => exact ⟨hrB, hacc'⟩
    case hstk => exact stk_fk hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (fr_end_fkT h14 h15 hkept hends ?_))
      fk_drop hm'
    case hret =>
      intro s1 hres1
      simp only [pgLineCT]
      refine wpS_open2 (fun p1 q1 hφ1 => ?_)
      obtain ⟨hst1, hok1, hacc1, hgr1, hkp1, hidk1⟩ := hφ1
      have hres1' : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.B).length + 1) := hres1
      xrun hk
      rw [lend_split_fk x.base x.B hj]
      xcallHe hps with (⟨p1, q1, x.base + BitVec.ofNat 64 (hd.length + 1), rest, x.B.drop (hd.length + 1)⟩ :
        LsArgs V W) (frame := F2)
      case hd => omega
      case hmem =>
        simp only [psLinesCT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, ?_, hLsA, hok1⟩
        · show s1.regs.rdx.toBitVec = _
          rw [hres1', hline]
        · show s.regs.r12.toBitVec = _
          rw [h12, ← hlen, ofNat_add3_fk]
      case hacc =>
        exact ⟨by rw [List.length_drop]; exact hrB.sub _ _ (by omega), hrN, hacc1⟩
      case hstk => exact stk_fk hsp hstk
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (fr_end_fkT h14 h15 hkept hends ?_))
        fk_drop hm'
      case hret =>
        intro s2 _
        simp only [psLinesCT]
        refine wpS_open2 (fun p2 q2 hφ2 => ?_)
        obtain ⟨hst2, hok2, hacc2, hgr2, hkp2, hidk2⟩ := hφ2
        xrun hk
        xcallHe hlps with (⟨p2, q2, x.tb, splitLines (bytesU (x.B.drop qo)), T⟩ : LsArgs V W) (frame := F3)
        case hd => omega
        case hmem =>
          simp only [lendC, lsOwn_fk, lsQ_fk, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine entails_trans (dup_fk (X := ?dupK3) ((ROPlain.pointsToBytesRO PfNat.nilAddr ConLecheX86.Prove.F1.PsView.nilBytes).sepConj W.roPlain) ?dupK3a ?dupK3b) ?dupK3c
          case dupK3a => xent
          case dupK3b => xent
          case dupK3c => xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          refine ⟨rfl, ?_, hTLA, hok2⟩
          show s.regs.rdi.toBitVec = _
          rw [hdi, htlen]
        case hacc => exact ⟨by rw [hTl]; exact hrT, hrN, hacc2⟩
        case hstk => exact stk_fk hsp hstk
        case hend =>
          intro ra' a' s' hends hm'
          refine Runs.done (Or.inl (fr_end_fkT h14 h15 hkept hends ?_))
          fk_drop hm'
        case hret =>
          intro s3 _
          simp only [lendC, lsOwn_fk, lsQ'_fkT]
          refine wpS_openL_fk (fun p3 q3 hφ3 => ?_)
          obtain ⟨hst3, hok3, hacc3, hgr3, hkp3, hidk3⟩ := hφ3
          xrun hk
          xcut (.done p3 q3)
          · refine ⟨hsp, h14, h15, rfl, hkept, hstk, hdc, ?_, hok3, ?_, Grow2.trans' hgr1 (Grow2.trans' hgr2 hgr3),
              W.keep_trans hkp1 (W.keep_trans hkp2 hkp3),
              ConLecheX86.Prove.Twin.IdKeep.trans' hidk1 (ConLecheX86.Prove.Twin.IdKeep.trans' hidk2 hidk3)⟩
            · rw [lines_split hsplit, hml]
              exact stream3_fk (head_fk hline hst1) hst2 hst3
            · rw [← h14, ← h15]; exact hacc3
          · refine Satisfies.mono (FrMem_mono_fk (TL := x.tb ↦ₛ T)
              (by rw [← hTl]; exact pointsToBytes_memRegion _ _)) ?_
            simp only [FrMem]
            rw [lend_split_fk x.base x.B hj, ← h14, ← h15]
            xsep hm
  ·
    rename_i heq
    have hq0 : qo = 0 := by
      rw [h12, hbx] at heq; have := hnlt; bv_omega
    subst hq0
    obtain ⟨hd, rest, hsl, hLAT, hlineT, hLsAT, hlenT⟩ := tail_head hn0 hTl (by omega) htk x.pb_lt
    have htkl : (tailOf x.B 0).length ≤ T.length := by
      have := congrArg List.length htk; simp only [List.length_take] at this; omega
    have hjT : hd.length + 1 ≤ T.length := by omega
    xcallHe hlpg with (⟨x.p, x.q, x.tb, T, true⟩ : PgArgs V W) (frame := G1)
    case hd => omega
    case hmem =>
      simp only [lendC, pgOwn_fk, pgQ_fk, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine entails_trans (dup_fk (X := ?dupK1) W.roPlain ?dupK1a ?dupK1b) ?dupK1c
      case dupK1a => xent
      case dupK1b => xent
      case dupK1c => xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨rfl, rfl, hLAT, hok⟩
    case hacc => exact ⟨by rw [hTl]; exact hrT, hacc'⟩
    case hstk => exact stk_fk hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (fr_end_fkT h14 h15 hkept hends ?_))
      fk_drop hm'
    case hret =>
      intro s1 hres1
      simp only [lendC, pgOwn_fk, pgQ'_fkT]
      refine wpS_openL_fk (fun p1 q1 hφ1 => ?_)
      obtain ⟨hst1, hok1, hacc1, hgr1, hkp1, hidk1⟩ := hφ1
      have hres1' : s1.regs.rdx.toBitVec = x.tb + BitVec.ofNat 64 ((line T).length + 1) := hres1
      xrun hk
      rw [own_split_fk x.tb T hjT]
      xcallHe hlps with (⟨p1, q1, x.tb + BitVec.ofNat 64 (hd.length + 1), rest, T.drop (hd.length + 1)⟩ :
        LsArgs V W) (frame := G2)
      case hd => omega
      case hmem =>
        simp only [lendC, lsOwn_fk, lsQ_fk, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine entails_trans (dup_fk (X := ?dupK2)
          ((ROPlain.pointsToBytesRO PfNat.nilAddr ConLecheX86.Prove.F1.PsView.nilBytes).sepConj W.roPlain) ?dupK2a ?dupK2b) ?dupK2c
        case dupK2a => xent
        case dupK2b => xent
        case dupK2c => xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, ?_, hLsAT, hok1⟩
        · show s1.regs.rdx.toBitVec = _
          rw [hres1', hlineT]
        · show s.regs.rdi.toBitVec = _
          rw [hdi, ← hlenT, ofNat_add3_fk]
      case hacc =>
        exact ⟨by rw [List.length_drop, hTl]; exact hrT.sub _ _ (by omega), hrN, hacc1⟩
      case hstk => exact stk_fk hsp hstk
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (fr_end_fkT h14 h15 hkept hends ?_))
        fk_drop hm'
      case hret =>
        intro s2 _
        simp only [lendC, lsOwn_fk, lsQ'_fkT]
        refine wpS_openL_fk (fun p2 q2 hφ2 => ?_)
        obtain ⟨hst2, hok2, hacc2, hgr2, hkp2, hidk2⟩ := hφ2
        xrun hk
        xnorm
        xcut (.done p2 q2)
        · refine ⟨hsp, h14, h15, rfl, hkept, hstk, hdc, ?_, hok2, ?_, Grow2.trans' hgr1 hgr2,
          W.keep_trans hkp1 hkp2, ConLecheX86.Prove.Twin.IdKeep.trans' hidk1 hidk2⟩
          · rw [hsl]
            exact stream2_fk (head_fk hlineT hst1) hst2
          · rw [← h14, ← h15]; exact hacc2
        · refine Satisfies.mono (FrMem_mono_fk
            (TL := (x.tb ↦ₛ T.take (hd.length + 1)) ∗ ((x.tb + BitVec.ofNat 64 (hd.length + 1)) ↦ₛ
              T.drop (hd.length + 1)))
            (by rw [← own_split_fk x.tb T hjT, ← hTl]; exact pointsToBytes_memRegion _ _)) ?_
          simp only [FrMem]
          rw [← h14, ← h15]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_doneT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : FrArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (p' : PState) (q' : PImg V W) :
    (cutsT room dc x R ra t).Region ((frParseCT V W room).Outcome (dc + 48) x R ra t) (.done p' q') := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hstk, hdc, hres, hok, hacc, hgr⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [FrMem]
  xrun hk
  xend
  refine fr_ret_fhT (r := s.regs.rsp.toBitVec) hdc p' q' hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hres, hok, hacc, hgr⟩ ?_
  simp only [FrMem]
  exact hm

/-- **`fr_parse` meets `frParseCT`** on every host that holds its code, at every placement `k`, with reservation
`dc + 48`, whenever `pg_line` and `ps_lines` meet their contracts with reservation `dc` and the store's other
tables `V` hold read-write cells only. -/
theorem frParse_meets_codeT {k : Nat} (hk : XInfixAt code k) (room : Room) {dc : Nat} (hdc : dc + 56 < 2 ^ 64)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hps : (psLinesCT V W room).Meets dc (Kraken.Labels.label! "ps_lines")) :
    (frParseCT V W room).Meets (dc + 48) (Kraken.Labels.label! "fr_parse") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsT room dc x R ra t).runs_label
    (fun
      | .entry => r_entryT hk room dc x R ra t
      | .scan a => r_scanT hk room dc x R ra t a
      | .split qo => r_splitT hk room dc x R ra t qo
      | .ctest qo i T => r_ctestT hk room dc x R ra t qo i T
      | .lf qo T => r_lfT hk room dc hV hpg hps x R ra t qo T
      | .done p' q' => r_doneT hk room dc x R ra t p' q')
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, hdc⟩ hmem

/-- **`fr_parse` meets `frParseCT`** for the pinned cap16 text. -/
theorem fr_parse_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.fr_parse k) (room : Room)
    {dc : Nat} (hdc : dc + 56 < 2 ^ 64)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hps : (psLinesCT V W room).Meets dc (Kraken.Labels.label! "ps_lines")) :
    (frParseCT V W room).Meets (dc + 48) (Kraken.Labels.label! "fr_parse") :=
  frParse_meets_codeT (code_eq_text ▸ hk) room hdc hV hpg hps

end ConLecheX86.F2.Prove.F1.FrParseTwinC16
