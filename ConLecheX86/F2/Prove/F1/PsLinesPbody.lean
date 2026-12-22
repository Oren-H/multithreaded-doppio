import ConLecheX86.Prove.F1.PsLinesPbody
import ConLecheX86.F2.Prove.F1.PsLinesPi
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPiSite
import ConLecheX86.Hand.Prove.F1.PsLinesCopy
import ConLecheX86.Hand.Prove.F1.PsLinesPbodySite403
import ConLecheX86.Hand.Prove.F1.PsLinesP2Open
import ConLecheX86.Hand.Prove.F1.PsLinesCarryStep
import ConLecheX86.Hand.Prove.F1.PsLinesBodyHit
import ConLecheX86.Hand.Prove.F1.PsLinesMkInline
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
open ConLecheX86.Hand.Prove.F1.PsLinesPiSite (PCut pcuts GenH EndH NextH NumsF MissF JoinF IdxRes aI endH_at
  exit_gen exit_next numOrHit_close)
open ConLecheX86.Hand.Prove.F1.PsLinesPbodySite403
open ConLecheX86.Hand.Prove.F1.PsLinesCopy (CLabs outT tailQ8 tailQ9 tailL10 CopyH Fr RetP NF ZeroP NoDigP LongP
  copy_runs r_long_Q8 r_long_Q9 r_long_L10 head_wpS)
open ConLecheX86.Hand.Prove.F1.PsLinesBodyHit (RetH RetH.of_ret RetH.hit headL headL_wpS win_drop resolve_win)
open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (Pred2 Pred2V P2Cells none_no_hit hit_bytes Pred2V.next Pred2V.reset
  Pred2V.set set_len)
open ConLecheX86.Hand.Prove.F1.PsLinesP2Open (LoopMemV wpS_open_p2 sat_of_V addr_off)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN HitN HitN.no_lf)
open ConLecheX86.Prove.F1 (take1_of_lt wob8_toNat)
variable {V : Tables2} {W : RestView} [XHost]

/-- One more number and key after a window without LF at the cursor of line `j`: the longer window, its length,
no LF in it, and its end inside the line. -/
theorem win_next_pb {x : LsArgs V W} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length)
    {Pre c : List UInt8} {J n : Nat} (hPre : Win (bytesU x.L) (off x.ls j) Pre) (hPl : Pre.length = J)
    (hnP : (10 : UInt8) ∉ Pre) (hs : n ≤ (x.L.drop (off x.ls j + J)).length)
    (hns : 0x0A#8 ∉ (x.L.drop (off x.ls j + J)).take n) (hc : Win (bytesU x.L) (off x.ls j + J + n) c)
    (hnc : (10 : UInt8) ∉ c) :
    Win (bytesU x.L) (off x.ls j) (Pre ++ bytesU ((x.L.drop (off x.ls j + J)).take n) ++ c) ∧
      (Pre ++ bytesU ((x.L.drop (off x.ls j + J)).take n) ++ c).length = J + n + c.length ∧
      (10 : UInt8) ∉ (Pre ++ bytesU ((x.L.drop (off x.ls j + J)).take n) ++ c) ∧
      J + n + c.length ≤ x.ls[j].length := by
  have hl := bytesU_take_length hs
  have w : Win (bytesU x.L) (off x.ls j) (Pre ++ bytesU ((x.L.drop (off x.ls j + J)).take n) ++ c) :=
    win_app' (win_app' hPre (win_lend hs) (by rw [hPl])) hc
      (by simp only [List.length_append, hPl, hl]; omega)
  have hL : (Pre ++ bytesU ((x.L.drop (off x.ls j + J)).take n) ++ c).length = J + n + c.length := by
    simp only [List.length_append, hPl, hl]
  have hN : (10 : UInt8) ∉ (Pre ++ bytesU ((x.L.drop (off x.ls j + J)).take n) ++ c) := by
    simp only [List.mem_append, not_or]; exact ⟨⟨hnP, nlf_bytesU hns⟩, hnc⟩
  refine ⟨w, hL, hN, ?_⟩
  have := win_prefix hLA hj hN w
  rwa [hL] at this

omit [XHost] in
/-- `,"body":` after the head of a `forallE` line: the window, its length, no LF in it. -/
theorem pre_pb {x : LsArgs V W} {j : Nat} {bi : BinderInfoRec}
    (wA : Win (bytesU x.L) (off x.ls j) (piPre bi ++ kB_pb)) :
    Win (bytesU x.L) (off x.ls j) (piPre bi ++ kB_pb) ∧ (piPre bi ++ kB_pb).length = (piPre bi).length + 8 ∧
      (10 : UInt8) ∉ piPre bi ++ kB_pb := by
  refine ⟨wA, by simp only [List.length_append, show kB_pb.length = 8 from rfl], ?_⟩
  have hnl0 : (10 : UInt8) ∉ piPre bi := by cases bi <;> decide
  simp only [List.mem_append, not_or]; exact ⟨hnl0, by decide⟩

/-- The copies' targets: the body's join and separator. -/
theorem pb_runs5 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) {T : MachineState → Prop}
    (hE : EndH R t T) (bi : BinderInfoRec) :
    let C := qcuts room dc x R ra t j p q
    let T' := C.Tgt (fun st => Runs st.pc st.data T) 9
    (∀ s, P0 room dc x t j p q bi s → ZeroP (fB x j bi) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l5.zero) s T') ∧
    (∀ s, P0 room dc x t j p q bi s → NoDigP (fB x j bi) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l5.nodigit) s T') ∧
    (∀ s, P0 room dc x t j p q bi s → LongP (fB x j bi) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l5.long) s T') := by
  intro C T'
  have hko := m5_at hk
  have H : CopyH l5 (fB x j bi) (P0 room dc x t j p q bi) (LoopMem dc x R ra t q) T' :=
    copyH_of (O := off x.ls j + ((piPre bi).length + 8)) rfl rfl (fun _ h => h.1) (fun _ _ h hfr => P0.fr h hfr)
      (fun s' hB hR hm' => runs_cut (C := C) (.r5 bi) rfl ⟨hB, RetH.of_ret hR⟩ hm' (by show 8 < 9; omega))
      (fun a s' hg hm' => Runs.done (Or.inl (hE a s' hg hm')))
  have hlong := r_long_Q8 l5 hko (fB x j bi) _ _ H (fun s' r0 v hB hdx h8 hN hw hm' => by
    have hB' : P0 room dc x t j p q bi s' := P0.mv hB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have wF : Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8) + 8) kName := win_of_fld hw
    exact runs_cut (C := C) (.s5 bi 8 v) rfl ⟨⟨hB', h8, hN, wF⟩, hdx⟩ hm' (by show 7 < 9; omega))
  exact copy_runs l5 (tailQ8 l5) hko (fB x j bi) _ _ H hlong

/-- The copies' targets: the name's join and separator. -/
theorem pb_runs6 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) {T : MachineState → Prop}
    (hE : EndH R t T) (bi : BinderInfoRec) (n1 v1 : Nat) :
    let C := qcuts room dc x R ra t j p q
    let T' := C.Tgt (fun st => Runs st.pc st.data T) 7
    (∀ s, P1 room dc x t j p q bi n1 v1 s → ZeroP (fN x j bi n1) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l6.zero) s T') ∧
    (∀ s, P1 room dc x t j p q bi n1 v1 s → NoDigP (fN x j bi n1) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l6.nodigit) s T') ∧
    (∀ s, P1 room dc x t j p q bi n1 v1 s → LongP (fN x j bi n1) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l6.long) s T') := by
  intro C T'
  have hko := m6_at hk
  have H : CopyH l6 (fN x j bi n1) (P1 room dc x t j p q bi n1 v1) (LoopMem dc x R ra t q) T' :=
    copyH_of (O := off x.ls j + ((piPre bi).length + 8 + n1 + 8)) rfl rfl (fun _ h => h.1.1)
      (fun _ _ h hfr => P1.fr h hfr)
      (fun s' hB hR hm' => runs_cut (C := C) (.r6 bi n1 v1) rfl ⟨hB, hR⟩ hm' (by show 6 < 7; omega))
      (fun a s' hg hm' => Runs.done (Or.inl (hE a s' hg hm')))
  have hlong := r_long_Q9 l6 hko (fN x j bi n1) _ _ H (fun s' r0 v hB hdx h9 hN hw hm' => by
    have hB' : P1 room dc x t j p q bi n1 v1 s' := P1.mv hB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    have wF : Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8 + n1 + 8) + 8) kType := win_of_fld hw
    exact runs_cut (C := C) (.s6 bi n1 v1 8 v) rfl ⟨⟨hB', h9, hN, wF⟩, hdx⟩ hm' (by show 5 < 7; omega))
  exact copy_runs l6 (tailQ9 l6) hko (fN x j bi n1) _ _ H hlong

/-- The copies' targets: the type's join and separator. -/
theorem pb_runs7 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) {T : MachineState → Prop}
    (hE : EndH R t T) (bi : BinderInfoRec) (n1 v1 n2 v2 : Nat) :
    let C := qcuts room dc x R ra t j p q
    let T' := C.Tgt (fun st => Runs st.pc st.data T) 5
    (∀ s, P2 room dc x t j p q bi n1 v1 n2 v2 s → ZeroP (fT x j bi n1 n2) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l7.zero) s T') ∧
    (∀ s, P2 room dc x t j p q bi n1 v1 n2 v2 s → NoDigP (fT x j bi n1 n2) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l7.nodigit) s T') ∧
    (∀ s, P2 room dc x t j p q bi n1 v1 n2 v2 s → LongP (fT x j bi n1 n2) s →
      Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l7.long) s T') := by
  intro C T'
  have hko := m7_at hk
  have H : CopyH l7 (fT x j bi n1 n2) (P2 room dc x t j p q bi n1 v1 n2 v2) (LoopMem dc x R ra t q) T' :=
    copyH_of (O := off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8)) rfl rfl (fun _ h => h.1.1.1)
      (fun _ _ h hfr => P2.fr h hfr)
      (fun s' hB hR hm' => runs_cut (C := C) (.r7 bi n1 v1 n2 v2) rfl ⟨hB, hR⟩ hm' (by show 4 < 5; omega))
      (fun a s' hg hm' => Runs.done (Or.inl (hE a s' hg hm')))
  have hlong := r_long_L10 l7 hko (fT x j bi n1 n2) _ _ H (fun s' r0 v hB hdx h10 hN hw hm' => by
    have hB' : P2 room dc x t j p q bi n1 v1 n2 v2 s' :=
      P2.mv hB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    have wF : Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + 8) (kIe.take 4) :=
      win_of_fld hw
    exact runs_cut (C := C) (.s7 bi n1 v1 n2 v2 8 v) rfl ⟨hB', h10, hN, wF, hdx⟩ hm' (by show 3 < 5; omega))
  exact copy_runs l7 (tailL10 l7) hko (fT x j bi n1 n2) _ _ H hlong

set_option maxHeartbeats 4000000 in
/-- The head of the path: `,"body":` and the head of the body's copy; to the copy's second part, to its join, to
`gen` or to a give-up. -/
theorem r_pb_head {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (bi : BinderInfoRec) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.head bi) := by
  xenter hk
  obtain ⟨hL, hj, hD, hdx⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have hPl : (piPre bi).length + 8 ≤ 64 := by cases bi <;> decide
  have hdx' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (piPre bi).length) := by
    rw [hdx]; exact adr hbx _
  have r0 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj
    (piPre bi).length .W64 hPl hdx'
  have k0 := rdok_cur hLA hj hrL (piPre bi).length 8 hPl hdx'
  xstep 4
  · refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent
  rename_i hc0
  have w0 : Win (bytesU x.L) (off x.ls j) (piPre bi) := win_head hD
  have w1 : Win (bytesU x.L) (off x.ls j + (piPre bi).length) kB_pb :=
    win_cmp' (w := .W64) (n := 8) (by omega) rfl rfl rfl hc0 (by decide)
  have wA : Win (bytesU x.L) (off x.ls j) (piPre bi ++ kB_pb) := win_app' w0 w1 rfl
  obtain ⟨-, hlA, nlA⟩ := pre_pb wA
  have hJ1 : (piPre bi).length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj nlA wA
    rwa [hlA] at this
  have ho1 : off x.ls j + ((piPre bi).length + 8) ≤ x.L.length := by omega
  have hB0 : P0 room dc x t j p q bi s := ⟨hL0, hj, wA⟩
  have hinv : LineInv (fB x j bi).L := lineInv_in hLA hj hJ1
  have hrA : X86WP.RdOK (fB x j bi).p (fB x j bi).L.length := rd_sub hrL ho1 hLlt
  have hdi : s.regs.rdx.toBitVec + 8#64 = (fB x j bi).p := by
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 8 = x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8))
    rw [hdx', ofNat_add3]
    congr 2
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have r1 := rd_fld (A := fB x j bi) (O := off x.ls j + ((piPre bi).length + 8)) rfl rfl 0 .W64
    (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) (addr := s.regs.rdx.toBitVec + 8#64) (by rw [hdi]; simp)
  rw [List.drop_zero] at r1
  have hrd1 : X86WP.RdOK (s.regs.rdx.toBitVec + 8#64) 8 := X86WP.RdOK.within hrA (by rw [hdi]; simp; omega)
  xrun hk
  ·
    xcut (.pbm bi)
    · exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wA⟩, hdi, rfl⟩
    · exact hm
  ·
    xcut (.pbm bi)
    · exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wA⟩, hdi, rfl⟩
    · exact hm
  ·
    rename_i heq hjb
    have hlow : 48 + 1 ≤ (BitVec.setWidth 8 s.regs.r13.toBitVec).toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at hjb
      omega
    xcut (.r5 bi)
    · exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wA⟩,
        RetH.hit hP (d := 1) (by decide) (by decide) hlow (by omega) heq
          (by show s.regs.rdx.toBitVec + 16#64 = _; rw [← hdi]; bv_omega) rfl⟩
    · exact hm
  all_goals omega

set_option maxHeartbeats 4000000 in
/-- The body's copy after its first load (`rax` the field's first eight bytes): to the copy's second part, to its
join, to a give-up. -/
theorem r_pb_pbm {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (bi : BinderInfoRec) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.pbm bi) := by
  have hC := pb_runs5 hk room dc x R ra t j p q hE bi
  xenter hk
  obtain ⟨hB0, hdi, hax⟩ := hpre
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB0.1
  have hj := hB0.2.1
  have wA := hB0.2.2
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  obtain ⟨-, hlA, nlA⟩ := pre_pb wA
  have hJ1 : (piPre bi).length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj nlA wA
    rwa [hlA] at this
  have ho1 : off x.ls j + ((piPre bi).length + 8) ≤ x.L.length := by omega
  have hinv : LineInv (fB x j bi).L := lineInv_in hLA hj hJ1
  have hrA : X86WP.RdOK (fB x j bi).p (fB x j bi).L.length := rd_sub hrL ho1 hLlt
  xstep 1
  refine headL_wpS (rest := []) l5 (fB x j bi) hdi hinv hrA hax ?_ ?_ ?_ ?_
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.2.2 _ (P0.mv hB0 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      hP' (mem_fr hfr rfl hm')
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.2.1 _ (P0.mv hB0 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      hP' (mem_fr hfr rfl hm')
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.1 _ (P0.mv hB0 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      hP' (mem_fr hfr rfl hm')
  ·
    intro s' hfr hres
    xrun hk
    xcut (.r5 bi)
    · exact ⟨P0.mv hB0 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), RetH.of_ret (Or.inl hres)⟩
    · exact mem_fr hfr rfl hm

set_option maxHeartbeats 4000000 in
/-- The body's join: `r8` takes it (a number or the body's hit), and `,"name":` follows it, which makes a hit a
number con-leche reads; to the name's copy, to `gen`. -/
theorem r_pb_r5 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (bi : BinderInfoRec) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.r5 bi) := by
  xenter hk
  obtain ⟨hB0, hres⟩ := hpre
  have hL0 := hB0.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB0.1
  have hj := hB0.2.1
  have wA := hB0.2.2
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  obtain ⟨-, hlA, nlA⟩ := pre_pb wA
  have hJ1 : (piPre bi).length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj nlA wA
    rwa [hlA] at this
  rcases hres with ⟨n1, v1, hdx1, hax1, hv1, hn1, hno1, hnh1⟩ | ⟨hdx1, hax1, -⟩
  ·
    have hn1' : n1 ≤ (x.L.drop (off x.ls j + ((piPre bi).length + 8))).length := hn1
    have hno1' : 0x0A#8 ∉ (x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1 := hno1
    have hJ1n := nat_in_line hLA hj hJ1 hn1' hno1'
    have hb8 := in_bytes hLA hj hJ1n (show 8 ≤ 64 by omega)
    have hdx1' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8) + n1) :=
      (hdx1 : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8)) +
        BitVec.ofNat 64 n1).trans (ofNat_add3 _ _ _)
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + ((piPre bi).length + 8) + n1) .W64 (by simp only [LoopMem]; xent)
      (by simp only [Width.bytes]; omega) hdx1'
    have k1 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrL (o := off x.ls j + ((piPre bi).length + 8) + n1) (by omega) hLlt hdx1'
    xrun hk stops ["ps_lines__gen"]
    · refine exit_gen hgen ?_ ?_
      · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      · simp only [LoopMem]; xent
    rename_i hc1
    have wF : Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8) + n1) kName :=
      win_cmp' (w := .W64) (n := 8) (by omega) rfl rfl rfl hc1 (by decide)
    have hlenA : n1 < (fB x j bi).L.length := by
      show n1 < (x.L.drop (off x.ls j + ((piPre bi).length + 8))).length
      rw [List.length_drop]; omega
    have hp1 := resolve_win hnh1 hlenA (win_drop wF) (by decide) (by decide) (by decide)
    xcut (.s5 bi n1 v1)
    · exact ⟨⟨P0.mv hB0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hax1, ⟨hv1, hn1, hno1, hp1⟩, wF⟩, hdx1⟩
    · exact hm
  ·
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (a := PfNat.nilAddr) (L := nilBytes) 0 .W64 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx1]; simp)
    have k1 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx1]; simp)
    have hne : wordOfBytes Width.W64 (List.take 8 (List.drop 0 nilBytes)) ≠ 4189022123868430892#64 := by decide
    xrun hk stops ["ps_lines__gen"]
    refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent

set_option maxHeartbeats 4000000 in
/-- After `,"name":`: the head of the name's copy; to the copy's second part, to its join, to a give-up. -/
theorem r_pb_s5 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (bi : BinderInfoRec) (n1 v1 : Nat) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.s5 bi n1 v1) := by
  have hC := pb_runs6 hk room dc x R ra t j p q hE bi n1 v1
  xenter hk
  obtain ⟨hB1, hdx⟩ := hpre
  have hL0 := hB1.1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB1.1.1
  have hj := hB1.1.2.1
  have wA := hB1.1.2.2
  obtain ⟨-, hn1, hno1, -⟩ := hB1.2.2.1
  have w2 := hB1.2.2.2
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  obtain ⟨-, hlA, nlA⟩ := pre_pb wA
  have hn1' : n1 ≤ (x.L.drop (off x.ls j + ((piPre bi).length + 8))).length := hn1
  have hno1' : 0x0A#8 ∉ (x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1 := hno1
  obtain ⟨-, -, -, hJ2'⟩ := win_next_pb hLA hj wA hlA nlA hn1' hno1' w2 (by decide)
  rw [show kName.length = 8 from rfl] at hJ2'
  have ho2 : off x.ls j + ((piPre bi).length + 8 + n1 + 8) ≤ x.L.length := by omega
  have hinv : LineInv (fN x j bi n1).L := lineInv_in hLA hj hJ2'
  have hrA : X86WP.RdOK (fN x j bi n1).p (fN x j bi n1).L.length := rd_sub hrL ho2 hLlt
  have hdi : s.regs.rdx.toBitVec + 8#64 = (fN x j bi n1).p := by
    rw [hdx]
    show x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8)) + BitVec.ofNat 64 n1 + BitVec.ofNat 64 8 =
      x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8))
    rw [ofNat_add3, ofNat_add3]
    congr 2; omega
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have r1 := rd_fld (A := fN x j bi n1) (O := off x.ls j + ((piPre bi).length + 8 + n1 + 8)) rfl rfl 0 .W64
    (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) (addr := s.regs.rdx.toBitVec + 8#64) (by rw [hdi]; simp)
  rw [List.drop_zero] at r1
  xstep 2
  refine head_wpS (rest := []) l6 (fN x j bi n1) hdi hinv hrA r1 ?_ ?_ ?_ ?_
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.2.2 _ (P1.mv hB1 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1)
      hP' (mem_fr hfr rfl hm')
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.2.1 _ (P1.mv hB1 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1)
      hP' (mem_fr hfr rfl hm')
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.1 _ (P1.mv hB1 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1)
      hP' (mem_fr hfr rfl hm')
  ·
    intro s' hfr hres
    xrun hk
    xcut (.r6 bi n1 v1)
    · exact ⟨P1.mv hB1 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1, Or.inl hres⟩
    · exact mem_fr hfr rfl hm

/-- At the body's or the name's separator: the line holds the bytes up to the next field. -/
theorem p1_len {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {n1 v1 : Nat} {s : MachineData} (h : P1 room dc x t j p q bi n1 v1 s) :
    ∃ hj : j < x.ls.length, (piPre bi).length + 8 + n1 + 8 ≤ (x.ls[j]'hj).length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hLA, -⟩ := h.1.1
  have hj := h.1.2.1
  obtain ⟨-, hlA, nlA⟩ := pre_pb h.1.2.2
  obtain ⟨-, hn1, hno1, -⟩ := h.2.2.1
  obtain ⟨-, -, -, hJ⟩ := win_next_pb hLA hj h.1.2.2 hlA nlA (n := n1) hn1 hno1 h.2.2.2 (by decide)
  exact ⟨hj, by rw [show kName.length = 8 from rfl] at hJ; exact hJ⟩

theorem p2_len {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {n1 v1 n2 v2 : Nat} {s : MachineData}
    (h : P2 room dc x t j p q bi n1 v1 n2 v2 s) :
    ∃ hj : j < x.ls.length, (piPre bi).length + 8 + n1 + 8 + n2 + 8 ≤ (x.ls[j]'hj).length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hLA, -⟩ := h.1.1.1
  have hj := h.1.1.2.1
  obtain ⟨-, hlA, nlA⟩ := pre_pb h.1.1.2.2
  obtain ⟨-, hn1, hno1, -⟩ := h.1.2.2.1
  obtain ⟨wB, hlB, nlB, -⟩ := win_next_pb hLA hj h.1.1.2.2 hlA nlA (n := n1) hn1 hno1 h.1.2.2.2 (by decide)
  rw [show kName.length = 8 from rfl] at hlB
  obtain ⟨-, hn2, hno2, -⟩ := h.2.2.1
  obtain ⟨-, -, -, hJ⟩ := win_next_pb hLA hj wB hlB nlB (n := n2) hn2 hno2 h.2.2.2 (by decide)
  exact ⟨hj, by rw [show kType.length = 8 from rfl] at hJ; exact hJ⟩

set_option maxHeartbeats 4000000 in
/-- The name's join: `r9` takes it, and `,"type":` follows it; to the type's copy, to `gen`. -/
theorem r_pb_r6 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (bi : BinderInfoRec) (n1 v1 : Nat) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.r6 bi n1 v1) := by
  xenter hk
  obtain ⟨hB1, hres⟩ := hpre
  have hL0 := hB1.1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB1.1.1
  obtain ⟨hj, hJ2⟩ := p1_len hB1
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  rcases hres with ⟨n2, v2, hdx2, hax2, hv2, hn2, hno2, hp2⟩ | ⟨hdx2, hax2, -⟩
  ·
    have hn2' : n2 ≤ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).length := hn2
    have hno2' : 0x0A#8 ∉ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2 := hno2
    have hJ2n := nat_in_line hLA hj hJ2 hn2' hno2'
    have hb8 := in_bytes hLA hj hJ2n (show 8 ≤ 64 by omega)
    have hdx2' : s.regs.rdx.toBitVec =
        x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8) + n2) :=
      (hdx2 : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8)) +
        BitVec.ofNat 64 n2).trans (ofNat_add3 _ _ _)
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + ((piPre bi).length + 8 + n1 + 8) + n2) .W64 (by simp only [LoopMem]; xent)
      (by simp only [Width.bytes]; omega) hdx2'
    have k1 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrL (o := off x.ls j + ((piPre bi).length + 8 + n1 + 8) + n2) (by omega) hLlt hdx2'
    xrun hk stops ["ps_lines__gen"]
    · refine exit_gen hgen ?_ ?_
      · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      · simp only [LoopMem]; xent
    rename_i hc2
    xcut (.s6 bi n1 v1 n2 v2)
    · exact ⟨⟨P1.mv hB1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hax2, ⟨hv2, hn2, hno2, hp2⟩,
        win_cmp' (w := .W64) (n := 8) (by omega) rfl rfl rfl hc2 (by decide)⟩, hdx2⟩
    · exact hm
  ·
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (a := PfNat.nilAddr) (L := nilBytes) 0 .W64 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx2]; simp)
    have k1 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx2]; simp)
    have hne : wordOfBytes Width.W64 (List.take 8 (List.drop 0 nilBytes)) ≠ 4189022137156379180#64 := by decide
    xrun hk stops ["ps_lines__gen"]
    refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent

set_option maxHeartbeats 4000000 in
/-- After `,"type":`: the head of the type's copy; to the copy's second part, to its join, to a give-up. -/
theorem r_pb_s6 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (bi : BinderInfoRec) (n1 v1 n2 v2 : Nat) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.s6 bi n1 v1 n2 v2) := by
  have hC := pb_runs7 hk room dc x R ra t j p q hE bi n1 v1 n2 v2
  xenter hk
  obtain ⟨hB2, hdx⟩ := hpre
  have hL0 := hB2.1.1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB2.1.1.1
  obtain ⟨hj, hJ3⟩ := p2_len hB2
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  have ho3 : off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) ≤ x.L.length := by omega
  have hinv : LineInv (fT x j bi n1 n2).L := lineInv_in hLA hj hJ3
  have hrA : X86WP.RdOK (fT x j bi n1 n2).p (fT x j bi n1 n2).L.length := rd_sub hrL ho3 hLlt
  have hdi : s.regs.rdx.toBitVec + 8#64 = (fT x j bi n1 n2).p := by
    rw [hdx]
    show x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8)) + BitVec.ofNat 64 n2 +
      BitVec.ofNat 64 8 = x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))
    rw [ofNat_add3, ofNat_add3]
    congr 2; omega
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have r1 := rd_fld (A := fT x j bi n1 n2) (O := off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8)) rfl rfl
    0 .W64 (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) (addr := s.regs.rdx.toBitVec + 8#64) (by rw [hdi]; simp)
  rw [List.drop_zero] at r1
  xstep 2
  refine head_wpS (rest := []) l7 (fT x j bi n1 n2) hdi hinv hrA r1 ?_ ?_ ?_ ?_
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.2.2 _ (P2.mv hB2 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1)
      hP' (mem_fr hfr rfl hm')
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.2.1 _ (P2.mv hB2 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1)
      hP' (mem_fr hfr rfl hm')
  · intro s' hfr hP'
    exact exit_runs fun m hm' => hC.1 _ (P2.mv hB2 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1)
      hP' (mem_fr hfr rfl hm')
  ·
    intro s' hfr hres
    xrun hk
    xcut (.r7 bi n1 v1 n2 v2)
    · exact ⟨P2.mv hB2 (SameL.fr hfr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfr.2.2.2.2.2.1 hfr.2.2.2.2.2.2.1, Or.inl hres⟩
    · exact mem_fr hfr rfl hm

set_option maxHeartbeats 4000000 in
/-- The type's join: `r10` takes it, and the first four bytes of `},"ie":` follow it; to the index, to `gen`. -/
theorem r_pb_r7 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (bi : BinderInfoRec) (n1 v1 n2 v2 : Nat) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.r7 bi n1 v1 n2 v2) := by
  xenter hk
  obtain ⟨hB2, hres⟩ := hpre
  have hL0 := hB2.1.1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB2.1.1.1
  obtain ⟨hj, hJ3⟩ := p2_len hB2
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  rcases hres with ⟨n3, v3, hdx3, hax3, hv3, hn3, hno3, hp3⟩ | ⟨hdx3, hax3, -⟩
  ·
    have hn3' : n3 ≤ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).length := hn3
    have hno3' : 0x0A#8 ∉ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3 := hno3
    have hJ3n := nat_in_line hLA hj hJ3 hn3' hno3'
    have hb8 := in_bytes hLA hj hJ3n (show 8 ≤ 64 by omega)
    have hdx3' : s.regs.rdx.toBitVec =
        x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3) :=
      (hdx3 : s.regs.rdx.toBitVec = x.base +
        BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8)) + BitVec.ofNat 64 n3).trans
        (ofNat_add3 _ _ _)
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3) .W32 (by simp only [LoopMem]; xent)
      (by simp only [Width.bytes]; omega) hdx3'
    have k1 : X86WP.RdOK s.regs.rdx.toBitVec 4 :=
      rd_at_off hrL (o := off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3) (by omega) hLlt hdx3'
    xrun hk stops ["ps_lines__gen"]
    · refine exit_gen hgen ?_ ?_
      · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      · simp only [LoopMem]; xent
    rename_i hc3
    xcut (.s7 bi n1 v1 n2 v2 n3 v3)
    · exact ⟨P2.mv hB2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl, hax3, ⟨hv3, hn3, hno3, hp3⟩,
        win_cmp' (w := .W32) (n := 4) (by omega) rfl rfl rfl hc3 (by decide), hdx3⟩
    · exact hm
  ·
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (a := PfNat.nilAddr) (L := nilBytes) 0 .W32 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx3]; simp)
    have k1 : X86WP.RdOK s.regs.rdx.toBitVec 4 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx3]; simp)
    have hne : wordOfBytes Width.W32 (List.take 4 (List.drop 0 nilBytes)) ≠ 1763847293#32 := by decide
    xrun hk stops ["ps_lines__gen"]
    refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent

set_option maxHeartbeats 4000000 in
/-- After `},"i`: the rest of `},"ie":`, and the index by the prediction; to the miss, to the join, to `gen`. -/
theorem r_pb_s7 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (bi : BinderInfoRec)
    (n1 v1 n2 v2 n3 v3 : Nat) :
    (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.s7 bi n1 v1 n2 v2 n3 v3) := by
  xenter hk
  obtain ⟨hB2, f10, ⟨hv3, hn3, hno3, hp3⟩, wI1, hdx3⟩ := hpre
  obtain ⟨⟨⟨hL, hj, wA⟩, f8, ⟨hv1, hn1, hno1, hp1⟩, w2⟩, f9, ⟨hv2, hn2, hno2, hp2⟩, w3⟩ := hB2
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hmar := hLA.2.2.1
  have hlen := off_lt hj
  obtain ⟨-, hlA, nlA⟩ := pre_pb wA
  have hn1' : n1 ≤ (x.L.drop (off x.ls j + ((piPre bi).length + 8))).length := hn1
  have hno1' : 0x0A#8 ∉ (x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1 := hno1
  obtain ⟨wB, hlB, nlB, -⟩ := win_next_pb hLA hj wA hlA nlA hn1' hno1' w2 (by decide)
  rw [show kName.length = 8 from rfl] at hlB
  have hn2' : n2 ≤ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).length := hn2
  have hno2' : 0x0A#8 ∉ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2 := hno2
  obtain ⟨wC, hlC, nlC, hJ3'⟩ := win_next_pb hLA hj wB hlB nlB hn2' hno2' w3 (by decide)
  rw [show kType.length = 8 from rfl] at hlC hJ3'
  have hn3' : n3 ≤ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).length := hn3
  have hno3' : 0x0A#8 ∉ (x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3 := hno3
  have hJ3n := nat_in_line hLA hj hJ3' hn3' hno3'
  have hb15 := in_bytes hLA hj hJ3n (show 15 ≤ 64 by omega)
  have hB : ConLeche.Json.NumberText (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1))
      (v1 : Int) := nat_text hn1 hno1 hp1
  have nB : (10 : UInt8) ∉ bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1) := nlf_bytesU hno1'
  have hN : ConLeche.Json.NumberText (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2))
      (v2 : Int) := nat_text hn2 hno2 hp2
  have nN : (10 : UInt8) ∉ bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2) :=
    nlf_bytesU hno2'
  have hT : ConLeche.Json.NumberText
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3)) (v3 : Int) :=
    nat_text hn3 hno3 hp3
  have nT : (10 : UInt8) ∉ bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3) :=
    nlf_bytesU hno3'
  have hdx3' : s.regs.rdx.toBitVec =
      x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3) :=
    (hdx3 : s.regs.rdx.toBitVec = x.base +
      BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8)) + BitVec.ofNat 64 n3).trans
      (ofNat_add3 _ _ _)
  have hdx3'' : s.regs.rdx.toBitVec + 3#64 =
      x.base + BitVec.ofNat 64 (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3 + 3) := by
    rw [hdx3', ofNat_add3]
  obtain ⟨J4, hJ4e⟩ : ∃ J4, J4 = (piPre bi).length + 8 + n1 + 8 + n2 + 8 + n3 + 7 := ⟨_, rfl⟩
  have hdx3''' : s.regs.rdx.toBitVec + 7#64 = x.base + BitVec.ofNat 64 (off x.ls j + J4) := by
    rw [hdx3', ofNat_add3]; congr 2; omega
  have r2 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 3#64)
    (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3 + 3) .W32 (by simp only [LoopMem]; xent)
    (by simp only [Width.bytes]; omega) hdx3''
  have k2 : X86WP.RdOK (s.regs.rdx.toBitVec + 3#64) 4 :=
    rd_at_off hrL (o := off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3 + 3) (by omega) hLlt hdx3''
  have r3 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 7#64)
    (off x.ls j + J4) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx3'''
  have k3 : X86WP.RdOK (s.regs.rdx.toBitVec + 7#64) 8 :=
    rd_at_off hrL (o := off x.ls j + J4) (by omega) hLlt hdx3'''
  xstep 3
  · refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent
  rename_i hc4
  have wI2 : Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3 + 3) (kIe.drop 3) :=
    win_cmp' (w := .W32) (n := 4) (by omega) rfl rfl rfl hc4 (by decide)
  have w4 : Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3) kIe :=
    win_join kIe 3 (by decide) (by have := win_sub wI1 0 (kIe.take 3) (by decide) (by decide); simpa using this) wI2
  obtain ⟨wD, hlD, nlD, hJ4'⟩ := win_next_pb hLA hj wC hlC nlC hn3' hno3' w4 (by decide)
  rw [show kIe.length = 7 from rfl, ← hJ4e] at hlD hJ4'
  have h64 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  xrun hk stops ["ps_lines__gen"]
  ·
    xcut (.miss bi (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3)) v1 v2 v3 J4)
    · unfold MissF NumsF
      exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
        hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hdx3'''⟩
    · exact hm
  ·
    xcut (.miss bi (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3)) v1 v2 v3 J4)
    · unfold MissF NumsF
      exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
        hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hdx3'''⟩
    · exact hm
  ·
    rename_i heq _ hms h9
    have hW : ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred.pos hP hms
    obtain ⟨w, hw1, hw2, hw12, hbw⟩ := ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW.hit hW
      (bs := (x.L.drop (off x.ls j + J4)).take 8) (by rw [List.length_take, List.length_drop]; omega) heq
    have h9' : BitVec.setWidth 8 s.regs.r13.toBitVec ≠ 57#8 := by
      intro h; rw [h] at h9; exact absurd h9 (by decide)
    xcut (.join bi (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3)) v1 v2 v3 J4)
    · unfold JoinF NumsF IdxRes aI
      refine ⟨⟨LoopRegs.setP hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
        (ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW.next hW h9').pred, hj, wD, hlD, nB, nN, nT,
        hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, Or.inl ⟨8, w, ?_, hw12, by omega, ?_,
          ConLecheX86.Hand.Prove.F1.PsLinesPredict.lf_not_mem_take8 hbw, Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hbw (by omega) hw2)⟩⟩
      · show s.regs.rdx.toBitVec + 15#64 = _
        rw [hdx3', ofNat_add3, ofNat_add3]; congr 2; omega
      · rw [List.length_drop]; omega
    · exact hm
  ·
    rename_i heq _ hms _ htop _ _ _ _ _ _ _
    have hW : ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred.pos hP hms
    obtain ⟨w, hw1, hw2, hw12, hbw⟩ := ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW.hit hW
      (bs := (x.L.drop (off x.ls j + J4)).take 8) (by rw [List.length_take, List.length_drop]; omega) heq
    xcut (.join bi (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3)) v1 v2 v3 J4)
    · unfold JoinF NumsF IdxRes aI
      refine ⟨⟨LoopRegs.setP hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
        (ConLecheX86.Hand.Prove.F1.PsLinesCarryStep.Pred.carryHit hP hms htop), hj, wD, hlD, nB, nN, nT,
        hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, Or.inl ⟨8, w, ?_, hw12, by omega, ?_,
          ConLecheX86.Hand.Prove.F1.PsLinesPredict.lf_not_mem_take8 hbw, Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hbw (by omega) hw2)⟩⟩
      · show s.regs.rdx.toBitVec + 15#64 = _
        rw [hdx3', ofNat_add3, ofNat_add3]; congr 2; omega
      · rw [List.length_drop]; omega
    · exact hm
  ·
    rename_i heq _ hms _ _
    have hW : ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred.pos hP hms
    obtain ⟨w, hw1, hw2, hw12, hbw⟩ := ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW.hit hW
      (bs := (x.L.drop (off x.ls j + J4)).take 8) (by rw [List.length_take, List.length_drop]; omega) heq
    xcut (.join bi (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8))).take n1))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8))).take n2))
      (bytesU ((x.L.drop (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8))).take n3)) v1 v2 v3 J4)
    · unfold JoinF NumsF IdxRes aI
      refine ⟨⟨LoopRegs.setP hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
        ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred.init, hj, wD, hlD, nB, nN, nT,
        hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, Or.inl ⟨8, w, ?_, hw12, by omega, ?_,
          ConLecheX86.Hand.Prove.F1.PsLinesPredict.lf_not_mem_take8 hbw, Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hbw (by omega) hw2)⟩⟩
      · show s.regs.rdx.toBitVec + 15#64 = _
        rw [hdx3', ofNat_add3, ofNat_add3]; congr 2; omega
      · rw [List.length_drop]; omega
    · exact hm

omit [XHost] in
/-- The bytes up to `},"ie":` of a `forallE` line hold no LF. -/
theorem piPre4_nlf {bi : BinderInfoRec} {sB sN sT : List UInt8} (hB : (10 : UInt8) ∉ sB)
    (hN : (10 : UInt8) ∉ sN) (hT : (10 : UInt8) ∉ sT) :
    (10 : UInt8) ∉ piPre bi ++ kB_pb ++ sB ++ kName ++ sN ++ kType ++ sT ++ kIe := by
  have hbt : (10 : UInt8) ∉ piPre bi := by cases bi <;> decide
  simp only [List.mem_append, not_or]
  exact ⟨⟨⟨⟨⟨⟨⟨hbt, by decide⟩, hB⟩, by decide⟩, hN⟩, by decide⟩, hT⟩, by decide⟩

set_option maxHeartbeats 4000000 in
theorem r_pbody_miss {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat) :
    (pcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.miss bi sB sN sT v1 v2 v3 J4) := by
  xenter hk
  obtain ⟨⟨hL, hj, wD, hlD, nB, nN, nT, hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hdi⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hJ4 : J4 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (piPre4_nlf nB nN nT) wD
    rwa [hlD] at this
  have hJ8 : 8 ≤ J4 := by
    rw [← hlD]; simp only [List.length_append]
    have : 8 ≤ (piPre bi).length := by cases bi <;> decide
    omega
  have hoA : off x.ls j + J4 + 64 ≤ x.L.length := in_bytes hLA hj hJ4 (show 64 ≤ 64 by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hdi' : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J4) := hdi
  have hrd1 : X86WP.RdOK s.regs.rdi.toBitVec 1 := rd_at_off hrL (by omega) hLlt hdi'
  refine wpS_open_p2 (fun img val fb ofs hP2 => ?_)
  refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + J4) .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [LoopMemV]; xent) (by simp only [Width.bytes]; omega) hdi' (fun r1 => ?_)
  have hOL : off x.ls j + J4 < x.L.length := by omega
  have hb0 : ∀ {c : BitVec 8}, wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + J4) x.L)) = c →
      x.L[off x.ls j + J4]'hOL = c := by
    intro c hc
    rw [take1_of_lt hOL] at hc
    exact BitVec.eq_of_toNat_eq (by rw [← wob8_toNat, hc])
  have hP2' := hP2
  rcases hP2' with ⟨rfl, rfl, hfb⟩ | hV
  ·
    have hrd8 : X86WP.RdOK s.regs.rdi.toBitVec 8 := rd_at_off hrL (by omega) hLlt hdi'
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + J4) .W64
      (addr := s.regs.rdi.toBitVec) (by simp only [LoopMemV]; xent) (by simp only [Width.bytes]; omega) hdi'
      (fun r0 => ?_)
    simp only [LoopMemV]
    xrun hk
    ·
      xcut (.pf bi sB sN sT v1 v2 v3 J4)
      · unfold MissF NumsF
        exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
          hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      xcut (.pf bi sB sN sT v1 v2 v3 J4)
      · unfold MissF NumsF
        exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
          hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      exfalso
      have h0 : bswap64 (wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + J4) x.L))) = 0#64 := by
        assumption
      have h1 : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + J4) x.L)) = fb := by
        assumption
      exact none_no_hit (by simp only [List.length_take, List.length_drop]; omega) hfb h0
        (by simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]; exact hb0 h1)
  ·
    have hV' := hV
    obtain ⟨v, n, pre, hn1, hn2, hn8, hv1', hv2', hpre, hval, hofs, hfbv, himg⟩ := hV'
    have hO8 : 8 ≤ off x.ls j + J4 + n := by omega
    have hA : s.regs.rdi.toBitVec + ofs = x.base + BitVec.ofNat 64 (off x.ls j + J4 + n - 8) := by
      rw [hofs, hdi']; exact addr_off hO8 (by omega)
    have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + ofs) 8 := rd_at_off hrL (by omega) hLlt hA
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + J4 + n - 8) .W64
      (addr := s.regs.rdi.toBitVec + ofs) (by simp only [LoopMemV]; xent)
      (by simp only [Width.bytes]; omega) hA (fun r0 => ?_)
    have h10' : 10 ^ n ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) hn2
    have hnr : ∀ (_ : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + J4 + n - 8) x.L))) = img)
        (_ : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + J4) x.L)) = fb)
        (s' : MachineData), s'.regs.rdx.toBitVec = s.regs.rdi.toBitVec + ofs + 8#64 →
        s'.regs.rax.toBitVec = BitVec.setWidth 64 val →
        IdxRes (aI x j J4) s'.regs.rax.toBitVec s'.regs.rdx.toBitVec := by
      intro hw hb s' hdx hax
      have hby : bytesU ((x.L.drop (off x.ls j + J4)).take n) = digitsN n v :=
        hit_bytes hn1 hn2 hn8 hpre hO8 (by omega) (hw.trans himg) ((hb0 hb).trans hfbv)
      have hH : HitN (aI x j J4).L n v := ⟨hn1, hn2, hby, hv1', hv2'⟩
      refine Or.inl ⟨n, v, ?_, ?_, by omega, ?_, HitN.no_lf hH, Or.inr hH⟩
      · rw [hdx, hofs, hdi, BitVec.add_assoc, BitVec.sub_add_cancel]
      · rw [hax, hval]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · simp only [aI, List.length_drop]; omega
    simp only [LoopMemV]
    xrun hk
    ·
      xcut (.pf bi sB sN sT v1 v2 v3 J4)
      · unfold MissF NumsF
        exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
          hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      xcut (.pf bi sB sN sT v1 v2 v3 J4)
      · unfold MissF NumsF
        exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
          hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      have hw : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + J4 + n - 8) x.L))) = img := by assumption
      have hb : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + J4) x.L)) = fb := by
        assumption
      have h9' : BitVec.setWidth 8 img ≠ 57#8 := by
        have h := (by assumption : (BitVec.setWidth 8 img == 57#8) = false)
        intro e; rw [e] at h; exact absurd h (by decide)
      xcut (.join bi sB sN sT v1 v2 v3 J4)
      · unfold JoinF NumsF
        exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
          hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hnr hw hb _ rfl rfl⟩
      · exact sat_of_V (Or.inr (Pred2V.next hV h9')) (by simp only [LoopMemV]; xsep hm)
    ·
      have hw : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + J4 + n - 8) x.L))) = img := by assumption
      have hb : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + J4) x.L)) = fb := by
        assumption
      xcut (.join bi sB sN sT v1 v2 v3 J4)
      · unfold JoinF NumsF
        exact ⟨⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wD, hlD, nB, nN, nT,
          hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hnr hw hb _ rfl rfl⟩
      · exact sat_of_V (Pred2V.reset hV) (by simp only [LoopMemV]; xsep hm)

set_option maxHeartbeats 4000000 in
/-- The call: `pf_nat` on the index, and the next predictions from its value: the first (`r12`, `r13`) from the
eight bytes there, one up, when it has eight digits and its last digit is not `9`, else none; the second from the
bytes that end at the number's last digit, one up, when `100 ≤ v < 10^9` is not of eight digits and its last digit
is not `9`, else the cells as they were; to the join or to a give-up. -/
theorem r_pbody_pf {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (bi : BinderInfoRec) (sB sN sT : List UInt8)
    (v1 v2 v3 J4 : Nat) :
    (pcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.pf bi sB sN sT v1 v2 v3 J4) := by
  xenter hk
  obtain ⟨⟨hL, hj, wD, hlD, nB, nN, nT, hB, hN, hT, hv1, hv2, hv3, h8, h9, h10⟩, hdi⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hJ4 : J4 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (piPre4_nlf nB nN nT) wD
    rwa [hlD] at this
  have hJ8 : 8 ≤ J4 := by
    rw [← hlD]; simp only [List.length_append]
    have : 8 ≤ (piPre bi).length := by cases bi <;> decide
    omega
  have hmar := hLA.2.2.1
  have ho4 : off x.ls j + J4 ≤ x.L.length := by omega
  have hoA : off x.ls j + J4 + 64 ≤ x.L.length := in_bytes hLA hj hJ4 (show 64 ≤ 64 by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  refine wpS_open_p2 (fun img val fb ofs hP2 => ?_)
  xrun hk
  simp only [LoopMemV]
  rw [lend_split x.base x.L ho4]
  xcallHe hpf with (⟨x.base + BitVec.ofNat 64 (off x.ls j + J4), x.L.drop (off x.ls j + J4)⟩ :
    ConLecheX86.Prove.F1.LineArgs) (frame := F4)
  case hd => omega
  case hmem =>
    simp only [PfNat.pfNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, lineInv_in hLA hj hJ4⟩
  case hacc => exact rd_sub hrL ho4 hLlt
  case hstk => exact stk_call hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (endH_at hE h14 h15 hkept hends (any_drop_pb (by xent) hm')))
  intro s4 hres4
  obtain ⟨hres4, -, h_di4, h8_4, h9_4, h10_4, -⟩ := hres4
  have edi : s4.regs.rdi = s.regs.rdi := h_di4
  have e8 : s4.regs.r8 = s.regs.r8 := h8_4
  have e9 : s4.regs.r9 = s.regs.r9 := h9_4
  have e10 : s4.regs.r10 = s.regs.r10 := h10_4
  simp only [PfNat.pfNatC]
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMemV dc x R ra t q s.regs.rsp.toBitVec img val fb ofs))
    (fun m hm => by xnorm_at hm; simp only [LoopMemV]; rw [lend_split x.base x.L ho4]; xsep hm) ?_
  simp only [LoopMemV]
  have hdi4 : s4.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J4) := by rw [edi]; exact hdi
  refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + J4) .W64 (addr := s4.regs.rdi.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdi4 (fun r1 => ?_)
  have k1 : X86WP.RdOK s4.regs.rdi.toBitVec 8 := rd_at_off hrL (o := off x.ls j + J4) (by omega) hLlt hdi4
  have f8 : s4.regs.r8.toBitVec = BitVec.ofNat 64 v1 := by rw [e8]; exact h8
  have f9 : s4.regs.r9.toBitVec = BitVec.ofNat 64 v2 := by rw [e9]; exact h9
  have f10 : s4.regs.r10.toBitVec = BitVec.ofNat 64 v3 := by rw [e10]; exact h10
  rcases hres4 with ⟨n, v, hdx4, hax4, hv, hn, hno, hp⟩ | ⟨hdx4, hax4, -⟩
  ·
    have hax4' : s4.regs.rax.toBitVec = BitVec.ofNat 64 v := hax4
    have hdx4' : s4.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J4) + BitVec.ofNat 64 n := hdx4
    have hI : IdxRes (aI x j J4) s4.regs.rax.toBitVec s4.regs.rdx.toBitVec :=
      Or.inl ⟨n, v, hdx4, hax4, hv, hn, hno, Or.inl hp⟩
    have hp' : ConLeche.Json.parseNumber (line (x.L.drop (off x.ls j + J4))) =
        some ((v : Int), (line (x.L.drop (off x.ls j + J4))).drop n) := hp
    xrun hk
    ·
      have hult : (s4.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true := by assumption
      have hd9 : (BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + J4) x.L)))) == 57#8) = false := by assumption
      have hr : 10 ^ 7 ≤ v ∧ v < 10 ^ 8 := by
        rw [hax4'] at hult
        have hv64 : v < 2 ^ 64 := by omega
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at hult
        omega
      obtain ⟨-, hb⟩ := ConLecheX86.Hand.Prove.F1.PsLinesPredict.take8_of_parse hn hno hp' hr.1 hr.2
      have h9' : BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + J4) x.L)))) ≠ 57#8 := by
        intro h; rw [h] at hd9; exact absurd hd9 (by decide)
      have hW := ConLecheX86.Hand.Prove.F1.PsLinesPred627.PredW.miss hr.1 hr.2 hb h9'
      rw [← hax4'] at hW
      xcut (.join bi sB sN sT v1 v2 v3 J4)
      · unfold JoinF NumsF
        exact ⟨⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hW.pred, hj, wD, hlD, nB, nN,
          nT, hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hI⟩
      · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
    ·
      xcut (.join bi sB sN sT v1 v2 v3 J4)
      · unfold JoinF NumsF
        exact ⟨⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
          hP, hj, wD, hlD, nB, nN,
          nT, hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hI⟩
      · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
    ·
      have hr1 : (s4.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = false := by assumption
      have hr2 : (s4.regs.rax.toBitVec - 100#64).ult 999999900#64 = true := by assumption
      have hvr : 100 ≤ v ∧ v < 10 ^ 9 ∧ ¬ (10 ^ 7 ≤ v ∧ v < 10 ^ 8) := by
        rw [hax4'] at hr1 hr2
        simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_sub,
          BitVec.toNat_ofNat] at hr1 hr2
        omega
      obtain ⟨hn3, hn9⟩ := set_len hp' hn hno hvr.1 hvr.2.1
      have hdx' : s4.regs.rdx.toBitVec = s4.regs.rdi.toBitVec + BitVec.ofNat 64 n := by
        rw [hdx4', hdi4]
      rw [hdx', X86WP.bv_add_sub_cancel_left]
      generalize hc : BitVec.ofNat 64 n - 8#64 = c
      have hA : s4.regs.rdi.toBitVec + c = x.base + BitVec.ofNat 64 (off x.ls j + J4 + n - 8) := by
        rw [← hc, hdi4]; exact addr_off (by omega) (by omega)
      refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + J4 + n - 8) .W64
        (addr := s4.regs.rdi.toBitVec + c) (by xent) (by simp only [Width.bytes]; omega) hA (fun r2 => ?_)
      have hrd2 : X86WP.RdOK (s4.regs.rdi.toBitVec + c) 8 := rd_at_off hrL (by omega) hLlt hA
      have hrdb : X86WP.RdOK s4.regs.rdi.toBitVec 1 := rd_at_off hrL (by omega) hLlt hdi4
      have hOL : off x.ls j + J4 < x.L.length := by omega
      xrun hk
      ·
        xcut (.join bi sB sN sT v1 v2 v3 J4)
        · unfold JoinF NumsF
          exact ⟨⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
            hP, hj, wD, hlD, nB, nN,
            nT, hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hI⟩
        · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
      ·
        have hd9 := (by assumption : (BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + J4 + n - 8) x.L)))) == 57#8) = false)
        have h9' : BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
            ((x.L.drop (off x.ls j + J4 + n - 8)).take 8))) ≠ 57#8 := by
          intro e; rw [e] at hd9; exact absurd hd9 (by decide)
        have hset := Pred2V.set (L := x.L) (o := off x.ls j + J4) hp' hn hno hvr.1 hvr.2.1
          hvr.2.2 (by omega) (by omega) h9'
        have hval : BitVec.setWidth 32 (s4.regs.rax.toBitVec + 1#64) = BitVec.ofNat 32 (v + 1) := by
          rw [hax4']; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hbyte : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + J4) x.L)) =
            x.L[off x.ls j + J4]'hOL := by
          rw [take1_of_lt hOL]
          exact BitVec.eq_of_toNat_eq (by rw [wob8_toNat])
        refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + J4) .W8
          (addr := s4.regs.rdi.toBitVec) (by xent) (by simp only [Width.bytes]; omega) hdi4 (fun r3 => ?_)
        xrun hk
        have hP2n : Pred2 (bswap64 (wordOfBytes Width.W64
              (List.take 8 (List.drop (off x.ls j + J4 + n - 8) x.L))) + 1#64)
            (BitVec.setWidth 32 (s4.regs.rax.toBitVec + 1#64))
            (wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + J4) x.L))) c := by
          rw [hval, hbyte, ← hc]; exact Or.inr hset
        xcut (.join bi sB sN sT v1 v2 v3 J4)
        · unfold JoinF NumsF
          exact ⟨⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
            hP, hj, wD, hlD, nB, nN,
            nT, hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hI⟩
        · exact sat_of_V hP2n (by simp only [LoopMemV]; xsep hm)
    ·
      rename_i htop _ _ _ _ _ _ _
      have hult : (s4.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true := by assumption
      have hr : 10 ^ 7 ≤ v ∧ v < 10 ^ 8 := by
        rw [hax4'] at hult
        have hv64 : v < 2 ^ 64 := by omega
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at hult
        omega
      obtain ⟨-, hb⟩ := ConLecheX86.Hand.Prove.F1.PsLinesPredict.take8_of_parse hn hno hp' hr.1 hr.2
      have hC := ConLecheX86.Hand.Prove.F1.PsLinesCarryStep.Pred.carryMiss hr.1 hr.2 hb htop
      rw [← hax4'] at hC
      xcut (.join bi sB sN sT v1 v2 v3 J4)
      · unfold JoinF NumsF
        exact ⟨⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hC, hj, wD, hlD, nB, nN,
          nT, hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hI⟩
      · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
    ·
      xcut (.join bi sB sN sT v1 v2 v3 J4)
      · unfold JoinF NumsF
        exact ⟨⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred.init, hj, wD, hlD, nB, nN,
          nT, hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hI⟩
      · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
  ·
    have hax4' : s4.regs.rax.toBitVec = 0#64 := hax4
    have hI : IdxRes (aI x j J4) s4.regs.rax.toBitVec s4.regs.rdx.toBitVec := Or.inr hdx4
    xrun hk
    all_goals first
      | (exfalso
         have hr := (by assumption : (s4.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true)
         rw [hax4'] at hr; exact absurd hr (by decide))
      | (exfalso
         have hr := (by assumption : (s4.regs.rax.toBitVec - 100#64).ult 999999900#64 = true)
         rw [hax4'] at hr; exact absurd hr (by decide))
      | (xcut (.join bi sB sN sT v1 v2 v3 J4)
         · unfold JoinF NumsF
           exact ⟨⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
             hP, hj, wD, hlD, nB, nN,
             nT, hB, hN, hT, hv1, hv2, hv3, f8, f9, f10⟩, hI⟩
         · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm))

/-- **From the head of the `forallE` path every run reaches `T`**, given what runs from `gen`, from a give-up and
from the next line's head do, and the region of the join (`pa_pi`'s body in place). -/
theorem pbody_runs_of {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (hE : EndH R t T)
    (hjoin : ∀ (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat),
      (pcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.join bi sB sN sT v1 v2 v3 J4))
    (bi : BinderInfoRec) {s : MachineData}
    (hpre : (pcuts room dc x R ra t j p q).pre (.head bi) s)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__pbody") s T := by
  have hreg : ∀ i, (qcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) i
    | .head bi => r_pb_head hk room dc x R ra t j p q hgen bi
    | .pbm bi => r_pb_pbm hk room dc x R ra t j p q hE bi
    | .r5 bi => r_pb_r5 hk room dc x R ra t j p q hgen bi
    | .s5 bi n1 v1 => r_pb_s5 hk room dc x R ra t j p q hE bi n1 v1
    | .r6 bi n1 v1 => r_pb_r6 hk room dc x R ra t j p q hgen bi n1 v1
    | .s6 bi n1 v1 n2 v2 => r_pb_s6 hk room dc x R ra t j p q hE bi n1 v1 n2 v2
    | .r7 bi n1 v1 n2 v2 => r_pb_r7 hk room dc x R ra t j p q hgen bi n1 v1 n2 v2
    | .s7 bi n1 v1 n2 v2 n3 v3 => r_pb_s7 hk room dc x R ra t j p q hgen bi n1 v1 n2 v2 n3 v3
    | .miss bi sB sN sT v1 v2 v3 J4 =>
      qregion_miss (r_pbody_miss hk room dc x R ra t j p q bi sB sN sT v1 v2 v3 J4)
    | .pf bi sB sN sT v1 v2 v3 J4 =>
      qregion_pf (r_pbody_pf hk room dc hpf x R ra t j p q hE bi sB sN sT v1 v2 v3 J4)
    | .join bi sB sN sT v1 v2 v3 J4 => qregion_join (hjoin bi sB sN sT v1 v2 v3 J4)
  exact runs_trans ((qcuts room dc x R ra t j p q).runs_label hreg (.head bi) rfl hpre hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines
