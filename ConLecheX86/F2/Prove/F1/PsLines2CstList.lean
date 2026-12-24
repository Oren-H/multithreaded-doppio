import ConLecheX86.F2.Prove.F1.PsLines2MaskSel
import ConLecheX86.F2.Prove.F1.PsLines2MaskMem
import ConLecheX86.F2.Prove.F1.PsLines2CstCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf lmask)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]
/-- The buffer of levels opened under a WP judgement. -/
theorem wpS_buf {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (a : BitVec 64) (F : SepProp) (hP : P ⊢ memRegion a 128 ∗ F)
    (h : ∀ ws : List (BitVec 32), ws.length = 32 → wpS pr Q E s (Satisfies (X86WP.Heap.pointsToWords32 a ws ∗ F))) :
    wpS pr Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨ws, hl, hm⟩ := open32 (k := 32) (by decide) (Satisfies.mono hP hm)
  exact h ws hl m hm

omit [XHost] in
theorem rdB_scr (S : BitVec 64) (g : Rd) (w : BitVec 32) : RdB S { g with w20 := w, macc := g.macc } = RdB S g := rfl

/-- The bytes of a field of the line while the buffer is open. -/
theorem rd_fldB {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {ws : List (BitVec 32)} {j o : Nat} (r : BitVec 64) (i : Nat) (w : Width) (hi : i + w.bytes ≤ (fldA x j o).L.length) {addr : BitVec 64}
    (ha : addr = (fldA x j o).p + BitVec.ofNat 64 i) :
    X86WP.MemRd (SepProp.Satisfies (LoopMemB dc x R ra t q g ws r)) addr w
      (wordOfBytes w (((fldA x j o).L.drop i).take w.bytes)) := by
  simp only [fldA] at hi ha ⊢
  have hl : off x.ls j + o + i + w.bytes ≤ x.L.length := by
    rw [List.length_drop] at hi
    cases w <;> simp only [Width.bytes] at hi ⊢ <;> omega
  rw [List.drop_drop]
  exact rd_at (off x.ls j + o + i) w (by simp only [LoopMemB, LoopF]; xent) hl
    (by rw [ha, BitVec.add_assoc, BitVec.ofNat_add_ofNat])

set_option maxHeartbeats 4000000 in
theorem cr_miss {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (J : Nat) (sN : List UInt8) (n : Nat) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.miss J sN n) := by
  xenter hk
  obtain ⟨hI, wK, hsN, hn, hdi, h8, h9⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, h10⟩ := hI
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  have hJ : (cPre sN).length = J := wK.len
  have k0 : RdOK s.regs.rdi.toBitVec 1 := RdOK.within hrL (by rw [hdi, off_toNat (by omega)]; omega)
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hw : BitVec.setWidth 32 s.regs.r8.toBitVec = nmAt q.ids n := by
    rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := (nmAt q.ids n).isLt; omega
  rw [loopMem_buf]
  refine wpS_buf _ _ (entails_refl _) fun ws hws => ?_
  simp only [LoopF]
  xstep 5
  rw [hw]
  refine wpS_rd2 (rd_at (L := x.L) (a := x.base) (off x.ls j + J) .W8 (by xent) (by simp only [Width.bytes]; omega) hdi) (fun r0 => ?_)
  xstep 2
  ·
    rename_i c1
    have wB : Win (bytesU x.L) (off x.ls j + J) [0x5D] := win_cmp (w := .W8) (n := 1) (by omega) rfl rfl c1 (by decide)
    have g1 := wK.add wB (by decide)
    xcut (.lend (J + 1) sN [] n [] ws g0.macc)
    · exact ⟨⟨(CsIn.same hI0).scr _, by simpa using g1, hsN, hn, by show s.regs.rdi.toBitVec = _; rw [hdi, hJ], by
        show s.regs.r9.toBitVec = _; rw [h9, hJ], by simp, rfl, by decide, hws, rfl, by simp⟩, .nil, adr hdi 1⟩
    · simp only [LoopMemB, LoopF, rdB_scr]
      xsep hm
  ·
    xrun hk
    xcut (.next J sN [] n [] ws g0.macc)
    · exact ⟨⟨(CsIn.same hI0).scr _, by simpa using wK, hsN, hn, by show s.regs.rdi.toBitVec = _; rw [hdi, hJ], by
        show s.regs.r9.toBitVec = _; rw [h9, hJ], by simp, rfl, by decide, hws, rfl, by simp⟩, .nil, by decide, hdi⟩
    · simp only [LoopMemB, LoopF, rdB_scr]
      xsep hm
    · show 100 + 3 * (32 - 0) + 2 < 250; decide

/-- What `InList` keeps when scratch registers but `rsi`, `r8`, `r9`, `r10` change. -/
theorem InList.fr {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)}
    {g0 : Rd} {J : Nat} {sN sU : List UInt8} {n : Nat} {us : List Nat} {ws : List (BitVec 32)} {km : BitVec 32} {s s' : MachineData}
    (h : InList room dc x t j p q g0 J sN sU n us ws km s) (hf : ConLecheX86.Hand.Prove.F1.PsLinesCopy.Fr s s') :
    InList room dc x t j p q g0 J sN sU n us ws km s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1.fr hf, h2, h3, h4, by rw [hf.2.2.2.2.2.1]; exact h5, by rw [hf.2.2.2.2.2.2.1]; exact h6, h7, by rw [hf.2.2.2.1]; exact h8, h9⟩

theorem InList.same0 {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)}
    {g0 : Rd} {J : Nat} {sN sU : List UInt8} {n : Nat} {us : List Nat} {ws : List (BitVec 32)} {km : BitVec 32} {s s' : MachineData}
    (h : InList room dc x t j p q g0 J sN sU n us ws km s) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp)
    (hbx : s'.regs.rbx = s.regs.rbx) (h11 : s'.regs.r11 = s.regs.r11) (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13 = s.regs.r13) (h10 : s'.regs.r10 = s.regs.r10) (h8 : s'.regs.r8 = s.regs.r8) (h9 : s'.regs.r9 = s.regs.r9) (hsi : s'.regs.rsi = s.regs.rsi) :
    InList room dc x t j p q g0 J sN sU n us ws km s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨a1.same hrsp h14 h15 hdf hk hbp hbx h11 h12 h13 h10, a2, a3, a4, by rw [h8]; exact a5, by rw [h9]; exact a6, a7, by rw [hsi]; exact a8, a9⟩

set_option maxHeartbeats 4000000 in
theorem cr_next {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hgen : GenH lgMask room dc x R ra t j p q T) (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.next J sN sU n us ws km) := by
  obtain ⟨k', hk'⟩ := cl_rd_at hk
  xenter hk
  obtain ⟨hI, hU, hl32, hdi⟩ := hpre
  have wK := hI.2.1
  have hws := hI.2.2.2.2.2.2.2.2.2.1
  have hj := hI.1.2.1
  have hLA := hI.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hI.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  have h6 := wK.le hLA hj
  have hb := in_bytes hLA hj h6 (show 8 ≤ 64 by omega)
  have hinv : LineInv (fldA x j J).L := lineInv_in hLA hj h6
  have hrA : X86WP.RdOK (fldA x j J).p (fldA x j J).L.length := rd_sub hrL (by omega) hLlt
  have H : ReadH (.of "cl_rd") (fldA x j J) (InList room dc x t j p q g0 J sN sU n us ws km)
      (LoopMemB dc x R ra t q { g0 with w20 := nmAt q.ids n, macc := km } ws)
      ((ccuts room dc x R ra t j p q g0).Tgt (fun st => Runs st.pc st.data T) (100 + 3 * (32 - us.length) + 2)) :=
    { fr := fun s s' h hf => h.fr hf
      rd := fun r i w addr hi ha => rd_fldB r i w hi ha
      ret := fun s h hN hm => runs_cut (C := ccuts room dc x R ra t j p q g0) (CCut.lval J sN sU n us ws km) rfl
        ⟨h, hU, hl32, hN⟩ hm (by show 100 + 3 * (32 - us.length) + 1 < 100 + 3 * (32 - us.length) + 2; omega)
      gen := fun s h hm => Runs.done (Or.inl (hgen _ s h.1.1 (Satisfies.mono (loopMemB_out hws) hm))) }
  have hC := read_runs (.of "cl_rd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  xstep 1
  refine read_head (rest := []) (.of "cl_rd") (fldA x j J) H hC hI hdi hinv hrA ?_
  intro s' hf hB hN
  xrun hk stops ["ps_lines__gen"]
  xcut (.lval J sN sU n us ws km)
  · exact ⟨hB, hU, hl32, hN⟩
  · show SepProp.Satisfies (LoopMemB dc x R ra t q { g0 with w20 := nmAt q.ids n, macc := km } ws s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm
  · show 100 + 3 * (32 - us.length) + 1 < 100 + 3 * (32 - us.length) + 2; omega

set_option maxHeartbeats 8000000 in
theorem cr_lval {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hgen : GenH lgMask room dc x R ra t j p q T) (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.lval J sN sU n us ws km) := by
  xenter hk
  obtain ⟨hI, hU, hl32, hN⟩ := hpre
  have hI0 := hI
  obtain ⟨hCs, wK0, hsN, hn, h8, h9, hus, hsi, hle32, hws, htk, hcov⟩ := hI
  have hL := hCs.1
  have hj := hCs.2.1
  have h14 := hL.1.2.2.1
  have hok := hL.1.2.2.2.2.2.2.2.2.2.1
  have hacc := hL.1.2.2.2.2.2.2.2.2.2.2.1
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  obtain ⟨n1, v, sV, wK, -, hsV, -, hv19, hax, hdx⟩ := wK0.nat hLA hj hN
  generalize J + n1 = J' at wK hdx
  have hroom := wK.room hLA hj
  have hsz := hok.1.lv.size
  have hle := hok.1.lv.le
  have hlen := hok.1.lv.len
  have hcap := hok.1.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hUv := hU.num hsV
  have hpe : cPre sN ++ sU ++ sV = cPre sN ++ (sU ++ sV) := List.append_assoc ..
  rw [hpe] at wK
  have hxl := hok.1.masks.llen
  have hout : ∀ (s' : MachineData) (ws' : List (BitVec 32)) (m : DataMem), ws'.length = 32 →
      LoopRegs lgMask room dc x t j p q { g0 with w20 := nmAt q.ids n, macc := km } s' →
      Satisfies (LoopMemB dc x R ra t q { g0 with w20 := nmAt q.ids n, macc := km } ws' s'.regs.rsp.toBitVec) m →
      Runs (Kraken.Labels.label! "ps_lines__gen") { s' with dmem := m } T := fun s' ws' m hl h hm =>
    hgen _ _ (h.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (Satisfies.mono (loopMemB_out hl) hm)
  simp only [LoopMemB, LoopF, PCells, IdCells] at hout ⊢
  rw [← h14] at hout ⊢
  xstep 3
  · exact exit_end fun m hm => hout _ ws m hws (CsIn.same hCs).1 hm
  have hvl : v < p.levels.size := by
    have h := (by assumption : s.regs.rax.toBitVec.ult (BitVec.ofNat 64 (toW q).ids.nl) = true)
    have h1 : (toW q).ids.nl = q.ids.nl := rfl
    rw [hax, h1] at h
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
    omega
  have hrt : s.regs.rax.toBitVec.toNat = v := by rw [hax, BitVec.toNat_ofNat]; omega
  xstep 3
  refine wpS_jae_edi rfl (lmask q.ids.lvm v) (fun h => ?_) (fun h' hlt => ?_) ?_
  · have h21 : 2 ^ 17 ≤ v := by simpa only [BitVec.ult, hrt, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] using h
    rw [lmask_ge hok.1 h21]; rfl
  · have h21 : v < 2 ^ 17 := by simpa only [BitVec.ult, hrt, BitVec.toNat_ofNat, decide_eq_true_eq] using hlt
    rw [lmask_lt hok.1 h21] at h'
    have hxo := X86WP.RdOK.of_wr (lm_ok (idx := s.regs.rax.toBitVec) hwT (by omega))
    refine wpS_get (lm_rd (S := s.regs.r14.toBitVec) (idx := s.regs.rax.toBitVec) (xm := (toW q).ids.exm) (lm := (toW q).ids.lvm) (T := (toW q).ids.tab) (by xent) hxl (by omega)) fun r1 => ?_
    rw [hrt] at r1
    xrun hk stops ["ps_lines__lmask13"]
    exact h'
  xcut (.lacc J sN sU n us ws km J' sV v (lmask q.ids.lvm v))
  · exact ⟨hI0.same0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hl32, wK, hUv, hdx, hvl, hax, rfl, rfl, lcov_at hok.1 hvl⟩
  · simp only [LoopMemB, LoopF, PCells, IdCells]; rw [← h14]; exact hm
  · show 100 + 3 * (32 - us.length) < 100 + 3 * (32 - us.length) + 1; omega

set_option maxHeartbeats 8000000 in
theorem cr_lacc {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hgen : GenH lgMask room dc x R ra t j p q T) (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32)
    (J' : Nat) (sV : List UInt8) (v : Nat) (kv : BitVec 32) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.lacc J sN sU n us ws km J' sV v kv) := by
  xenter hk
  obtain ⟨hI, hl32, wK, hUv, hdx, hvl, hax, hcx, hdi, hcv⟩ := hpre
  obtain ⟨hCs, wK0, hsN, hn, h8, h9, hus, hsi, hle32, hws, htk, hcov⟩ := hI
  have hL := hCs.1
  have hj := hCs.2.1
  have h14 := hL.1.2.2.1
  have hok := hL.1.2.2.2.2.2.2.2.2.2.1
  have hacc := hL.1.2.2.2.2.2.2.2.2.2.2.1
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  have hsz := hok.1.lv.size
  have hle := hok.1.lv.le
  have hlen := hok.1.lv.len
  have hcap := hok.1.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have hLv := hacc.2.2.1.2.1
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have k0 : RdOK s.regs.rdx.toBitVec 1 := RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  have hkv : BitVec.setWidth 32 s.regs.rdi.toBitVec = kv := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hcov' : ∀ u ∈ us ++ [v], Covers q.ids.tab (km ||| kv) (NamesOf p.st (lvAt q.ids u).toNat) := by
    intro u hu
    rcases List.mem_append.1 hu with h | h
    · exact (hcov u h).or_left _
    · rw [List.mem_singleton.1 h]; exact hcv.or_right _
  have hCsv : CsIn room dc x t j p q { g0 with w20 := nmAt q.ids n, macc := km ||| kv } s := ⟨LoopRegs.setAcc hCs.1 _, hCs.2.1, hCs.2.2⟩
  have hbA : s.regs.r14.toBitVec + s.regs.rsi.toBitVec * 4#64 + 2424896#64 = s.regs.r14.toBitVec + 2424896#64 + BitVec.ofNat 64 (4 * us.length) := by
    exact tab_place (i := us.length) (by rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) 4 2424896 2424896 _ (by omega) (by decide) (by omega)
  have a1 : WrOK (s.regs.r14.toBitVec + s.regs.rsi.toBitVec * 4#64 + 2424896#64) 4 := by
    rw [hbA, show (2424896#64) = BitVec.ofNat 64 2424896 from rfl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact rdTab_wr hwT _ 4 (by omega) (by omega)
  clear hwT
  have hout : ∀ (s' : MachineData) (ws' : List (BitVec 32)) (m : DataMem), ws'.length = 32 →
      LoopRegs lgMask room dc x t j p q { g0 with w20 := nmAt q.ids n, macc := km ||| kv } s' →
      Satisfies (LoopMemB dc x R ra t q { g0 with w20 := nmAt q.ids n, macc := km ||| kv } ws' s'.regs.rsp.toBitVec) m →
      Runs (Kraken.Labels.label! "ps_lines__gen") { s' with dmem := m } T := fun s' ws' m hl h hm =>
    hgen _ _ (h.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (Satisfies.mono (loopMemB_out hl) hm)
  simp only [LoopMemB, LoopF, PCells, IdCells] at hout ⊢
  rw [← h14] at hout ⊢
  simp only [RdB, MkCells] at hout ⊢
  have hix : (s.regs.rcx.toBitVec + s.regs.rax.toBitVec * 4#64 - (toW q).ids.lv.base).toNat = 4 * v := by
    rw [hcx, show q.ids.lv.base = (toW q).ids.lv.base from rfl, X86WP.bv_add_sub_cancel_left, hax, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have kc : RdOK (s.regs.rcx.toBitVec + s.regs.rax.toBitVec * 4#64) 4 := (RdOK.of_wr hLv).within (by
    rw [show q.ids.lv.base = (toW q).ids.lv.base from rfl, hix]; omega)
  xstep 2
  rw [hkv]
  refine wpS_rd2 (ConLecheX86.Prove.F1.PaConst.rd32_at (vs := (toW q).ids.lv.cells) (j := v) (by xent) hix
    (by show v < q.ids.lv.cells.length; omega)) (fun rc => ?_)
  xstep 1
  clear rc
  refine wpS_wr2 (wr32_place (a := s.regs.r14.toBitVec + 2424896#64) (ws := ws) (j := us.length) (v := lvAt q.ids v)
    (ea := s.regs.r14.toBitVec + s.regs.rsi.toBitVec * 4#64 + 2424896#64) (by xent) hbA (by omega) (by omega)) (fun w1 => ?_)
  have hws' : (ws.set us.length (lvAt q.ids v)).length = 32 := by rw [List.length_set]; exact hws
  have htk' : (ws.set us.length (lvAt q.ids v)).take (us.length + 1) = (us ++ [v]).map (lvAt q.ids) := by
    rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _), htk, List.getElem?_set_self (by omega), List.map_append]; rfl
  have hus' : ∀ u ∈ us ++ [v], u < p.levels.size := by
    intro u hu
    rcases List.mem_append.1 hu with h | h
    · exact hus u h
    · rw [List.mem_singleton.1 h]; exact hvl
  have hsi' : s.regs.rsi.toBitVec + 1#64 = BitVec.ofNat 64 (us ++ [v]).length := by
    rw [hsi, List.length_append, show (1#64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]; rfl
  xstep 2
  refine wpS_rd2 (rd_at (L := x.L) (a := x.base) (off x.ls j + J') .W8 (by xent) (by simp only [Width.bytes]; omega) hdx) (fun r0 => ?_)
  xrun hk stops ["ps_lines__cl_end", "ps_lines__gen", "ps_lines__cl_next"]
  ·
    rename_i c1
    have wB : Win (bytesU x.L) (off x.ls j + J') [0x5D] := win_cmp (w := .W8) (n := 1) (by omega) rfl rfl c1 (by decide)
    have g1 := wK.add wB (by decide)
    rw [List.append_assoc] at g1
    xcut (.lend (J' + 1) sN (sU ++ sV) n (us ++ [v]) (ws.set us.length (lvAt q.ids v)) (km ||| kv))
    · exact ⟨⟨CsIn.same hCsv, g1, hsN, hn, h8, h9, hus', hsi', by rw [List.length_append]; exact hl32, hws', by
        rw [List.length_append]; exact htk', hcov'⟩, hUv, adr hdx 1⟩
    · simp only [LoopMemB, LoopF, PCells, IdCells]; rw [← h14]; simp only [RdB, MkCells]; xsep hm
    · show 20 < 100 + 3 * (32 - us.length); omega
  · exact exit_end fun m hm => hout _ _ m hws' (CsIn.same hCsv).1 (by xsep hm)
  · exact exit_end fun m hm => hout _ _ m hws' (CsIn.same hCsv).1 (by xsep hm)
  ·
    rename_i c1 c2
    have hlt : us.length + 1 < 32 := by
      rw [hsi, show (1#64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat] at c2
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at c2
      omega
    have wB : Win (bytesU x.L) (off x.ls j + J') [0x2C] := win_cmp (w := .W8) (n := 1) (by omega) rfl rfl c1 (by decide)
    have g1 := wK.add wB (by decide)
    rw [List.append_assoc] at g1
    xcut (.next (J' + 1) sN (sU ++ sV ++ [0x2C]) n (us ++ [v]) (ws.set us.length (lvAt q.ids v)) (km ||| kv))
    · exact ⟨⟨CsIn.same hCsv, g1, hsN, hn, h8, h9, hus', hsi', by rw [List.length_append]; exact hl32, hws', by
        rw [List.length_append]; exact htk', hcov'⟩, UsHead.comma hUv (by simp), by rw [List.length_append]; exact hlt, adr hdx 1⟩
    · simp only [LoopMemB, LoopF, PCells, IdCells]; rw [← h14]; simp only [RdB, MkCells]; xsep hm
    · show 100 + 3 * (32 - (us ++ [v]).length) + 2 < 100 + 3 * (32 - us.length)
      rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega

end ConLecheX86.F2.Prove.F1.PsLines2
