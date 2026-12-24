import ConLecheX86.F2.Prove.F1.PsLines6MidNm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (entry_n)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
/-- **The digits of the name's number are counted.** -/
theorem kl_nmiss {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec)
    (P : List UInt8) : (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.nmiss g bi P) := by
  xenter hk
  obtain ⟨h0, hnm, ⟨hwP, hnl, hdx⟩, hax, hcx⟩ := hpre
  simp only [KlCut.g]
  obtain ⟨-, -, h14, -, -, -, -, -, -, -, -, -, -, -, hLA, hrL, -, -, -, -⟩ := h0.core
  have hLP := hA.1
  rw [← h14] at hLP
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have hD8 : 8 ≤ (x.L.drop (off x.ls j + P.length)).length := by rw [List.length_drop]; omega
  have m0 := kn_zeros (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have a0 := lp_rd hLP 2425232 8 (by decide) (by decide)
  xstep 2
  xstep 1
  clear m0 a0
  have m1 := kn_w76 (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have a1 := lp_rd hLP 2425128 8 (by decide) (by decide)
  xstep 1
  clear m1 a1
  have m2 := kn_w80 (dc := dc) (x := x) (R := KtCells t.regs.r14.toBitVec ∗ R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have a2 := lp_rd hLP 2425136 8 (by decide) (by decide)
  xstep 3
  clear m2 a2
  rw [hax, show win x.L (off x.ls j + P.length) ^^^ 3472328296227680304#64 = xw (x.L.drop (off x.ls j + P.length)) from rfl, ← mk.eq_1]
  have pos : ∀ (hn0 : (mk (x.L.drop (off x.ls j + P.length)) == 0#64) = false), ∃ d, ∃ hd : d < 8, (∀ i (hi : i < d), IsD ((x.L.drop (off x.ls j + P.length))[i]'(by omega))) ∧
      ¬ IsD ((x.L.drop (off x.ls j + P.length))[d]'(by omega)) ∧
      (BitVec.setWidth 32 (63#64 - (X86WP.bswap64 (mk (x.L.drop (off x.ls j + P.length)))).clz) ^^^ 63#32).toNat = 8 * d := by
    intro hn0
    obtain ⟨d, hd, h1, h2, -⟩ := entry_n hD8 hn0
    exact ⟨d, hd, h1, h2, pos_bswap_mk hD8 hd h1 h2⟩
  xstep 6
  ·
    xcut (.slow g (lpM p q))
    · exact LpStW.self h0.same
    · exact lm_self hm
  ·
    xcut (.slow g (lpM p q))
    · exact LpStW.self h0.same
    · exact lm_self hm
  · rename_i hn0 _ _ _ _ hz
    obtain ⟨d, hd, hdg, hnd, hE⟩ := pos hn0
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [(pos_zero hE).2 h] at hz; exact absurd hz (by decide)
      · exact h
    rw [advance8 hE hd]
    xstep 2
    ·
      rename_i h48
      have hne : (x.L.drop (off x.ls j + P.length))[0]'(by omega) ≠ 0x30#8 := by
        intro h
        have h2 := (low8_eq_zero_iff hD8).2 h
        rw [show xw (x.L.drop (off x.ls j + P.length)) = s.regs.rax.toBitVec ^^^ 3472328296227680304#64 by rw [hax]; rfl] at h2
        rw [hax] at h48 h2
        generalize win x.L (off x.ls j + P.length) = w at h48 h2
        rw [BitVec.setWidth_xor] at h2
        have h3 : BitVec.setWidth 8 w = 48#8 := by
          have h4 := congrArg (· ^^^ 48#8) h2
          simp only [BitVec.xor_assoc] at h4
          exact (BitVec.xor_zero.symm.trans (congrArg (BitVec.setWidth 8 w ^^^ ·) (by decide : (0#8 : BitVec 8) = BitVec.setWidth 8 3472328296227680304#64 ^^^ 48#8))).trans h4
        rw [h3] at h48; exact absurd h48 (by decide)
      obtain ⟨v2, hN⟩ : ∃ v2, NumAt (x.L.drop (off x.ls j + P.length)) d v2 := ⟨_, NumAt.of_digits hd1 (by omega) hdg hnd (Or.inl hne)⟩
      xcut (.nput g bi P d v2)
      · exact ⟨h0.same, hnm, ⟨hwP, hnl, hdx⟩, ⟨hax, hcx⟩, hd1, by omega, hN, rfl⟩
      · exact hm
    xstep 2
    · xcut (.slow g (lpM p q))
      · exact LpStW.self h0.same
      · exact lm_self hm
    · rename_i h1
      have hd1' : d = 1 := by
        have h2 := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2; omega
      xrun hk stops ["ps_lines__kl_nput"]
      obtain ⟨v2, hN⟩ : ∃ v2, NumAt (x.L.drop (off x.ls j + P.length)) d v2 := ⟨_, NumAt.of_digits hd1 (by omega) hdg hnd (Or.inr hd1')⟩
      xcut (.nput g bi P d v2)
      · exact ⟨h0.same, hnm, ⟨hwP, hnl, hdx⟩, ⟨hax, hcx⟩, hd1, by omega, hN, rfl⟩
      · exact hm
  · rename_i hn0
    obtain ⟨d, hd, hdg, hnd, -⟩ := entry_n hD8 hn0
    exact bswap_mk_ne hD8 hd hdg hnd

set_option maxHeartbeats 4000000 in
/-- **The name's text goes into the table.** -/
theorem kl_nput {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec)
    (P : List UInt8) (d v2 : Nat) : (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.nput g bi P d v2) := by
  xenter hk
  obtain ⟨h0, hnm, ⟨hwP, hnl, hdx⟩, ⟨hax, hcx⟩, hd1, hd7, hN, hdi⟩ := hpre
  simp only [KlCut.g]
  obtain ⟨-, -, h14, -, -, -, -, -, -, -, -, -, -, -, hLA, hrL, -, -, -, -⟩ := h0.core
  have hS : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg _ h14
  have hKA := hA.2.2.2
  rw [← h14] at hKA
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + P.length))
  have hci : s.regs.rcx.toBitVec.toNat = slot 12 (win x.L (off x.ls j + P.length)) := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hc4 : s.regs.rcx.toBitVec.toNat < 4096 := by omega
  obtain ⟨hg, hne⟩ := NumAt.kn (L := x.L) (o := off x.ls j + P.length) (by omega) hd7 hN
  have hw32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 d := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine kn_open fun ks ns hT hz => ?_
  have m1 := kn_key_wr (dc := dc) (x := x) (A := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (ks := ks) (ns := ns) (idx := s.regs.rcx.toBitVec) hS (by rw [hT.lk]; exact hc4) s.regs.rax.toBitVec
  have a1 := kn_key_ok (idx := s.regs.rcx.toBitVec) hKA hc4
  xstep 2
  clear m1 a1
  have m2 := kn_len_wr (dc := dc) (x := x) (A := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (ks := ks.set s.regs.rcx.toBitVec.toNat s.regs.rax.toBitVec) (ns := ns) (idx := s.regs.rcx.toBitVec) hS hT.ln hc4 (BitVec.setWidth 32 s.regs.rdi.toBitVec)
  have a2 := kn_len_ok (idx := s.regs.rcx.toBitVec) hKA hc4
  xstep 1
  clear m2 a2
  obtain ⟨hT', hz'⟩ := hT.put hz hne hg
  rw [hw32, hci, hax]
  xrun hk stops ["ps_lines__kl_name"]
  xcut (.name g bi P d v2)
  · refine ⟨h0.same, hnm, ⟨hwP, hnl, hdx⟩, hd1, hd7, hN, ?_⟩
    show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = _
    rw [hw32]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · exact kn_close hT' hz' hm

set_option maxHeartbeats 8000000 in
/-- **Behind the name's number**: `,"type":`, and the type's eight bytes asked in the table of number texts. -/
theorem kl_name {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec)
    (P : List UInt8) (d v2 : Nat) : (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.name g bi P d v2) := by
  xenter hk
  obtain ⟨h0, ⟨P1, hB, rfl⟩, ⟨hwP, hnl, hdx⟩, hd1, hd7, hN, hcx⟩ := hpre
  simp only [KlCut.g]
  obtain ⟨-, -, h14, -, -, -, -, -, -, -, hacc, -, -, -, hLA, hrL, -, -, -, hst⟩ := h0.core
  have hS : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg _ h14
  have hKx := kt_ok hA.2.1 2425304
  have hKm := RdOK.of_wr hA.2.2.1
  rw [← h14] at hKx hKm
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl hwP) (show 64 ≤ 64 by omega)
  have hDl : d ≤ (x.L.drop (off x.ls j + (P1 ++ kName).length)).length := by rw [List.length_drop]; omega
  have hsN := hN.text hDl (by omega)
  have hlN := bytesU_take_length hDl
  have hwN := win_app' hwP (win_lend hDl) rfl
  generalize hsX : bytesU ((x.L.drop (off x.ls j + (P1 ++ kName).length)).take d) = sN at hsN hlN hwN
  have hPl : ((P1 ++ kName) ++ sN).length = (P1 ++ kName).length + d := by rw [List.length_append, hlN]
  have hnl1 : (10 : UInt8) ∉ (P1 ++ kName) ++ sN := by
    intro h; rcases List.mem_append.1 h with h | h
    · exact hnl h
    · exact hsN.1 h
  have hrm1 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl1 hwN) (show 64 ≤ 64 by omega)
  have hdx1 : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + 16#64 = lpAt x j ((P1 ++ kName) ++ sN).length := by
    rw [hcx, BitVec.add_comm (BitVec.ofNat 64 d), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 d), ← BitVec.add_assoc]
    exact (lpAt_add hdx).trans (lpAt_eq (by omega))
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (((P1 ++ kName) ++ sN).length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + (((P1 ++ kName) ++ sN).length + a)) wd (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (((P1 ++ kName) ++ sN).length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (((P1 ++ kName) ++ sN).length + a)) (by omega) hLA.2.2.2 ha
  have r1 := rd 0 .W64 _ hdx1 (by simp only [Width.bytes]; omega)
  have k1 := rk 0 8 _ hdx1 (by omega)
  xstep 3
  clear r1 k1
  have mK := kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (S := s.regs.r14.toBitVec) hS 2425304 4189022137156379180#64
  xstep 2
  · xcut (.slow g (lpM p q))
    · exact LpStW.self h0.same
    · exact lm_self hm
  rename_i hc
  clear mK hKx
  have wB : Win (bytesU x.L) (off x.ls j + ((P1 ++ kName) ++ sN).length) kType := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
  have hwT := win_app' hwN wB rfl
  have hTl : (((P1 ++ kName) ++ sN) ++ kType).length = ((P1 ++ kName) ++ sN).length + 8 := by rw [List.length_append]; rfl
  have hNO : NameOK (HdLam p) (((P1 ++ kName) ++ sN) ++ kType) bi (p.exprs.size - 1) := ⟨P1, sN, v2, hB, rfl, hsN⟩
  have hnl2 : (10 : UInt8) ∉ ((P1 ++ kName) ++ sN) ++ kType := by
    intro h; rcases List.mem_append.1 h with h | h
    · exact hnl1 h
    · exact absurd h (by decide)
  have hdx2 : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec + 24#64 = lpAt x j (((P1 ++ kName) ++ sN) ++ kType).length := by
    rw [show (24#64 : BitVec 64) = 16#64 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc]
    exact (lpAt_add hdx1).trans (lpAt_eq (by omega))
  have r2 := rd 8 .W64 _ (hdx2.trans (lpAt_eq (by omega))) (by decide)
  have k2 := rk 8 8 _ (hdx2.trans (lpAt_eq (by omega))) (by decide)
  xstep 1
  clear r2 k2 rd rk
  have eA : win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length) = wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + (((P1 ++ kName) ++ sN).length + 8)) x.L)) := by
    rw [hTl]
  rw [← eA]
  have mM : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + 2425560#64) .W64 cMul := by
    rw [hS]; exact MemRd.of_pts64 (by simp only [LoopMem, KtCells]; xent)
  xstep 1
  clear mM hKm
  have hrm2 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl2 hwT) (show 64 ≤ 64 by omega)
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [hS]; exact PAcc_tab hacc
  have hkn := hst.num.lk
  have hvn := hst.num.lv
  have hnum := hst.num
  have hsl := slot12 (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length))
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length))
  have hXA := acc_xm hacc
  clear hacc hst eA
  xstep 2
  have hcx1 : ((cMul * win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length)) >>> 52) =
      BitVec.ofNat 64 (slot 12 (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length))) := by
    apply BitVec.eq_of_toNat_eq; rw [hsl, BitVec.toNat_ofNat]; omega
  generalize (cMul * win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length)) >>> 52 = r9v at hsl hcx1 ⊢
  have b1 : r9v.toNat < g.kn.length := by rw [hkn]; omega
  have b2 : 2 * r9v.toNat + 1 < g.vn.length := by rw [hvn]; omega
  have b3 : 2 * r9v.toNat < g.vn.length := by omega
  have a1 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) 8 := X86WP.RdOK.of_wr (tab_wrok hTA 2097152 8 (by omega) (by omega))
  have m1 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) .W64 (g.kn.getD r9v.toNat 0#64) :=
    num_key_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← hS]; xent) b1
  xstep 2
  ·
    xcut (.tmiss g bi (((P1 ++ kName) ++ sN) ++ kType))
    · exact ⟨h0.same, hNO, ⟨hwT, hnl2, hdx2⟩, rfl, hcx1⟩
    · exact hm
  rename_i hkey
  clear a1 m1
  have hk1 : g.kn[slot 12 (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length))]? = some (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length)) := by
    rw [← hsl, List.getElem?_eq_getElem b1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b1, Option.getD_some] at hkey
    exact congrArg some hkey.symm
  have hk2 : g.vn[2 * slot 12 (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length))]? = some (g.vn.getD (2 * r9v.toNat) 0#32) := by
    rw [← hsl, List.getElem?_eq_getElem b3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b3, Option.getD_some]
  have hk3 : g.vn[2 * slot 12 (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length)) + 1]? = some (g.vn.getD (2 * r9v.toNat + 1) 0#32) := by
    rw [← hsl, List.getElem?_eq_getElem b2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b2, Option.getD_some]
  have hmn : g.mn.length = 4096 := hnum.lm
  have b4 : r9v.toNat < g.mn.length := by rw [hmn]; omega
  have hk4 : g.mn[slot 12 (win x.L (off x.ls j + (((P1 ++ kName) ++ sN) ++ kType).length))]? = some (g.mn.getD r9v.toNat 0#32) := by
    rw [← hsl, List.getElem?_eq_getElem b4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b4, Option.getD_some]
  obtain ⟨hGood, hCov⟩ := hnum.look hk1 hk2 hk3 hk4
  obtain ⟨d3, v3, hd8, hlenv, hNA, hv3, hval⟩ := hGood.at (by omega)
  clear hkey hk1 hk2 hk3 hk4
  have a3 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2129920#64) 4 := X86WP.RdOK.of_wr (tab_wrok hTA 2129920 4 (by omega) (by omega))
  have m3 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2129920#64) .W32 (g.vn.getD (2 * r9v.toNat) 0#32) :=
    num_val_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← hS]; xent) b3
  xstep 1
  clear a3 m3
  have hbig := h0.big
  have hbx : p.exprs.size < q.ids.xl := h0.bigx
  have hpos : 0 < p.exprs.size := by omega
  have hxl : (qSt q c0 t0).ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28 := h0.xlen
  have a4 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 4#64 + 3112960#64) 4 := X86WP.RdOK.of_wr (hTA.1.2.within (by rw [mk_num_at _ (by omega)]; omega))
  have m4 := lm_num_rd (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t)
    (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (idx := r9v) hS hmn (by omega)
  xstep 1
  clear a4 m4
  have a5 : X86WP.RdOK (s.regs.r8.toBitVec + s.regs.r9.toBitVec * 4#64 - 536868804#64) 4 := X86WP.RdOK.of_wr (lp_exmokp hXA h0.r8 hxl h0.r9 hpos (Nat.le_of_lt hbx))
  have m5 := lp_exmp (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t)
    (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) h0.r8 hxl h0.r9 hpos (Nat.le_of_lt hbx)
  xstep 1
  clear a5 m5
  have a6 : X86WP.WrOK (s.regs.r8.toBitVec + s.regs.r9.toBitVec * 4#64 - 536868800#64) 4 := lp_exmok hXA h0.r8 hxl h0.r9 hbx
  have m6 := lp_exm_wr (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t)
    (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) h0.r8 hxl h0.r9 hbx (g.mn.getD r9v.toNat 0#32 ||| q.ids.exm.getD (p.exprs.size - 1) 0#32)
  xstep 1
  clear a6 m6
  have a2 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) 4 := X86WP.RdOK.of_wr (tab_wrok hTA 2129924 4 (by omega) (by omega))
  have m2 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt (q.ahead p.exprs.size (g.mn.getD r9v.toNat 0#32 ||| q.ids.exm.getD (p.exprs.size - 1) 0#32)) c0 t0) g s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) .W32 (g.vn.getD (2 * r9v.toNat + 1) 0#32) :=
    num_len_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← hS]; xent) b2
  xstep 1
  clear a2 m2 hTA
  rw [hlenv, hval]
  xrun hk stops ["ps_lines__kl_type"]
  xcut (.type g bi (((P1 ++ kName) ++ sN) ++ kType) d3 v3 (g.mn.getD r9v.toNat 0#32 ||| q.ids.exm.getD (p.exprs.size - 1) 0#32))
  · refine ⟨(h0.ahead _).same, hNO, ⟨hwT, hnl2, hdx2⟩, hNA.pos, by omega, hNA, hv3, rfl, ?_, LpCov.left (by rw [hval] at hCov; exact hCov) _, LpCov.right (h0.cov_at (by omega)) _⟩
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · exact hm

end ConLecheX86.F2.Prove.F1.PsLines2
