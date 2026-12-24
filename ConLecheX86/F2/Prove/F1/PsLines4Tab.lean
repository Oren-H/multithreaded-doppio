import ConLecheX86.F2.Prove.F1.PsLines3Mask
import ConLecheX86.F2.Prove.F1.PsLines2MaskLoop
import ConLecheX86.F2.Prove.F1.PsLines4Arg
import ConLecheX86.F2.Prove.F1.PsLines2TabMem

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
open ConLeche.Frontend (ExprRec)

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
/-- The argument asked in the table of number texts. -/
theorem z_tab {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.tab j p q g c0 t0) := by
  xenter hk
  have h0 := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, hst⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hEx := acc_ex hacc
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by decide) (Nat.le_refl 9)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by lia)
  have h14l : kApp0.length = 14 := rfl
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + a) wd
      (by simp only [LoopMem]; xent) (by lia) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by lia) hLA.2.2.2 ha
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hmn := hst.num.lm
  have hkn := hst.num.lk
  have hvn := hst.num.lv
  have hs := slot12 (win x.L (off x.ls j + 14))
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + 14))
  have hA : s.regs.rbx.toBitVec + 14#64 = lpAt x j 14 := (lpAt_add h0.rbx).trans (lpAt_eq (by lia))
  have rA := rd 14 .W64 _ hA (by simp only [Width.bytes]; lia)
  have kA := rk 14 8 _ hA (by lia)
  have hnum := hst.num
  clear hacc hst hEx hLP
  xstep 5
  clear rA kA
  have hs' := hs
  change ((11400714819323198485#64 * win x.L (off x.ls j + 14)) >>> 52).toNat = _ at hs'
  generalize hr9 : (11400714819323198485#64 * win x.L (off x.ls j + 14)) >>> 52 = r9v at hs' ⊢
  have b1 : r9v.toNat < g.kn.length := by rw [hkn]; lia
  have b2 : 2 * r9v.toNat + 1 < g.vn.length := by rw [hvn]; lia
  have b3 : 2 * r9v.toNat < g.vn.length := by lia
  clear hs
  have a1 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) 8 := X86WP.RdOK.of_wr (tab_wrok hTA 2097152 8 (by lia) (by lia))
  have m1 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + r9v * 8#64 + 2097152#64) .W64 (g.kn.getD r9v.toNat 0#64) :=
    num_key_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b1
  xstep 2
  ·
    xcut (.digs j p q g c0 t0)
    · exact ⟨h0.same, rfl, hr9.symm⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hkey
  clear a1 m1
  have hk1 : g.kn[slot 12 (win x.L (off x.ls j + 14))]? = some (win x.L (off x.ls j + 14)) := by
    rw [← hs', List.getElem?_eq_getElem b1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b1, Option.getD_some] at hkey
    exact congrArg some hkey.symm
  have hk2 : g.vn[2 * slot 12 (win x.L (off x.ls j + 14))]? = some (g.vn.getD (2 * r9v.toNat) 0#32) := by
    rw [← hs', List.getElem?_eq_getElem b3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b3, Option.getD_some]
  have hk3 : g.vn[2 * slot 12 (win x.L (off x.ls j + 14)) + 1]? = some (g.vn.getD (2 * r9v.toNat + 1) 0#32) := by
    rw [← hs', List.getElem?_eq_getElem b2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b2, Option.getD_some]
  have hle2 : 8 ≤ (List.drop (off x.ls j + 14) x.L).length := by rw [List.length_drop]; lia
  have b4 : r9v.toNat < g.mn.length := by rw [hmn]; lia
  have hk4 : g.mn[slot 12 (win x.L (off x.ls j + 14))]? = some (g.mn.getD r9v.toNat 0#32) := by
    rw [← hs', List.getElem?_eq_getElem b4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b4, Option.getD_some]
  obtain ⟨hgood, hcov⟩ := hnum.look hk1 hk2 hk3 hk4
  obtain ⟨d, i, hd8, hlenv, hNA, hi, hval⟩ := hgood.at (by lia)
  clear hkey hk1
  have a2 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) 4 := X86WP.RdOK.of_wr (tab_wrok hTA 2129924 4 (by lia) (by lia))
  have m2 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + r9v * 8#64 + 2129924#64) .W32 (g.vn.getD (2 * r9v.toNat + 1) 0#32) :=
    num_len_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b2
  xstep 1
  clear a2 m2
  have a3 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 8#64 + 2129920#64) 4 := X86WP.RdOK.of_wr (tab_wrok hTA 2129920 4 (by lia) (by lia))
  have m3 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + r9v * 8#64 + 2129920#64) .W32 (g.vn.getD (2 * r9v.toNat) 0#32) :=
    num_val_rd rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; rw [← h14]; xent) b3
  xstep 1
  clear a3 m3
  have a4 : X86WP.RdOK (s.regs.r14.toBitVec + r9v * 4#64 + 3112960#64) 4 :=
    X86WP.RdOK.of_wr (hTA.1.2.within (by rw [mk_num_at s.regs.r14.toBitVec (idx := r9v) (by lia)]; lia))
  have m4 := lm_num_rd (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) (idx := r9v) (congrArg _ h14) hmn (by lia)
  xstep 1
  clear a4 m4 hTA
  clear hk4
  generalize g.mn.getD r9v.toNat 0#32 = mk at hcov ⊢
  generalize g.vn.getD (2 * r9v.toNat) 0#32 = va at hk2 hval hcov ⊢
  generalize g.vn.getD (2 * r9v.toNat + 1) 0#32 = le at hk3 hlenv ⊢
  subst hlenv hval
  have hcv : LpCov p q mk i := hcov
  clear hk2 hk3
  have e : BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  xrun hk
  xcut (.tabin j p q g c0 t0 d i)
  · exact ⟨h0.same, hd8, hNA, hi, e, rfl, _, rfl, hcv⟩
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
theorem z_tabin {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 d i : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.tabin j p q g c0 t0 d i) := by
  xenter hk
  obtain ⟨h0, hd8, hNA, hi, hdx, hsi, kk, hrcx, hcv⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, hst⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hEx := acc_ex hacc
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by decide) (Nat.le_refl 9)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by lia)
  have h14l : kApp0.length = 14 := rfl
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + a) wd
      (by simp only [LoopMem]; xent) (by lia) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by lia) hLA.2.2.2 ha
  clear hst
  have hDL : (x.L.drop (off x.ls j + 14)).length = x.L.length - (off x.ls j + 14) := List.length_drop
  have hdp := hNA.pos
  have hDl : d ≤ (x.L.drop (off x.ls j + 14)).length := by lia
  have hsA := hNA.text hDl (by lia)
  have hlA := bytesU_take_length hDl
  have hwP : Win (bytesU x.L) (off x.ls j) (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take d)) := win_app' h0.win (win_lend hDl) rfl
  have hPl : (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take d)).length = 14 + d := by rw [List.length_append, hlA, h14l]
  have hArg : ArgOK (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take d)) i := ⟨_, rfl, hsA⟩
  have hB : s.regs.rbx.toBitVec + s.regs.rdx.toBitVec + 14#64 = lpAt x j (14 + d) := by
    rw [hdx]
    exact (lpAt_add (c := 14) (lpAt_add h0.rbx)).trans (lpAt_eq (by lia))
  xstep 2
  generalize s.regs.rbx.toBitVec + s.regs.rdx.toBitVec + 14#64 = rdx at hB ⊢
  have r3 := rd (14 + d) .W64 _ hB (by simp only [Width.bytes]; lia)
  have k3 := rk (14 + d) 8 _ hB (by lia)
  have mF := (lpv_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := w) (v := v) (S := s.regs.r14.toBitVec) (congrArg _ h14)).fn
  xstep 3
  · xcut (.fnum2 j p q g c0 t0 (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take d)) i)
    · exact ⟨h0.same, ⟨hArg, hwP, hi, hsi, by rw [hPl]; exact hB⟩, kk, hrcx, hcv⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  clear r3 k3 mF
  have hc3' : win x.L (off x.ls j + (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take d)).length) = g.fn := by rw [hPl]; exact hc3
  clear hc3
  have hC2 : rdx + s.regs.r10.toBitVec + 6#64 = lpAt x j (14 + d + 7) :=
    (lpAt_r10 (c := 6) hB h10 (by lia)).trans (lpAt_eq (by lia))
  have r2 := rd (14 + d + 7) .W64 _ hC2 (by simp only [Width.bytes]; lia)
  have k2 := rk (14 + d + 7) 8 _ hC2 (by lia)
  xstep 2
  · xcut (.fnum2 j p q g c0 t0 (kApp0 ++ bytesU ((x.L.drop (off x.ls j + 14)).take d)) i)
    · exact ⟨h0.same, ⟨hArg, hwP, hi, hsi, by rw [hPl]; exact hB⟩, kk, hrcx, hcv⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc2
  clear r2 k2
  obtain ⟨⟨P', hF, hwF, hlF⟩, hl1, hl2⟩ := h0.fn_last9 hArg hwP (in_bytes hLA h0.lt (win_prefix hLA h0.lt hArg.nlf hwP) (show 64 ≤ 64 by lia)) hc3' (by
    rw [hPl, show off x.ls j + (14 + d) + 6 + 9 - 8 = off x.ls j + (14 + d + 7) by lia]; exact hc2)
  xstep 1
  xcut (.prev j p q g c0 t0 P' i)
  · refine ⟨h0.same, ⟨hF, hwF, hi, hsi, ?_⟩, kk, hrcx, hcv⟩
    rw [hlF, hPl]
    exact (lpAt_add hB).trans (lpAt_eq (by lia))
  · exact hm
  · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2
