import ConLecheX86.F2.Prove.F1.PsLines2Open
import ConLecheX86.F2.Prove.F1.PsLines2Sites
import ConLecheX86.Prove.F1.PsLinesIe
import ConLecheX86.Prove.F1.PsLinesApp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.Lines (enc)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The first six bytes `{"ie":` of line `j`. -/
theorem wK_lam {x : LsArgs V (withTab W)} {j : Nat} (hhead : (D x j).take 4 = lamHead)
    (hc0 : wordOfBytes Width.W16 (List.take 2 (List.drop (off x.ls j + 4) x.L)) = 14882#16)
    (ho : off x.ls j + 14 ≤ x.L.length) : Win (bytesU x.L) (off x.ls j) kLam0 := by
  have w0 : Win (bytesU x.L) (off x.ls j) (kLam0.take 4) := win_head hhead
  have w4 : Win (bytesU x.L) (off x.ls j + 4) (kLam0.drop 4) :=
    win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc0 (by decide)
  exact win_join kLam0 4 (by decide) w0 w4

inductive LCut where
  | head
  | ier
  | ierv
  | keys (g : Rd)

/-- The cut table of the lambda line `j`. -/
def lcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) : Cuts LCut where
  lab
    | .head => "ps_lines__lam"
    | .ier => "ps_lines__lam_ieread"
    | .ierv => "ps_lines__lam_ierd_val"
    | .keys _ => "ps_lines__lam_keys"
  pre
    | .head => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ (D x j).take 4 = lamHead
    | .ier => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kLam0
    | .ierv => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kLam0 ∧
        NumRes (fldA x j 6) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .keys g => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kLam0 ∧
        (∃ n, NumAt (x.L.drop (off x.ls j + 6)) n p.exprs.size ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 6 + n) ∧
          s.regs.r10.toBitVec = g.off.signExtend 64) ∧ LoopCnt x j q g
  mem
    | .keys g => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
    | _ => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .head => fun _ => 10
    | .ier => fun _ => 9
    | .ierv => fun _ => 8
    | .keys _ => fun _ => 7

set_option maxHeartbeats 4000000 in
theorem lr_head {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hcnt : LoopCnt x j q g) :
    (lcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .head := by
  xenter hk
  obtain ⟨hL, hj, hhead⟩ := hpre
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  obtain ⟨n, d1, d2, hn3, hn9, hoff, hie, hfn, hsound⟩ := hpred.sound
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have ho64 : off x.ls j + 64 ≤ x.L.length := by
    have := in_bytes hLA hj (Nat.zero_le _) (show 64 ≤ 64 by omega); omega
  have r4 := rd_cur2 (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) hLA hj 4 .W16
    (by decide) (adr hbx 4)
  have k4 := rdok_cur2 hLA hj hrL 4 2 (by decide) (adr hbx 4)
  have r6 := rd_cur2 (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) hLA hj 6 .W8
    (by decide) (adr hbx 6)
  have k6 := rdok_cur2 hLA hj hrL 6 1 (by decide) (adr hbx 6)
  have hA : s.regs.rbx.toBitVec + g.off.signExtend 64 + 6#64 = x.base + BitVec.ofNat 64 (off x.ls j + (6 + n - 8)) := by
    rw [hoff, sext_off hn3 hn9, hbx]
    have e1 : BitVec.ofNat 64 n - 8#64 + 6#64 = BitVec.ofNat 64 (6 + n - 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [BitVec.add_assoc, e1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have rw' := rd_cur2 (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) hLA hj (6 + n - 8) .W64
    (by simp only [Width.bytes]; omega) hA
  have kw := rdok_cur2 hLA hj hrL (6 + n - 8) 8 (by omega) hA
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem, hie, ie_cells8] at r4 r6 rw' ⊢
  xrun hk stops ["ps_lines__gen"]
  ·
    exact exit_end fun m hm => hgen g _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
      (by simpa only [LoopMem, hie, ie_cells8] using hm)
  ·
    rename_i hc0 _
    xcut .ier
    · exact ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, wK_lam hhead hc0 (by omega)⟩
    · simpa only [LoopMem, hie, ie_cells8] using hm
  ·
    rename_i hc0 _ _
    xcut .ier
    · exact ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, wK_lam hhead hc0 (by omega)⟩
    · simpa only [LoopMem, hie, ie_cells8] using hm
  ·
    rename_i hc0 hw hb
    have wK := wK_lam hhead hc0 (by omega)
    have hcol : x.L[off x.ls j + 6 - 1]'(by omega) = 0x3A#8 := win_byte (i := 5) wK (by decide) (by omega)
    have hd1 : x.L[off x.ls j + 6]'(by omega) = d1 := byte_of_w8 (by omega) hb
    have hhit := ((hsound x.L (off x.ls j + 6) (by omega) (by omega) hcol hd1).1 (by
      rw [show off x.ls j + 6 + n - 8 = off x.ls j + (6 + n - 8) by omega]; exact hw))
    xcut (.keys g)
    · refine ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, wK, ⟨n, hhit.numAt, ?_, rfl⟩, hcnt⟩
      show s.regs.rbx.toBitVec + g.off.signExtend 64 + 14#64 = _
      rw [show (14#64) = 6#64 + 8#64 from rfl, ← BitVec.add_assoc, hA, BitVec.add_assoc,
        show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
      congr 2; omega
    · simpa only [LoopMem, hie, ie_cells8] using hm

set_option maxHeartbeats 4000000 in
theorem lr_ier {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) :
    (lcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .ier := by
  obtain ⟨k', hk'⟩ := lam_ierd_at hk
  xenter hk
  obtain ⟨hL, hj, wK⟩ := hpre
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbx := hL.2.1
  have hLlt := hLA.2.2.2
  have h6 : 6 ≤ x.ls[j].length := win_prefix hLA hj (P := kLam0) (by decide) wK
  have hb := in_bytes hLA hj h6 (show 8 ≤ 64 by omega)
  have hinv : LineInv (fldA x j 6).L := lineInv_in hLA hj h6
  have hrA : X86WP.RdOK (fldA x j 6).p (fldA x j 6).L.length := ConLecheX86.Prove.F1.PsLines.rd_sub hrL (by omega) hLlt
  have H : ReadH (.of "lam_ierd") (fldA x j 6) (fun s => LoopRegs LG room dc x t j p q g s) (LoopMem dc x R ra t q g)
      ((lcuts LG room dc x R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) 9) :=
    { fr := fun s s' h hf => h.fr hf
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := lcuts LG room dc x R ra t j p q g) LCut.ierv rfl ⟨h, hj, wK, hN⟩ hm (show 8 < 9 by decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h hm)) }
  have hC := read_runs (.of "lam_ierd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  have hdi : s.regs.rbx.toBitVec + 6#64 = (fldA x j 6).p := by
    show s.regs.rbx.toBitVec + BitVec.ofNat 64 6 = x.base + BitVec.ofNat 64 (off x.ls j + 6)
    rw [hbx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  xstep 2
  refine read_head (rest := []) (.of "lam_ierd") (fldA x j 6) H hC
    (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hdi hinv hrA ?_
  intro s' hf hB hN
  xrun hk stops ["ps_lines__gen"]
  xcut .ierv
  · exact ⟨hB, hj, wK, hN⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

/-- The reader's state behind a line whose own id was read by its digits: nothing is known of the ids. -/
def gNone (g : Rd) : Rd := { g with fn := fnW 255#8 255#8, ie := ieW 255#8, off := 0#32 }

omit [XHost] in
theorem RdSt.none {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {p : PState} {m : IdImg} {g : Rd} (h : RdSt LG p m g) :
    RdSt LG p m (gNone g) := by
  unfold gNone; exact ⟨h.name, h.pnam, h.num, h.nam, h.lst, h.lim, h.bare⟩

theorem LoopCnt.none {x : LsArgs V (withTab W)} {j : Nat} {q : PImg V (withTab W)} {g : Rd} (h : LoopCnt x j q g) :
    LoopCnt x j q (gNone g) := by
  unfold gNone; exact h

/-- The digits' text as con-leche's number. -/
def NumTx (sX : List UInt8) (v : Nat) : Prop := (10 : UInt8) ∉ sX ∧ ConLeche.Json.NumberText sX (v : Int) ∧ sX.length ≤ 19

omit [XHost] in
/-- A number below `10 ^ 19` has at most 19 digits. -/
theorem NumAt.le19 {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) (hv : v < 10 ^ 19) : n ≤ 19 := by
  rcases h.lead with h1 | h1
  · omega
  · refine Nat.le_of_not_lt fun hn => ?_
    have h2 : 10 ^ 19 ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h2 h1) hv) (Nat.lt_irrefl _)

/-- Digits are a number of con-leche's grammar. -/
theorem NumAt.text {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) (hn : n ≤ L.length) (h19 : n ≤ 19) :
    NumTx (bytesU (L.take n)) v := by
  refine ⟨nlf_bytesU h.no_lf, ?_, by rw [bytesU_take_length hn]; exact h19⟩
  have hl : (L.take n).length = n := by rw [List.length_take]; omega
  have ht : (L.take n ++ [0x2C#8]).take n = L.take n := List.take_left' hl
  have h' : NumAt (L.take n ++ [0x2C#8]) n v := ⟨h.pos, by rw [ht]; exact h.bytes, h.lt, h.lead⟩
  have hg : (L.take n ++ [0x2C#8])[n]'(by simp; omega) = 0x2C#8 := by
    rw [List.getElem_append_right (by omega)]; simp [hl]
  have hr := h'.resolve (by simp; omega) (by rw [hg]; decide) (by rw [hg]; decide)
  have := nat_text (L := L.take n ++ [0x2C#8]) (n := n) (v := v) (by simp; omega) h'.no_lf hr
  rwa [ht] at this

/-- The line up to the closing quote of the binder info, from the head `{"ie":`, the id's text, the three loads of
`,"lam":{"binderInfo":"` and the binder info with its quote. -/
theorem lam_win {L : List (BitVec 8)} {o n1 : Nat} {bi : BinderInfoRec}
    (wK : Win (bytesU L) o kLam0) (hn1 : n1 ≤ (L.drop (o + 6)).length) (hb : o + (6 + n1) + 37 ≤ L.length)
    (hA : wordOfBytes .W64 (List.take 8 (List.drop (o + 6 + n1) L)) = 8879447468495610412#64)
    (hB : wordOfBytes .W64 (List.take 8 (List.drop (o + 6 + n1 + 6) L)) = 7306085894398835514#64)
    (hC : wordOfBytes .W64 (List.take 8 (List.drop (o + 6 + n1 + 14) L)) = 2466321607793985906#64)
    (wB : Win (bytesU L) (o + 6 + n1 + 22) (biText bi ++ [0x22])) :
    Win (bytesU L) o (lamPre (bytesU ((L.drop (o + 6)).take n1)) bi) := by
  have a : Win (bytesU L) (o + 6 + n1) (kLam1.take 8) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hA (by decide)
  have b : Win (bytesU L) (o + 6 + n1 + 6) ((kLam1.drop 6).take 8) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hB (by decide)
  have c : Win (bytesU L) (o + 6 + n1 + 14) (kLam1.drop 14) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hC (by decide)
  have ab : Win (bytesU L) (o + 6 + n1) (kLam1.take 14) := win_ovl_ie a b (i := 6) (by decide) (by omega) (by decide)
  have wL1 : Win (bytesU L) (o + 6 + n1) kLam1 := win_ovl_ie ab c (i := 14) (by decide) (by omega) (by decide)
  have wA := win_lend hn1
  have hlA := bytesU_take_length hn1
  have w1 := win_app' wK wA (by rw [show kLam0.length = 6 from rfl])
  have w2 := win_app' w1 wL1 (by rw [List.length_append, hlA, show kLam0.length = 6 from rfl]; omega)
  have w3 := win_app' w2 wB (by
    rw [List.length_append, List.length_append, hlA, show kLam0.length = 6 from rfl, show kLam1.length = 22 from rfl]; omega)
  simpa only [lamPre, List.append_assoc] using w3

/-- A run from `ps_lines__lam_body` with the line read up to the binder info's closing quote. -/
def LamBodyH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (sI : List UInt8) (bi : BinderInfoRec) (s : MachineData), LoopRegs LG room dc x t j p q g s →
    Win (bytesU x.L) (off x.ls j) (lamPre sI bi) → NumTx sI p.exprs.size → LoopCnt x j q g →
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (lamPre sI bi).length) → s.regs.r10.toBitVec = g.off.signExtend 64 →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__lam_body") s T

set_option maxHeartbeats 4000000 in
theorem lr_ierv {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hcnt : LoopCnt x j q g) :
    (lcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .ierv := by
  xenter hk
  obtain ⟨hL, hj, wK, n, v, hdx, hax, hv, hnl, hN⟩ := hpre
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  obtain ⟨n0, d1, d2, hn3, hn9, hoff, hie, hfn, -⟩ := hpred.sound
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hS := hsa.state
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  clear hsa
  have hne : (toW q).ids.ne = p.exprs.size := hsz
  simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16, PCells, IdCells, hne]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__gen"]
  · exact exit_end fun m hm => hgen g _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
      (by simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16, PCells, IdCells, hne]; rw [← h14, ← h15]; exact hm)
  · rename_i heq _ _
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q { g with ie := ieW 255#8, off := 0#32 } s.regs.rsp.toBitVec))
      (fun m hm => by simp only [LoopMem, rdCells_loc, hfn, fn_cells16, ie_cells8, PCells, IdCells, hne]; rw [← h14, ← h15]; xsep hm) ?_
    simp only [LoopMem, rdCells_loc, hfn, fn_cells16]
    xrun hk
    xcut (.keys (gNone g))
    · have hvv : v = p.exprs.size := by
        have h := congrArg BitVec.toNat (hax.symm.trans heq)
        simp only [BitVec.toNat_ofNat] at h
        have h1 : v < 10000000000000000000 := hv
        omega
      subst hvv
      refine ⟨⟨⟨hsp, hal, h14, h15, hdf, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩, rfl, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL,
        hrN, hstk, hdc, hst.none⟩, hbx, fun h => absurd rfl h, PredSt.reset _⟩, hj, wK, ⟨n, hN, ?_, rfl⟩, LoopCnt.none hcnt⟩
      show s.regs.rdx.toBitVec = _
      rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · simp only [gNone, LoopMem, rdCells_loc, fn_none]; xsep hm

set_option maxHeartbeats 4000000 in
/-- `,"lam":{"binderInfo":"` and the binder info with its closing quote. -/
theorem lr_keys {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hbody : LamBodyH LG room dc x R ra t j p q T) :
    (lcuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.keys g) := by
  xenter hk
  obtain ⟨hL, hj, wK, ⟨n1, hN, hdx, h10⟩, hcnt⟩ := hpre
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have h6le : 6 ≤ x.ls[j].length := win_prefix hLA hj (P := kLam0) (by decide) wK
  have hn1 : n1 ≤ (x.L.drop (off x.ls j + 6)).length := by
    have h := congrArg List.length hN.bytes
    rw [ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN_length, bytesU_length, List.length_take] at h; omega
  have hJ1 := nat_in_line hLA hj (J := 6) h6le hn1 hN.no_lf
  have hb1 := in_bytes hLA hj hJ1 (show 37 ≤ 64 by omega)
  have hlA := bytesU_take_length hn1
  have hQ : ∀ c : Nat, s.regs.rdx.toBitVec + BitVec.ofNat 64 c = x.base + BitVec.ofNat 64 (off x.ls j + 6 + n1 + c) := by
    intro c; rw [hdx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hR : ∀ (bi : BinderInfoRec) (c : Nat), c = (biText bi).length + 23 → s.regs.rdx.toBitVec + BitVec.ofNat 64 c =
      x.base + BitVec.ofNat 64 (off x.ls j + (lamPre (bytesU ((x.L.drop (off x.ls j + 6)).take n1)) bi).length) := by
    intro bi c hc
    rw [lamPre_length_ie, hlA, hQ]; congr 2; omega
  have r0 := rd_at (Q := LoopMem dc x R ra t q g s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
    (off x.ls j + 6 + n1) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx
  have k0 : X86WP.RdOK s.regs.rdx.toBitVec 8 := rd_at_off hrL (o := off x.ls j + 6 + n1) (by omega) hLlt hdx
  have mk : ∀ (c : Nat) (w : Width), c + w.bytes ≤ 37 →
      X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + BitVec.ofNat 64 c) w
        (wordOfBytes w ((x.L.drop (off x.ls j + 6 + n1 + c)).take w.bytes)) ∧
      X86WP.RdOK (s.regs.rdx.toBitVec + BitVec.ofNat 64 c) w.bytes := fun c w hc =>
    ⟨rd_at (off x.ls j + 6 + n1 + c) w (by simp only [LoopMem]; xent) (by omega) (hQ c),
      rd_at_off hrL (o := off x.ls j + 6 + n1 + c) (by omega) hLlt (hQ c)⟩
  have ⟨r6, k6⟩ := mk 6 .W64 (by decide)
  have ⟨r14, k14⟩ := mk 14 .W64 (by decide)
  have ⟨r22, k22⟩ := mk 22 .W64 (by decide)
  have ⟨r30b, k30b⟩ := mk 30 .W8 (by decide)
  have ⟨r30, k30⟩ := mk 30 .W32 (by decide)
  have ⟨r34b, k34b⟩ := mk 34 .W8 (by decide)
  have ⟨r33, k33⟩ := mk 33 .W32 (by decide)
  clear mk
  have hsz := hok.1.ex.size
  have hszl := hok.1.ex.le
  have hszc := hok.1.cap
  have hT := hN.text hn1 (hN.le19 (Nat.lt_of_le_of_lt (by omega : p.exprs.size ≤ 2 ^ 32) (by decide)))
  xrun hk stops ["ps_lines__gen", "ps_lines__lam_body"]
  all_goals first
    | (exact exit_end fun m hm => hgen g _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hm)
    | skip
  ·
    rename_i hA hB hC hD
    have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .default ++ [0x22]) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    exact exit_end fun m hm => hbody g _ .default _
      (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
      (lam_win wK hn1 hb1 hA hB hC wB) hT hcnt (hR .default 30 rfl) h10 hm
  ·
    rename_i hA hB hC _ hD hE
    have e1 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .implicit) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    have e2 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 30) [0x22] :=
      win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hE (by decide)
    have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .implicit ++ [0x22]) :=
      win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
    exact exit_end fun m hm => hbody g _ .implicit _
      (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
      (lam_win wK hn1 hb1 hA hB hC wB) hT hcnt (hR .implicit 31 rfl) h10 hm
  ·
    rename_i hA hB hC _ _ hD hE hF
    have e1 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) ((biText .instImplicit).take 8) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    have e2 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 30) ((biText .instImplicit).drop 8) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hE (by decide)
    have e3 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 34) [0x22] :=
      win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hF (by decide)
    have e12 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .instImplicit) :=
      win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
    have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .instImplicit ++ [0x22]) :=
      win_ovl_ie e12 e3 (i := 12) (by decide) (by omega) (by decide)
    exact exit_end fun m hm => hbody g _ .instImplicit _
      (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
      (lam_win wK hn1 hb1 hA hB hC wB) hT hcnt (hR .instImplicit 35 rfl) h10 hm
  ·
    rename_i hA hB hC _ _ _ hD hE hF
    have e1 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) ((biText .strictImplicit).take 8) :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
    have e2 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 30) (((biText .strictImplicit).drop 8).take 4) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hE (by decide)
    have e3 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 33) ((biText .strictImplicit).drop 11 ++ [0x22]) :=
      win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hF (by decide)
    have e12 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) ((biText .strictImplicit).take 12) :=
      win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
    have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .strictImplicit ++ [0x22]) :=
      win_ovl_ie e12 e3 (i := 11) (by decide) (by omega) (by decide)
    exact exit_end fun m hm => hbody g _ .strictImplicit _
      (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
      (lam_win wK hn1 hb1 hA hB hC wB) hT hcnt (hR .strictImplicit 37 rfl) h10 hm

/-- **From `ps_lines__lam` every run reaches `T`**, if the runs from the general reader and from the body's field do. -/
theorem lamHead_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hbody : LamBodyH LG room dc x R ra t j p q T) (hcnt : LoopCnt x j q g) {s : MachineData} (hL : LoopRegs LG room dc x t j p q g s) (hj : j < x.ls.length)
    (hh : (D x j).take 4 = lamHead) (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__lam") s T := by
  have hR : ∀ i, (lcuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .head => lr_head hk LG room dc x R ra t j p q g hgen hcnt
    | .ier => lr_ier hk LG room dc x R ra t j p q g hgen
    | .ierv => lr_ierv hk LG room dc x R ra t j p q g hgen hcnt
    | .keys g' => lr_keys hk LG room dc x R ra t j p q g g' hgen hbody
  exact runs_trans ((lcuts LG room dc x R ra t j p q g).runs_label hR .head rfl ⟨hL, hj, hh⟩ hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2
