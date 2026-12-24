import ConLecheX86.F2.Prove.F1.PsLines2MaskLn
import ConLecheX86.F2.Prove.F1.PsLines2Fld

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
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (entry_n)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost] [NoteOut]

inductive LFCut where
  | body (P : List UInt8) (bi : BinderInfoRec)
  | bread (P : List UInt8) (bi : BinderInfoRec)
  | brdv (P : List UInt8) (bi : BinderInfoRec)
  | name (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) (km : BitVec 32)
  | nmz (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) (km : BitVec 32)
  | nmv (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) (km : BitVec 32)

/-- The cut table of the two fields. -/
def lfcuts (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    Cuts LFCut where
  lab
    | .body .. => "ps_lines__lam_body"
    | .bread .. => "ps_lines__lam_bread"
    | .brdv .. => "ps_lines__lam_brd_val"
    | .name .. => "ps_lines__lam_name"
    | .nmz .. => "ps_lines__lam_nm_zero"
    | .nmv .. => "ps_lines__lam_nm_val"
  pre
    | .body P bi => fun s => Ln LG room dc x t j p q g P s tk ∧ Hd P bi ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)
    | .bread P bi => fun s => Ln LG room dc x t j p q g (P ++ kBody.drop 1) s tk ∧ Hd P bi ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)
    | .brdv P bi => fun s => Ln LG room dc x t j p q g (P ++ kBody.drop 1) s tk ∧ Hd P bi ∧
        NumRes (fldA x j (P ++ kBody.drop 1).length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .name P bi v1 km => fun s => Ln LG room dc x t j p q { g with macc := km } P s tk ∧ BodyOK Hd P bi v1 ∧ v1 < p.exprs.size ∧ MCov q.ids p.st km (exAt q.ids v1).toNat ∧
        s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)
    | .nmz P bi v1 km => fun s => Ln LG room dc x t j p q { g with macc := km } (P ++ kName) s tk ∧ BodyOK Hd P bi v1 ∧ v1 < p.exprs.size ∧ MCov q.ids p.st km (exAt q.ids v1).toNat ∧
        s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧ ConLecheX86.Hand.Prove.F1.PsLinesCopy.ZeroP (fldA x j (P ++ kName).length) s
    | .nmv P bi v1 km => fun s => Ln LG room dc x t j p q { g with macc := km } (P ++ kName) s tk ∧ BodyOK Hd P bi v1 ∧ v1 < p.exprs.size ∧ MCov q.ids p.st km (exAt q.ids v1).toNat ∧
        s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧ s.regs.rdi.toBitVec = (fldA x j (P ++ kName).length).p ∧
        ∃ n v, n < 8 ∧ NumAt (fldA x j (P ++ kName).length).L n v ∧ (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 8 * n
  mem
    | .name _ _ _ km | .nmz _ _ _ km | .nmv _ _ _ km => fun s => Satisfies (LoopMem dc x R ra t q { g with macc := km } s.regs.rsp.toBitVec)
    | _ => fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .body .. => fun _ => 6
    | .bread .. => fun _ => 5
    | .brdv .. => fun _ => 4
    | .name .. => fun _ => 3
    | .nmz .. => fun _ => 2
    | .nmv .. => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem lf_body {k : Nat} (hk : XInfixAt code k) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (bi : BinderInfoRec) :
    (lfcuts Hd LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.body P bi) := by
  xenter hk
  obtain ⟨hF, hH, hdx⟩ := hpre
  have hpred := hF.regs.2.2.2
  have h11 := hF.regs.2.2.1
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hxl := xlen2 hio
  have h14b : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.state
  have hXA := acc_xm hacc
  clear hacc hok
  obtain ⟨n, d1, d2, hn3, hn9, hoff, hie, hfn, hsound⟩ := hpred.sound
  have h10 := hF.r10
  have hrm := hF.inb (c := 64) (by omega)
  have hPl : (P ++ kBody.drop 1).length = P.length + 8 := by rw [List.length_append]; rfl
  have r0 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  have hA : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 8#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + n) := by
    rw [h10, hoff, sext_off hn3 hn9, hdx]
    have e1 : BitVec.ofNat 64 n - 8#64 + 8#64 = BitVec.ofNat 64 n := BitVec.sub_add_cancel _ _
    rw [BitVec.add_assoc, e1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have r1 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec n .W64 (by simp only [Width.bytes]; omega) hA
  have k1 := hF.rdok n 8 (by omega) hA
  have hB : s.regs.rdx.toBitVec + 8#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + 8) := by
    rw [hdx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have r2 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 8 .W8 (by decide) hB
  have k2 := hF.rdok 8 1 (by decide) hB
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have wB : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + P.length + 0) x.L)) = 4189044075680375340#64 →
      Win (bytesU x.L) (off x.ls j + P.length) (kBody.drop 1) := fun h =>
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl h (by decide)
  simp only [LoopMem, hie, ie_cells8] at r0 r1 r2 ⊢
  xrun hk stops ["ps_lines__gen"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs (by simpa only [LoopMem, hie, ie_cells8] using hm)
  · rename_i hc _
    xcut (.bread P bi)
    · exact ⟨(hF.app (wB hc) (by decide)).same, hH, hdx⟩
    · simpa only [LoopMem, hie, ie_cells8] using hm
  · rename_i hc _ _
    xcut (.bread P bi)
    · exact ⟨(hF.app (wB hc) (by decide)).same, hH, hdx⟩
    · simpa only [LoopMem, hie, ie_cells8] using hm
  ·
    rename_i hc hw hb
    have hF1 := hF.app (wB hc) (by decide)
    have ho : off x.ls j + (P ++ kBody.drop 1).length = off x.ls j + P.length + 8 := by rw [hPl]; omega
    have hcol : x.L[off x.ls j + P.length + 8 - 1]'(by omega) = 0x3A#8 := win_byte (i := 7) (wB hc) (by decide) (by omega)
    have hd1 : x.L[off x.ls j + P.length + 8]'(by omega) = d1 := byte_of_w8 (by omega) hb
    have hhit := (hsound x.L (off x.ls j + P.length + 8) (by omega) (by omega) hcol hd1).2 (by
      rw [show off x.ls j + P.length + 8 + n - 8 = off x.ls j + P.length + n by omega]; exact hw)
    have hN := hhit.2.numAt
    have hne : s.regs.r12.toBitVec ≠ 0#64 := by
      have h := hN.win_ne (by omega) (by omega)
      rw [show off x.ls j + P.length + 8 + n - 8 = off x.ls j + P.length + n by omega] at h
      intro e; exact h (hw.trans e)
    obtain ⟨hpos, he11⟩ := h11 hne
    obtain ⟨sB, hl, hT, hF2⟩ := hF1.num (n := n) (v := p.exprs.size - 1) (by rw [ho]; exact hN) (by omega)
    have hv1 : p.exprs.size - 1 < p.exprs.size := by omega
    have hne : q.ids.ne = p.exprs.size := hsz
    have hnt : (BitVec.ofNat 64 q.ids.ne).toNat = q.ids.ne := by rw [BitVec.toNat_ofNat]; omega
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (fun m hm => by simpa only [LoopMem, hie, ie_cells8] using hm) ?_
    refine wpS_get (lm_ne_rd (S := s.regs.r14.toBitVec) h14b) fun hn => ?_
    have hno := ne_ok (S := s.regs.r14.toBitVec) hS
    xstep 1
    clear hn hno
    refine wpS_get (lm_xl_rd (S := s.regs.r14.toBitVec) h14b) fun hx => ?_
    have hxa := xl_ok (S := s.regs.r14.toBitVec) hS
    xstep 1
    clear hx hxa
    refine wpS_jae_out (l' := "ps_lines__xmask5") rfl (maskPrev q.ids) (fun h' h => ?_) (fun h' hlt => ?_) ?_
    · have h28 : q.ids.xl ≤ q.ids.ne := ult_ge hnt hxl.2 h
      rw [maskPrev_ge h28] at h'
      obtain ⟨_, hn⟩ := NoteOut.here
      xrun hn stops ["ps_lines__xmask5"]
      exact h'
    · have h28 : q.ids.ne < q.ids.xl := ult_lt hnt hxl.2 hlt
      rw [maskPrev_lt h28] at h'
      have hxo := X86WP.RdOK.of_wr (xm_prev_ok (idx := BitVec.ofNat 64 q.ids.ne) hXA hxl.2 (by omega) (by omega))
      have hxr := lm_xm_prev (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) (idx := BitVec.ofNat 64 q.ids.ne) hxl (by omega) (by omega)
      rw [hnt] at hxr
      have hbo := exb_ok (S := s.regs.r14.toBitVec) hS
      refine wpS_get (lm_exb_rd (S := s.regs.r14.toBitVec) h14b) fun hbr => ?_
      xstep 1
      clear hbr hbo
      refine wpS_get hxr fun hxr1 => ?_
      xrun hk stops ["ps_lines__xmask5"]
      exact h'
    · have hpv : MCov q.ids p.st (maskPrev q.ids) (exAt q.ids (p.exprs.size - 1)).toNat := mcov_prev hio (by omega)
      have hmw := macc_ok (S := s.regs.r14.toBitVec) hS
      have a5 := X86WP.RdOK.of_wr hmw
      have m5 := lm_acc_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) h14b
      have m6 := lm_acc_wr (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) h14b (g.macc ||| maskPrev q.ids)
      xrun hk
      xcut (.name (P ++ kBody.drop 1 ++ sB) bi (p.exprs.size - 1) (g.macc ||| maskPrev q.ids))
      · refine ⟨(hF2.setAcc _).same, ⟨P, sB, hH, rfl, hT⟩, hv1, hpv.right _, ?_, ?_⟩
        · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = _
          rw [he11]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
        · show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 16#64 = _
          rw [show (16#64) = 8#64 + 8#64 from rfl, ← BitVec.add_assoc, hA, BitVec.add_assoc,
            show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
          congr 2; rw [List.length_append, hPl, hl]; omega
      · exact hm

set_option maxHeartbeats 4000000 in
theorem lf_bread {k : Nat} (hk : XInfixAt code k) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (bi : BinderInfoRec) :
    (lfcuts Hd LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.bread P bi) := by
  obtain ⟨k', hk'⟩ := lam_brd_at hk
  xenter hk
  obtain ⟨hF, hH, hdx⟩ := hpre
  have hPl : (P ++ kBody.drop 1).length = P.length + 8 := by rw [List.length_append]; rfl
  have H : ReadH (.of "lam_brd") (fldA x j (P ++ kBody.drop 1).length) (fun s => Ln LG room dc x t j p q g (P ++ kBody.drop 1) s tk) (LoopMem dc x R ra t q g)
      ((lfcuts Hd LG room dc x tk R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) 5) :=
    { fr := fun s s' h hf => h.fr hf
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := lfcuts Hd LG room dc x tk R ra t j p q g) (.brdv P bi) rfl ⟨h, hH, hN⟩ hm (show 4 < 5 by decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.regs hm)) }
  have hC := read_runs (.of "lam_brd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  have hdi : s.regs.rdx.toBitVec + 8#64 = (fldA x j (P ++ kBody.drop 1).length).p := by
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 8 = x.base + BitVec.ofNat 64 (off x.ls j + _)
    rw [hdx, hPl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  xstep 2
  refine read_head (rest := []) (.of "lam_brd") _ H hC hF.same hdi hF.fld.1 hF.fld.2 ?_
  intro s' hf hB hN
  xrun hk stops ["ps_lines__gen"]
  xcut (.brdv P bi)
  · exact ⟨hB.same, hH, hN⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

set_option maxHeartbeats 4000000 in
theorem lf_brdv {k : Nat} (hk : XInfixAt code k) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (bi : BinderInfoRec) :
    (lfcuts Hd LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.brdv P bi) := by
  xenter hk
  obtain ⟨hF, hH, n, v, hdx, hax, hv, hnl, hN⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hS := hsa.state
  have hEx := acc_ex hacc
  have hXA := acc_xm hacc
  have h14b : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  have hxl := xlen2 hio
  clear hsa hacc
  have hids : (toW q).ids = q.ids := rfl
  simp only [LoopMem, PCells, IdCells, hids, hsz]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__gen"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs
      (by simp only [LoopMem, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
  · rename_i hlt
    have hv' : v < p.exprs.size := by
      simp only [hax, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      have h1 : v < 10000000000000000000 := hv
      omega
    have hrt : s.regs.rax.toBitVec.toNat = v := by rw [hax, BitVec.toNat_ofNat]; omega
    obtain ⟨sB, hl, hT, hF2⟩ := hF.num (n := n) (v := v) hN (hN.le19 hv)
    have hsi' : BitVec.setWidth 64 (q.ids.ex.cells.getD (BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4) 0#32) = (exAt q.ids v).setWidth 64 := by
      rw [show BitVec.toNat (s.regs.rax.toBitVec * 4#64) / 4 = v by
        rw [BitVec.toNat_mul, hrt, BitVec.toNat_ofNat]; omega]
    refine wpS_get (xl_rd (S := s.regs.r14.toBitVec) (by xent)) fun rx => ?_
    xstep 2
    clear rx
    rw [hsi']
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec))
      (fun m hm => by simp only [LoopMem, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; exact hm) ?_
    refine wpS_jae_out (l' := "ps_lines__xmask9") rfl (maskAt q.ids v) (fun h' h => ?_) (fun h' hlt => ?_) ?_
    · have h28 : q.ids.xl ≤ v := ult_ge hrt hxl.2 h
      rw [maskAt_ge hio h28] at h'
      obtain ⟨_, hn⟩ := NoteOut.here
      xrun hn stops ["ps_lines__xmask9"]
      exact h'
    · have h28 : v < q.ids.xl := ult_lt hrt hxl.2 hlt
      rw [maskAt_lt hio h28] at h'
      have hxo := X86WP.RdOK.of_wr (xm_ok (idx := s.regs.rax.toBitVec) hXA hxl.2 (by omega))
      have hxr := lm_xm_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) (idx := s.regs.rax.toBitVec) hxl (by omega)
      rw [hrt] at hxr
      xrun hk stops ["ps_lines__xmask9"]
      exact h'
    · have hpv : MCov q.ids p.st (maskAt q.ids v) (exAt q.ids v).toNat := mcov_at hio hv'
      have hmw := macc_ok (S := s.regs.r14.toBitVec) hS
      have a5 := X86WP.RdOK.of_wr hmw
      have m5 := lm_acc_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) h14b
      have m6 := lm_acc_wr (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) (S := s.regs.r14.toBitVec) h14b (g.macc ||| maskAt q.ids v)
      xrun hk
      xcut (.name (P ++ kBody.drop 1 ++ sB) bi v (g.macc ||| maskAt q.ids v))
      · refine ⟨(hF2.setAcc _).same, ⟨P, sB, hH, rfl, hT⟩, hv', hpv.right _, rfl, ?_⟩
        show s.regs.rdx.toBitVec = _
        rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        congr 2; rw [List.length_append (bs := sB), hl]; omega
      · exact hm

set_option maxHeartbeats 4000000 in
theorem lf_name {k : Nat} (hk : XInfixAt code k) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (bi : BinderInfoRec)
    (v1 : Nat) (km : BitVec 32) :
    (lfcuts Hd LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.name P bi v1 km) := by
  xenter hk
  obtain ⟨hF, hB, hv1, hkc, hsi, hdx⟩ := hpre
  have r0 := hF.rd (R := R) (ra := ra) (g' := { g with macc := km }) s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  have hB8 : s.regs.rdx.toBitVec + 8#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + 8) := by
    rw [hdx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hrm := hF.inb (c := 64) (by omega)
  xstep 4
  · exact exit_end fun m hm => hgen _ _ (hF.same).regs hm
  rename_i hc
  have wB : Win (bytesU x.L) (off x.ls j + P.length) kName := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc (by decide)
  have hF1 := hF.app wB (by decide)
  have hPl : (P ++ kName).length = P.length + 8 := by rw [List.length_append]; rfl
  have r1 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q { g with macc := km } s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + 8#64) .W64
      (wordOfBytes .W64 ((fldA x j (P ++ kName).length).L.take 8)) :=
    hF1.rd (R := R) (ra := ra) (g' := { g with macc := km }) s.regs.rsp.toBitVec 0 .W64 (by decide) (hB8.trans (by rw [hPl]; congr 2))
  have k1 := hF1.rdok 0 8 (by decide) (hB8.trans (by rw [hPl]; congr 2))
  obtain ⟨hinv, hrA⟩ := hF1.fld
  have h8 : 8 ≤ (fldA x j (P ++ kName).length).L.length := by
    simp only [fldA, List.length_drop, hPl]; omega
  xstep 9
  rw [show wordOfBytes Width.W64 (List.take 8 (fldA x j (P ++ kName).length).L) ^^^ 3472328296227680304#64 =
    xw (fldA x j (P ++ kName).length).L from rfl, ← mk.eq_1]
  have hdi : s.regs.rdx.toBitVec + 8#64 = (fldA x j (P ++ kName).length).p := by
    rw [hB8]; simp only [fldA]; rw [hPl]; congr 2
  xstep 7
  ·
    exact exit_end fun m hm => hgen _ _ (hF.same).regs hm
  ·
    exact exit_end fun m hm => hgen _ _ (hF.same).regs hm
  ·
    rename_i hm0 _ _ h7 _ hz0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd'
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    xcut (.nmz P bi v1 km)
    · exact ⟨hF1.same, hB, hv1, hkc, hsi, hdi, hinv, hrA, h8, (low8_eq_zero_iff h8).1 hz0, n, hn, hn1, hd, hnd', zero32 hp hn⟩
    · exact hm
  ·
    rename_i hm0 _ _ h7 _ hz0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    have hp := pos_bswap_mk h8 hn hd hnd'
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [(pos_zero hp).2 h] at h7; exact absurd h7 (by decide)
      · exact h
    have h0 : (fldA x j (P ++ kName).length).L[0]'(by omega) ≠ 0x30#8 := by
      intro h
      rw [(low8_eq_zero_iff h8).2 h] at hz0
      exact absurd hz0 (by decide)
    xrun hk stops ["ps_lines__gen"]
    xcut (.nmv P bi v1 km)
    · exact ⟨hF1.same, hB, hv1, hkc, hsi, hdi, n, _, hn, NumAt.of_digits hn1 (by omega) hd hnd' (Or.inl h0), by
        have h := zero32 hp hn
        rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at h
        exact h⟩
    · exact hm
  ·
    rename_i hm0
    obtain ⟨n, hn, hd, hnd', -⟩ := entry_n h8 hm0
    exact bswap_mk_ne h8 hn hd hnd'

set_option maxHeartbeats 4000000 in
theorem lf_nmz {k : Nat} (hk : XInfixAt code k) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (P : List UInt8) (bi : BinderInfoRec)
    (v1 : Nat) (km : BitVec 32) :
    (lfcuts Hd LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.nmz P bi v1 km) := by
  xenter hk
  obtain ⟨hF1, hB, hv1, hkc, hsi, hdi, hinv, hrA, h8, hz, n, hn, h1, hd, hnd, hc⟩ := hpre
  xrun hk stops ["ps_lines__gen"]
  · exact exit_end fun m hm => hgen _ _ (hF1.same).regs hm
  · rename_i h15
    have hn1 : n = 1 := by
      have h := congrArg BitVec.toNat h15
      rw [hc] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    subst hn1
    xcut (.nmv P bi v1 km)
    · exact ⟨hF1.same, hB, hv1, hkc, hsi, hdi, 1, _, hn, NumAt.of_digits (Nat.le_refl 1) (by omega) hd hnd (Or.inr rfl), hc⟩
    · exact hm

set_option maxHeartbeats 4000000 in
theorem lf_nmv {k : Nat} (hk : XInfixAt code k) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hty : TyH "ps_lines__lam_ty_tab" Hd LG room dc x tk R ra t j p q g T) (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) (km : BitVec 32) :
    (lfcuts Hd LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.nmv P bi v1 km) := by
  xenter hk
  obtain ⟨hF1, hB, hv1, hkc, hsi, hdi, n, v2, hn, hN, hc⟩ := hpre
  obtain ⟨sN, hl, hT, hF2⟩ := hF1.num (n := n) (v := v2) hN (by omega)
  have hcx : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 3) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc, BitVec.toNat_ofNat]; omega
  have hA : s.regs.rdi.toBitVec + BitVec.ofNat 64 n = x.base + BitVec.ofNat 64 (off x.ls j + (P ++ kName ++ sN).length) := by
    rw [hdi]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2; rw [List.length_append (bs := sN), hl]; omega
  have r0 := hF2.rd (R := R) (ra := ra) (g' := { g with macc := km }) s.regs.rsp.toBitVec 0 .W64 (by decide) hA
  have k0 := hF2.rdok 0 8 (by decide) hA
  have hrm := hF2.inb (c := 64) (by omega)
  xstep 2
  rw [hcx]
  xrun hk stops ["ps_lines__gen", "ps_lines__lam_ty_tab"]
  · exact exit_end fun m hm => hgen _ _ (hF1.same).regs hm
  · rename_i hw
    have wB : Win (bytesU x.L) (off x.ls j + (P ++ kName ++ sN).length) kType :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hw (by decide)
    have hF3 := hF2.app wB (by decide)
    refine exit_end fun m hm => hty _ bi v1 km _ hF3.same ⟨P, sN, v2, hB, rfl, hT⟩ hv1 hkc hsi ?_ hm
    show s.regs.rdi.toBitVec + BitVec.ofNat 64 n + 8#64 = _
    rw [hA, BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
    congr 2; rw [List.length_append (bs := kType)]; rfl

/-- **From the closing quote of the binder info to the type's field.** -/
theorem lamFld_runs {k : Nat} (hk : XInfixAt code k) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hty : TyH "ps_lines__lam_ty_tab" Hd LG room dc x tk R ra t j p q g T) {P : List UInt8} {bi : BinderInfoRec} {s : MachineData}
    (hF : Ln LG room dc x t j p q g P s tk) (hH : Hd P bi) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length))
    (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) : Runs (Kraken.Labels.label! "ps_lines__lam_body") s T := by
  have hR : ∀ i, (lfcuts Hd LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .body P bi => lf_body hk Hd LG room dc x tk R ra t j p q g hgen P bi
    | .bread P bi => lf_bread hk Hd LG room dc x tk R ra t j p q g hgen P bi
    | .brdv P bi => lf_brdv hk Hd LG room dc x tk R ra t j p q g hgen P bi
    | .name P bi v1 km => lf_name hk Hd LG room dc x tk R ra t j p q g hgen P bi v1 km
    | .nmz P bi v1 km => lf_nmz hk Hd LG room dc x tk R ra t j p q g hgen P bi v1 km
    | .nmv P bi v1 km => lf_nmv hk Hd LG room dc x tk R ra t j p q g hgen hty P bi v1 km
  exact runs_trans ((lfcuts Hd LG room dc x tk R ra t j p q g).runs_label hR (.body P bi) rfl ⟨hF, hH, hdx⟩ hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2
