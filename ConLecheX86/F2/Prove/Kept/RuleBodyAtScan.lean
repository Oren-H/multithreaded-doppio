import ConLecheX86.F2.Prove.Kept.RuleBodyAtBase
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK ListAt u32At RuleAt KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)

namespace ConLecheX86.F2.Prove.Kept.RBA.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.RBA

open ConLecheX86.Prove.Kept (DImg DOK DCells ruleRead ruleHash keyW RArgs ruleGetC)
open ConLecheX86.F2.Prove.Kept (PArgs rulePutC)
open ConLecheX86.F2.Prove.Kept.RBA.Facts
open_if_ns ConLecheX86.F2.Prove.Kept.RBA

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_scan {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (x : RbaArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (f : Nat) (ovl : Bool) (o i : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.scan f ovl o i) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
    ⟨hfv, hcrec⟩, hi, hcx, hsi, htake⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
  have hLacc := cacc hEacc ovl
  have hco := hcrec.1
  obtain ⟨-, -, -, -, hK⟩ := id hcrec
  obtain ⟨-, -, hmI, hrP, hlen, hrules⟩ := hK
  have hlen' : fld ((cW x.e ovl).getD (o + 4) 0#64) 0 32 = rules.length := hlen
  have hrule := hrules i hi
  obtain ⟨hr2, hctor, hnf, hrhs, -⟩ := id hrule
  have hr2' : fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i + 2 ≤ cL x.e ovl := hr2
  have hsi' : s.regs.rsi.toBitVec.toNat =
      (cB x.e ovl).toNat + 8 * (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) := hsi
  have hctor' : fld ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 0 32 =
      rules[i].ctor := hctor
  have hnf' : fld ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 32 32 =
      rules[i].nfields := hnf
  have hrhs' : fld ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i + 1) 0#64) 0 32 =
      rules[i].rhs := hrhs
  have hrP' : fld ((cW x.e ovl).getD (o + 3) 0#64) 32 32 = rP := hrP
  have hlen32 : rules.length < 2 ^ 32 := by rw [← hlen']; exact fld32_lt _ 0
  have hcj32 := node_lt hok hcj
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  xnorm
  have e0 := off_eq0 hsi' (by omega)
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := s.regs.rsi.toBitVec) (v := BitVec.setWidth 32 ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64))
    (ConLecheX86.F2.Store.Given.wd_lo (a := cB x.e ovl) (ws := cW x.e ovl) (by xent) e0 (by omega)) (fun rd0 => ?_)
  have ra0 : RdOK (s.regs.rsi.toBitVec) 4 := ConLecheX86.F2.Store.Given.wd_acc (RdOK.of_wr hLacc) e0 (by omega)
  have e1 := off_eq (c := 4) hsi' (by omega)
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := s.regs.rsi.toBitVec + 4#64) (v := BitVec.setWidth 32 ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64 >>> 32))
    (ConLecheX86.F2.Store.Given.wd_hi (a := cB x.e ovl) (ws := cW x.e ovl) (by xent) e1 (by omega)) (fun rd1 => ?_)
  have ra1 : RdOK (s.regs.rsi.toBitVec + 4#64) 4 := ConLecheX86.F2.Store.Given.wd_acc (RdOK.of_wr hLacc) e1 (by omega)
  have e2 := (show (s.regs.rax.toBitVec + 28#64 - cB x.e ovl).toNat = 8 * (o + 3) + 4 by
    rw [off_eq (c := 28) hax (by omega)]; omega)
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := s.regs.rax.toBitVec + 28#64) (v := BitVec.setWidth 32 ((cW x.e ovl).getD (o + 3) 0#64 >>> 32))
    (ConLecheX86.F2.Store.Given.wd_hi (a := cB x.e ovl) (ws := cW x.e ovl) (by xent) e2 (by omega)) (fun rd2 => ?_)
  have ra2 : RdOK (s.regs.rax.toBitVec + 28#64) 4 := ConLecheX86.F2.Store.Given.wd_acc (RdOK.of_wr hLacc) e2 (by omega)
  have e3 := (show (s.regs.rsi.toBitVec + 8#64 - cB x.e ovl).toNat = 8 * (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i + 1) by
    rw [off_eq (c := 8) hsi' (by omega)]; omega)
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := s.regs.rsi.toBitVec + 8#64) (v := BitVec.setWidth 32 ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i + 1) 0#64))
    (ConLecheX86.F2.Store.Given.wd_lo (a := cB x.e ovl) (ws := cW x.e ovl) (by xent) e3 (by omega)) (fun rd3 => ?_)
  have ra3 : RdOK (s.regs.rsi.toBitVec + 8#64) 4 := ConLecheX86.F2.Store.Given.wd_acc (RdOK.of_wr hLacc) e3 (by omega)
  xrun hk
  ·
    rename_i hne hc1
    have hne' := cmp32_ne hctor' hbp hcj32 hne
    have h1 := ne1_32 hcx (by omega) hc1
    have hr2n : fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * (i + 1) + 2 ≤ cL x.e ovl :=
      (hrules (i + 1) (by omega)).1
    xcut (.scan f ovl o (i + 1))
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
        ⟨hfv, hcrec⟩, by omega, ?_, ?_, take_succ_ne hi htake hne'⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = _
        rw [dec32 hcx (by omega) (by omega)]; omega
      · show (s.regs.rsi.toBitVec + 16#64).toNat = _
        rw [BitVec.toNat_add, hsi']; simp only [BitVec.toNat_ofNat]; omega
    · exact hm
    all_goals omega
  ·
    xend
    exact rba_exh GiveUp.exhausted h14 h15 hdf hkept (by (have h1 := ConLecheX86.Prove.F5c.ILPGo.any_frame hm; repeat (first | with_reducible exact h1 | replace h1 := ConLecheX86.Prove.F5c.ILPGo.any_absorb h1)))
  ·
    rename_i heq _ h0
    have hc' := cmp32_eq hctor' hbp hcj32 heq
    have hn0 := sum_zero (add_hi _ _) h0
    xcut (.walked f ovl o rules[i].rhs)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
        rules[i], ⟨hfv, hcrec⟩, find_at hi htake hc', ?_, ?_, ?_⟩
      · rw [hrP', hnf'] at hn0
        rw [show rP + rules[i].nfields = 0 by omega]; rfl
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 _)).toNat = _
        rw [ConLecheX86.Prove.Env.TblWord.sw_low, hrhs']
      · exact hdec _ hfv _ ⟨cv, mI, rP, isK, rules, rfl, List.getElem_mem hi⟩
    · exact hm
    all_goals omega
  ·
    rename_i heq _ h0
    have hc' := cmp32_eq hctor' hbp hcj32 heq
    have hn0 := sum_nz (add_hi _ _) h0
    rw [hrP', hnf'] at hn0
    have := fld32_lt ((cW x.e ovl).getD (o + 3) 0#64) 32
    have hnf32 := fld32_lt ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 32
    rw [hnf'] at hnf32
    have hrP32 := fld32_lt ((cW x.e ovl).getD (o + 3) 0#64) 32
    rw [hrP'] at hrP32
    xcut (.lam f ovl o (rP + rules[i].nfields) rules[i].rhs)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
        rules[i], ⟨hfv, hcrec⟩, find_at hi htake hc', by omega, ?_, ?_, ?_, ?_, rfl⟩
      · have := fld32_lt ((cW x.e ovl).getD (o + 3) 0#64) 32
        have := fld32_lt ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 32
        omega
      · have e := add_hi ((cW x.e ovl).getD (o + 3) 0#64)
          ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64)
        rw [hrP', hnf'] at e
        exact e
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 _)).toNat = _
        rw [ConLecheX86.Prove.Env.TblWord.sw_low, hrhs']
      · exact hdec _ hfv _ ⟨cv, mI, rP, isK, rules, rfl, List.getElem_mem hi⟩
    · exact hm
    all_goals omega

omit [XHost] in
theorem fld_hdr8 (us : List (BitVec 32)) (j : Nat) :
    ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = (BitVec.setWidth 8 (us.getD j 0#32)).toNat := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  have := (us.getD j 0#32).isLt
  show (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 8 = (us.getD j 0#32).toNat % 2 ^ 8
  omega

omit [XHost] in
theorem tag8_eq {us : List (BitVec 32)} {j k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 k) : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = k := by
  rw [fld_hdr8, h, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem tag8_ne {us : List (BitVec 32)} {j k : Nat} (hk : k < 256)
    (h : (BitVec.setWidth 8 (us.getD j 0#32) == BitVec.ofNat 8 k) = false) :
    ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 ≠ k := by
  intro he
  rw [fld_hdr8] at he
  have e : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq; rw [he, BitVec.toNat_ofNat]; omega
  rw [e] at h; simp at h

set_option maxHeartbeats 4000000 in
theorem r_lam {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (x : RbaArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (f : Nat) (ovl : Bool) (o n h : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.lam f ovl o n h) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
    hrec, hfind, hn0, hn33, hr8, hcx, hdh, hlb⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  have hw3 := enode_words hok hdh
  have hh32 := (MkApp.kid_facts2 hok hdh).2
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  rw [← h15] at hwB ⊢
  simp only [StoreCells2]
  have hcl : s.regs.rcx.toBitVec.toNat + 2 < x.img.us.length := by rw [hcx]; omega
  have hcl0 : s.regs.rcx.toBitVec.toNat < x.img.us.length := by rw [hcx]; omega
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rcx.toBitVec hcl0
  obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rcx.toBitVec 8 2 rfl hcl
  xrun hk
  ·
    rename_i h6
    rw [hcx] at h6
    have h6' := tag8_ne (by decide) h6
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    xcut (.walked f ovl o h)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
        hrec, hfind, ?_, hcx, hdh⟩
      rw [hlb]; exact lamBody_stop hok hdh h6' n'
    · rw [h15] at hm; exact hm
    all_goals omega
  ·
    rename_i h6 h1
    rw [hcx] at h6
    obtain ⟨ty, b, hv, hb, hdb⟩ := lam_of_tag hok hdh (tag8_eq (by decide) h6)
    have hne1 := ne1_64 hr8 h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    xcut (.lam f ovl o n' b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
        hrec, hfind, by omega, by omega, ?_, ?_, hdb, ?_⟩
      · show (s.regs.r8.toBitVec - 1#64).toNat = n'
        rw [dec64 hr8 (by omega)]; omega
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [BitVec.toNat_setWidth, hcx]; omega
      · rw [hlb, lamBody_step hv]
    · rw [h15] at hm; exact hm
    all_goals omega
  ·
    rename_i h6 h1
    rw [hcx] at h6
    obtain ⟨ty, b, hv, hb, hdb⟩ := lam_of_tag hok hdh (tag8_eq (by decide) h6)
    have he1 := eq1_64 hr8 h1
    subst he1
    xcut (.walked f ovl o b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
        hrec, hfind, ?_, ?_, hdb⟩
      · rw [hlb, lamBody_step hv]; rfl
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [BitVec.toNat_setWidth, hcx]; omega
    · rw [h15] at hm; exact hm
    all_goals omega

omit [XHost] in
theorem lo32w (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]; omega

omit [XHost] in
/-- The lps list's first cell: `b + 8 p + 4`. -/
theorem addr_lps {b : BitVec 64} {p L : Nat} (hp : p < L) (hb : b.toNat + 8 * L ≤ 2 ^ 64) :
    b + BitVec.ofNat 64 p * 8#64 + 4#64 = b + BitVec.ofNat 64 (4 * (2 * p + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 20000000 in
theorem r_walked {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (x : RbaArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (f : Nat) (ovl : Bool) (o b : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.walked f ovl o b) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
    hrec, hfind, hlb, hcx, hdb⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
  obtain ⟨hcnt0, hlpsb, hoffl, hlpsh, ho6⟩ := crec_lps hrec.2 hcl
  obtain ⟨usL, hvl⟩ := Option.isSome_iff_exists.mp hus
  obtain ⟨hcnt, hul32, husb, hustop, hush, hulv⟩ := ls_facts hok hvl
  have hLacc := cacc hEacc ovl
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  xnorm
  have e12 : (s.regs.rax.toBitVec + 12#64 - cB x.e ovl).toNat = 8 * (o + 1) + 4 := by
    rw [off_eq (c := 12) hax (by omega)]; omega
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := s.regs.rax.toBitVec + 12#64)
    (v := BitVec.setWidth 32 ((cW x.e ovl).getD (o + 1) 0#64 >>> (8 * 4)))
    (ConLecheX86.F2.Store.Given.wd_hi (a := cB x.e ovl) (ws := cW x.e ovl) (by xent) e12 (by omega)) (fun rd12 => ?_)
  have ra12 : RdOK (s.regs.rax.toBitVec + 12#64) 4 := ConLecheX86.F2.Store.Given.wd_acc (RdOK.of_wr hLacc) e12 (by omega)
  xstep 3
  have hp32 := fld32_lt ((cW x.e ovl).getD (o + 1) 0#64) 32
  have hE : BitVec.setWidth 64 (BitVec.setWidth 32 ((cW x.e ovl).getD (o + 1) 0#64 >>> (8 * 4))) =
      BitVec.ofNat 64 (fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [sw_hi4, BitVec.toNat_ofNat]; omega
  rw [hE, hdx]
  have hoffl' : fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 < (cW x.e ovl).length := hoffl
  have hlpsb' : 2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1 + cv.lps.length ≤ 2 * (cW x.e ovl).length :=
    hlpsb
  xstep 2
  have hR8 : BitVec.setWidth 64 (BitVec.setWidth 32 ((cW x.e ovl).getD
      (BitVec.ofNat 64 (fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32)).toNat 0#64)) =
      BitVec.ofNat 64 cv.lps.length := by
    apply BitVec.eq_of_toNat_eq
    have hl64 : cv.lps.length < 2 ^ 64 := by omega
    have h0 : u32At (cW x.e ovl) (fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32) 0 = cv.lps.length := hcnt0
    rw [BitVec.toNat_ofNat (ConLecheX86.Prove.Store.fld _ 32 32), Nat.mod_eq_of_lt (by omega), lo32w, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl64]
    exact h0
  rw [hR8]
  have hul : x.us + 4 ≤ x.img.us.length := by
    have h1 := hok.top; have h2 := hok.wf2.top_le; have h3 := hok.arena.len; omega
  xatoms
  rw [← h15] at hwB ⊢
  simp only [StoreCells2]
  have hus32 := node_lt hok (ConLecheX86.Link.node?_of_viewLs hvl)
  have hcw : u64At x.img.us (s.regs.r12.toBitVec.toNat + 2) = BitVec.ofNat 64 usL.length := by
    rw [h12]; exact hcnt
  have hul3 : s.regs.r12.toBitVec.toNat + 2 + 1 < x.img.us.length := by rw [h12]; omega
  have hl64 : cv.lps.length < 2 ^ 64 := by omega
  have hu64 : usL.length < 2 ^ 64 := by omega
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rd1, ra1⟩ := hU.pair s.regs.r12.toBitVec 8 2 rfl hul3
  xrun hk
  ·
    rename_i hbr
    rw [hcw, ← hxv4] at hbr
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.mod_eq_of_lt hl64,
      Nat.mod_eq_of_lt hu64] at hbr
    xcut (.m f ovl o b)
    · refine ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, cv, mI, rP, isK, rules, rl, usL, hrec,
        hfind, hlb, hcx, hdb, hvl, ?_, ?_, ?_⟩
      · show xv1 = _
        rw [← hxv1]; exact addr_lps hoffl' (by omega)
      · show s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64 + 16#64 =
          t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4))
        rw [h15]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
        omega
      · show (u64At x.img.us (s.regs.r12.toBitVec.toNat + 2)).toNat = min cv.lps.length usL.length
        rw [hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu64]
        omega
    · rw [h15] at hm; exact hm
  ·
    rename_i hbr
    rw [hcw, ← hxv4] at hbr
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, Nat.mod_eq_of_lt hl64,
      Nat.mod_eq_of_lt hu64] at hbr
    xcut (.m f ovl o b)
    · refine ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, cv, mI, rP, isK, rules, rl, usL, hrec,
        hfind, hlb, hcx, hdb, hvl, ?_, ?_, ?_⟩
      · show xv1 = _
        rw [← hxv1]; exact addr_lps hoffl' (by omega)
      · show s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64 + 16#64 =
          t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4))
        rw [h15]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
        omega
      · show xv4.toNat = min cv.lps.length usL.length
        rw [← hxv4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
        omega
    · rw [h15] at hm; exact hm

end ConLecheX86.F2.Prove.Kept.RBA.Proof
