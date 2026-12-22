import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K nu n) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)  :
    (cuts V K n y R ra t).Region ((stepC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlo, -⟩, ⟨hacc, -, harea⟩,
    hal⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hwf := hrep.1.wf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have hspa := span_of_viewE hrep.1 hva
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15]; exact hwB
  have hpre_eq : (stepC V K n).pre y t.noMem = KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) := rfl
  rw [hpre_eq] at hmem ⊢
  simp only [KnotWords, LimitCell, emp_sepConj, KCells, StoreCells2] at hmem ⊢
  rw [← h14, ← hsp, ← h15] at hmem ⊢
  xrunH hk
  case ht =>
    xend
    rw [← sepConj_assoc] at hm
    exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  case h.hf =>
    rename_i hg
    have hge : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have hsl : cStackSlack = 1048576 := rfl
    have h104 : y.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [memRegion_split_below (n := 104) h104]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by omega)
    have ha32 := hla.lt32 hrep.1.wf
    have hsub : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have e104 : s.regs.rsp.toBitVec - 104#64 + 104#64 = s.regs.rsp.toBitVec := by bv_omega
    have e96 : s.regs.rsp.toBitVec - 104#64 + 96#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e88 : s.regs.rsp.toBitVec - 104#64 + 88#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e80 : s.regs.rsp.toBitVec - 104#64 + 80#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have e72 : s.regs.rsp.toBitVec - 104#64 + 72#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    xrunH hk
    ·
      have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
      have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.a 0#32) == 5#8) = false := by
        first | (rw [hdi] at h5; exact h5) | exact h5
      have hna : ∀ f x, va ≠ .app f x := fun f x he =>
        notApp_of_tag8 hrep.1.arena hla h5' f x (by rw [hva, he])
      have hself := head_self hwf hva hna
      intro m' hm'
      rw [memRegion_split (s.regs.rsp.toBitVec - 104#64) 64 8 (by omega),
        memRegion_cells (s.regs.rsp.toBitVec - 104#64) 8 (by omega), cells_succ _ 7, cells_succ _ 6, cells_succ _ 5,
        cells_succ _ 4, cells_succ _ 3, cells_succ _ 2, cells_succ _ 1, cells_succ _ 0, cells_zero] at hm'
      obtain ⟨hh, hh1, hh2⟩ := hm'
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hh1⟩ := hh1
      have hm' : SepProp.Satisfies _ m' := ⟨hh, hh1, hh2⟩
      refine exit_cut (C := cuts V K n y R ra t) (Cut.haDone [v0, v1, v2, v3, v4, v5, v6, v7] y.a.a) rfl
        (M := fun m'' => m'' = m') ?_ m' rfl
      intro m'' e
      subst e
      refine ⟨⟨⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdx, ?_, ?_, ?_, ?_, ?_, hlo, hφn, hφt, hla, hlb⟩,
        rfl, hdi, hsi, hdi, hself, hla, hrep, hacc⟩, ?_, ?_⟩
      · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp]
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; omega
      · rw [← hsp]; exact harea
      · show m'' ⊨ CutMem V y R ra t [v0, v1, v2, v3, v4, v5, v6, v7] y.x y.φ
        simp only [CutMem, FrameS, KnotWords, LimitCell, KCells, StoreCells2, pointsToWords64_cons,
          pointsToWords64_nil, sepConj_emp]
        rw [← hsp, ← h14, ← h15, hsub, e104, e96, e88, e80, e72, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xsep hm'
      · show 2 ^ 33 + 1 + y.a.a < 2 ^ 34
        omega
    ·
      have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
      have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.a 0#32) = 5#8 := by
        first | (rw [hdi] at h5; exact h5) | exact h5
      have hia := isApp_of_tag8 hrep.1.arena hla h5'
      intro m' hm'
      rw [memRegion_split (s.regs.rsp.toBitVec - 104#64) 64 8 (by omega),
        memRegion_cells (s.regs.rsp.toBitVec - 104#64) 8 (by omega), cells_succ _ 7, cells_succ _ 6, cells_succ _ 5,
        cells_succ _ 4, cells_succ _ 3, cells_succ _ 2, cells_succ _ 1, cells_succ _ 0, cells_zero] at hm'
      obtain ⟨hh, hh1, hh2⟩ := hm'
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hh1⟩ := hh1
      have hm' : SepProp.Satisfies _ m' := ⟨hh, hh1, hh2⟩
      refine exit_cut (C := cuts V K n y R ra t) (Cut.ha [v0, v1, v2, v3, v4, v5, v6, v7] y.a.a) rfl
        (M := fun m'' => m'' = m') ?_ m' rfl
      intro m'' e
      subst e
      refine ⟨⟨⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdx, ?_, ?_, ?_, ?_, ?_, hlo, hφn, hφt, hla, hlb⟩,
        rfl, hdi, hsi, hdi, rfl, hla, hrep, hacc, hia⟩, ?_, ?_⟩
      · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp]
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; omega
      · rw [← hsp]; exact harea
      · show m'' ⊨ CutMem V y R ra t [v0, v1, v2, v3, v4, v5, v6, v7] y.x y.φ
        simp only [CutMem, FrameS, KnotWords, LimitCell, KCells, StoreCells2, pointsToWords64_cons,
          pointsToWords64_nil, sepConj_emp]
        rw [← hsp, ← h14, ← h15, hsub, e104, e96, e88, e80, e72, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xsep hm'
      · show 2 ^ 33 + 2 + y.a.a < 2 ^ 34
        omega

omit [XHost] in
/-- A CREC whose kind byte is 2 is a definition; its hint is read from c0 and c3. -/
theorem ha_kind_defn {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : Env.KindAt ws lim o c)
    (h2 : fld (ws.getD o 0) 0 8 = 2) :
    ∃ cv val hint, c = .defnInfo cv val hint ∧ Env.HintAt (ws.getD o 0) (ws.getD (o + 3) 0) hint := by
  cases c with
  | defnInfo cv val hint => exact ⟨cv, val, hint, rfl, h.2.2⟩
  | axiomInfo _ => simp only [Env.KindAt] at h; omega
  | thmInfo _ => simp only [Env.KindAt] at h; omega
  | indInfo _ _ => simp only [Env.KindAt] at h; omega
  | ctorInfo _ _ _ _ => simp only [Env.KindAt] at h; omega
  | recInfo _ _ _ _ _ => simp only [Env.KindAt] at h; omega

omit [XHost] in
/-- A CREC whose kind byte is not 2 is not a definition. -/
theorem ha_kind_ndefn {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : Env.KindAt ws lim o c)
    (h2 : fld (ws.getD o 0) 0 8 ≠ 2) : ∀ cv val hint, c ≠ .defnInfo cv val hint := by
  rintro cv val hint rfl
  exact h2 h.1

omit [XHost] in
/-- The hint byte 1: abbrev. -/
theorem ha_hint1 {w0 w3 : BitVec 64} {hint : ReducibilityHint} (h : Env.HintAt w0 w3 hint) (h1 : fld w0 8 8 = 1) :
    hint = .abbrev := by
  cases hint <;> simp only [Env.HintAt] at h <;> first | rfl | omega

omit [XHost] in
/-- The hint byte 2: regular, the height in c3. -/
theorem ha_hint2 {w0 w3 : BitVec 64} {hint : ReducibilityHint} (h : Env.HintAt w0 w3 hint) (h2 : fld w0 8 8 = 2) :
    hint = .regular w3.toNat := by
  cases hint <;> simp only [Env.HintAt] at h
  · omega
  · omega
  · rw [h.2]

omit [XHost] in
/-- Another hint byte: opaque. -/
theorem ha_hint0 {w0 w3 : BitVec 64} {hint : ReducibilityHint} (h : Env.HintAt w0 w3 hint) (h1 : fld w0 8 8 ≠ 1)
    (h2 : fld w0 8 8 ≠ 2) : hint = .opaque := by
  cases hint <;> simp only [Env.HintAt] at h
  · rfl
  · omega
  · omega

omit [XHost] in
/-- The byte at bit `k` of a word, zero-extended to 32 bits. -/
theorem ha_byte (w : BitVec 64) (k : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> k)) = BitVec.ofNat 32 (fld w k 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem ha_fld_lt (w : BitVec 64) (k n : Nat) : fld w k n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

omit [XHost] in
theorem ha_viewLs_len2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
    {l : List Handle} (hv : st.viewLs? us = some l) :
    u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ us + (Node.ls l).units ≤ img.us.length ∧
      4 ≤ (Node.ls l).units := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]
    omega
  refine ⟨hF.1, ?_, hu⟩
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- A level list's length is below `2^33` (as `UnfoldWhnf.viewLs_len_lt2`). -/
theorem ha_viewLs_len_lt2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
    {l : List Handle} (hv : st.viewLs? us = some l) : l.length < 2 ^ 33 := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  rw [hev] at h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false] at h1
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- The high unit of a packed pair (as `UnfoldWhnf.unit_hi_pack`). -/
theorem ha_unit_hi_pack {us : List (BitVec 32)} {j n m : Nat} (h : u64At us j = pack n m) (hn : n < 2 ^ 32)
    (hm : m < 2 ^ 32) : (us.getD (j + 1) 0#32).toNat = m := by
  have h1 := ConLecheX86.Prove.Store.WordsU.u64At_hi us j
  rw [h] at h1
  rw [← h1, BitVec.extractLsb'_toNat]
  simp only [pack, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- A zero-extended unit (as `UnfoldWhnf.zext_unit`). -/
theorem ha_zext_unit {u : BitVec 32} {m : Nat} (h : u.toNat = m) : (BitVec.setWidth 64 u).toNat = m := by
  have := u.isLt
  rw [BitVec.toNat_setWidth, h]
  omega

omit [XHost] in
/-- `movl 8(%r15,%rax,4), %edi` at a const node `hd = rax`: the name, unit `hd + 2`. -/
theorem ha_unit_lo {us : List (BitVec 32)} {r : BitVec 64} {hd nm lsu : Nat} (hr : r.toNat = hd)
    (hpk : u64At us (hd + 2) = pack nm lsu) (hn : nm < 2 ^ 32) (hm : lsu < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = nm := by
  have h1 := ConLecheX86.Prove.Store.u64At_low us (hd + 2)
  rw [hpk] at h1
  rw [hr, BitVec.toNat_setWidth]
  rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1]
  simp only [pack, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `movl 12(%r15,%rsi,4), %esi` at a const node `hd = rsi`: the level-list handle, unit `hd + 3`. -/
theorem ha_unit_hi {us : List (BitVec 32)} {r : BitVec 64} {hd nm lsu : Nat} (hr : r.toNat = hd)
    (hpk : u64At us (hd + 2) = pack nm lsu) (hn : nm < 2 ^ 32) (hm : lsu < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 3) 0#32) = BitVec.ofNat 64 lsu := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, show hd + 3 = hd + 2 + 1 by omega, ha_zext_unit (ha_unit_hi_pack hpk hn hm), BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- A constant node: its name is a smaller NAME node, its levels a level list. -/
theorem ha_const_parts {st : Store} (hwf : st.WF) {h nm us : Nat} (hv : st.viewE? h = some (.const nm us)) :
    nm < h ∧ (∃ v, st.node? nm = some (.n v)) ∧ ∃ l, st.viewLs? us = some l := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have h0 := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE] at h0
  obtain ⟨N, U, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm
  obtain ⟨nh, ush, hv', hlt, -, hN, hU⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at hv'
  cases hv'
  refine ⟨hlt, ?_, ?_⟩
  · have hi := ConLecheX86.Link.decodeN_inv hN
    cases N with
    | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN hi⟩
    | str p x =>
      obtain ⟨ph, xh, hvn, -⟩ := hi
      exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
    | num p k =>
      obtain ⟨ph, hvn, -⟩ := hi
      exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · obtain ⟨hs, hvl, -, -⟩ := ConLecheX86.Link.decodeLs_inv hU
    exact ⟨hs, hvl⟩

omit [XHost] in
/-- The environment's cells as the prefix word list `ews` and an opaque rest (r_hb's `hb_crec_split` way: the reads
of a found record then search one list). -/
theorem ha_env_split_e (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    ∃ Rest : SepProp, ConLecheX86.Prove.Env.EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ Rest := by
  refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_⟩
  simp only [ConLecheX86.Prove.Env.EnvCells, sepConj_assoc]
  ac_rfl

omit [XHost] in
/-- The environment's cells as the overlay word list `rws` and an opaque rest. -/
theorem ha_env_split_r (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    ∃ Rest : SepProp, ConLecheX86.Prove.Env.EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ Rest := by
  refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_⟩
  simp only [ConLecheX86.Prove.Env.EnvCells, sepConj_assoc]
  ac_rfl

omit [XHost] in
/-- A state with `rax` and `rdx` written as the values they hold. -/
theorem ha_regs_eq {s : MachineData} {a d : BitVec 64} (ha : s.regs.rax.toBitVec = a)
    (hd : s.regs.rdx.toBitVec = d) :
    s = { s with regs := { s.regs with rax := { toBitVec := a }, rdx := { toBitVec := d } } } := by
  subst ha; subst hd; rfl

/-- `rcx` written as the value it holds. -/
theorem ha_wpS_rcx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rcx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rcx := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rcx := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

/-- `rsi` written as the value it holds. -/
theorem ha_wpS_rsi {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rsi.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rsi := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rsi := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- A 32-bit load of the high half of word `j`, zero-extended. -/
theorem ha_hi32_read {ws : List (BitVec 64)} {J S j : Nat} (hJ : J = j) (hS : S = 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD J 0#64 >>> S)) =
      BitVec.ofNat 64 (fld (ws.getD j 0#64) 32 32) := by
  subst hJ hS
  apply BitVec.eq_of_toNat_eq
  simp only [Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] <;> omega

omit [XHost] in
/-- A 32-bit load of the low half of word `j`, zero-extended. -/
theorem ha_lo32_read {ws : List (BitVec 64)} {J j : Nat} (hJ : J = j) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD J 0#64)) = BitVec.ofNat 64 (fld (ws.getD j 0#64) 0 32) := by
  subst hJ
  apply BitVec.eq_of_toNat_eq
  simp only [Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one] <;> omega

omit [XHost] in
/-- `cmpq`: a 64-bit word that differs from a count. -/
theorem ha_cmp_ne {ws : List (BitVec 32)} {J j a L : Nat} (hJ : J = j) (hw : u64At ws j = BitVec.ofNat 64 L)
    (_ha : a < 2 ^ 64) (hL : L < 2 ^ 64) (h : (BitVec.ofNat 64 a == u64At ws J) = false) : a ≠ L := by
  intro he; subst hJ he; rw [hw] at h; simp at h

omit [XHost] in
/-- `cmpq`: a 64-bit word equal to a count. -/
theorem ha_cmp_eq {ws : List (BitVec 32)} {J j a L : Nat} (hJ : J = j) (hw : u64At ws j = BitVec.ofNat 64 L)
    (ha : a < 2 ^ 64) (hL : L < 2 ^ 64) (h : BitVec.ofNat 64 a = u64At ws J) : a = L := by
  subst hJ; rw [hw] at h; exact (ofNat64_inj ha hL).mp h

omit [XHost] in
/-- The flag slot (16) set to 1: the side's slots with the rank, and with the height of a regular hint. -/
theorem ha_slots_set2W {sl : List (BitVec 64)} {hint : ReducibilityHint} {hd : Nat} (hlen : sl.length = 8)
    (h : SlotsOf sl 0 false hint hd) (h3 : sl.getD 3 0#64 = BitVec.ofNat 64 (hrank hint))
    (h4 : hrank hint = 1 → sl.getD 4 0#64 = BitVec.ofNat 64 (hht hint)) :
    SlotsOf (sl.set 2 1#64) 0 true hint hd := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  exact slots_true (sl := [v0, v1, v2, v3, v4, v5, v6, v7].set 2 1#64) (i := 0) h.1 rfl h3 h4

omit [XHost] in
theorem ha_ofNat8_inj {x y : Nat} (hx : x < 2 ^ 8) (hy : y < 2 ^ 8) :
    BitVec.ofNat 8 x = BitVec.ofNat 8 y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; exact this
  · intro h; rw [h]

/-- `rax` written as the value it holds. -/
theorem ha_wpS_rax {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rax.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rax := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rax := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- `movl 4(%r15,%rax,4), %eax` at an application node `cur = rax`: its function child, unit `cur + 1`. -/
theorem ha_child {us : List (BitVec 32)} {r : BitVec 64} {cur f : Nat} (hr : r.toNat = cur)
    (hf : us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f) (hf32 : f < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 1) 0#32) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 16000000 in
theorem r_ha (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region ((stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) (.ha sl cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hrep, hacc, f, x, hvc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hfl : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f :=
    (ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE hrep.1.arena hvc).1
  obtain ⟨hha, hfc, hlf⟩ := head_app hwf hvc
  have hfc' : @LT.lt Nat instLTNat f cur := hfc
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hspf := span_of_viewE hrep.1 hvf
  have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlf
  have hf64 : (BitVec.ofNat 64 f).toNat = f := by simp only [BitVec.toNat_ofNat]; omega
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  xstep 2
  refine ha_wpS_rax (v := BitVec.ofNat 64 f) ?_ ?_
  · exact ha_child hax hfl hf32
  xrunH hk
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD f 0#32) = 5#8 := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    xcut (.ha sl f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hha, hlf, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.haDone sl f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hha).trans (head_self hwf hvf hna), hlf, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_haDone (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region ((stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) (.haDone sl cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hwf := hrep.1.wf
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hb32 : @LT.lt Nat instLTNat y.a.b (2 ^ 32) := hlb.lt32 hwf
  have hslot0 : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := by
    apply BitVec.eq_of_toNat_eq; rw [hax]; simp only [BitVec.toNat_ofNat]; omega
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  xrunH hk
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hn4 : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hnc : ∀ nm us, vc ≠ .const nm us := by rintro nm us rfl; exact hn4 rfl
    obtain ⟨hu, hh⟩ := head_nonconst (fe := y.fe) (σ := y.σ) (hhd) hvc hnc
    xcut (.hbS (([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec).set 2 0#64)
      false .opaque cur y.φ)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        ⟨hhd, hlc, hu, hh, by decide⟩,
        (slots_false hslot0 rfl),
        Nat.le_refl _, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h4 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 4#8›
    rw [hax] at h4
    replace h4 := tag8_eq hrep.1.arena hvc (by decide : 4 < 32) h4
    obtain ⟨nm, us, rfl⟩ : ∃ nm us : Nat, vc = .const nm us := by
      cases vc <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp only [tagOf] at h4 <;> omega)
    obtain ⟨-, -, hnm32, hus32, hfl⟩ := ha_viewE_const2 hrep.1 hvc
    obtain ⟨hnmlt, ⟨nv, hnmN⟩, ⟨l, hl⟩⟩ := ha_const_parts hwf hvc
    have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
    have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm :=
      ha_unit_lo hax hfl hnm32 hus32
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hnmN
    have hdi4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi]; omega
    have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
    have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact RdOK.of_wr hacc.1.1
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]; omega
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14s]
    xrunH hk
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfv, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt her hnmN rfl hnz
      xcut (.efA (([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec).set 2 0#64) cur nm us c y.φ)
      · refine ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp, hslot0, rfl, hhd, hlc, hvc, hfv, ?_, Nat.le_refl _, hrep, hacc⟩
        refine FoundAt.of ?_
        first | exact hcr | (simp only [hrdi]; exact hcr)
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    ·
      refine F2.Prove.F7.wpS_callEnvFind W (F := ?F2) (by xtgt) hc.find y y.x y.σ y.φ emp nm ?hmem ?h14
        ?h15 ?hrdi ⟨nv, hnmN⟩ hrep ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h15s, ← h14s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hrdi => exact hrdi
      case hφ => have : fuelTop = 4611686018427387904 := rfl; omega
      case harea => exact harea'
      case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept
          (by first | exact any_absorb hm' | exact any_absorb (any_absorb hm') |
            exact any_absorb (any_absorb (any_absorb hm')))))
      case hret =>
        intro s2 φ' hφ' hfa hrdi2 h9 h10 h11
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl, ← h15s]
        cases hfv : y.fe.findV y.σ.store nm with
        | none =>
          simp only [FindAns, hfv] at hfa
          obtain ⟨hr0, hd0⟩ := hfa
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) (hhd) hvc
            (by intro cv val h hh; rw [hfv] at hh; cases hh)
          rw [ha_regs_eq hr0 hd0]
          xrunH hk
          xcut (.hbS (([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec).set 2 0#64)
            false .opaque cur φ')
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
                hlb⟩, rfl, hbx, hbp,
              ⟨hhd, hlc, hu, hh, by decide⟩,
              (slots_false hslot0 rfl),
              hφ', hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            xsep hm
          all_goals omega
        | some c =>
          simp only [FindAns, hfv] at hfa
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
          xrunH hk
          all_goals try (rename_i h0; exact absurd h0 hne0)
          xcut (.efA (([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec).set 2 0#64) cur nm us c φ')
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
                hlb⟩, rfl, hbx, hbp, hslot0, rfl, hhd, hlc, hvc, hfv, FoundAt.of hfa, hφ', hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            xsep hm
          all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_efA (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (cur nm us : Nat) (c : CInfoH) (φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region ((stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) (.efA sl cur nm us c φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hs0, hs2, hhd, hlc, hvc, hfv, hfd, hφc, hrep, hacc⟩ := hpre
  have hcr := FoundAt.get hfd
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hwf := hrep.1.wf
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hb32 : @LT.lt Nat instLTNat y.a.b (2 ^ 32) := hlb.lt32 hwf
  obtain ⟨-, -, hnm32, hus32, hfl⟩ := ha_viewE_const2 hrep.1 hvc
  have hc8 : cur + 8 ≤ y.x.img.us.length := by
    have hcend := (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvc).2.2.2.1
    have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
    rw [hu8] at hcend; exact hcend
  obtain ⟨hnmlt, ⟨nv, hnmN⟩, ⟨l, hl⟩⟩ := ha_const_parts hwf hvc
  have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
  have hwE : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hwR : WrOK y.x.env.rb (8 * y.x.env.rws.length) := hacc.2.2.1.2.2.2
  have hlsw := ha_viewLs_len2 hrep.1 hl
  have hlw4 := ha_viewLs_len_lt2 hrep.1 hl
  have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
  have hLs : y.σ.store.lsLen? us = some l.length := by simp [Store.lsLen?, hl]
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  obtain ⟨o, ⟨hra, hrd, hok⟩ | ⟨hra, hrd, hok⟩⟩ := hcr
  ·
    obtain ⟨Rest, hsplit⟩ := ha_env_split_e y.S y.x.env
    rw [hsplit]
    have hlim : y.x.env.et ≤ y.x.env.ews.length := her.et_le
    have hgeo := her.eb_geom
    have ho6 := hok.1
    have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by
      simp only [BitVec.toNat_ofNat]; omega
    have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
    rw [ha_regs_eq hra hrd]
    xrunH hk
    ·
      rename_i hk2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
      have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
      obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) (hhd) hvc
        (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
      xcut (.hbS [v0, v1, v2, v3, v4, v5, v6, v7]
        false .opaque cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp,
          ⟨hhd, hlc, hu, hh, by decide⟩,
          (slots_false hs0 hs2),
          hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        rw [hsplit]
        xsep hm
      all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.ews.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hn2 : fld (y.x.env.ews.getD o 0#64) 8 8 ≠ 2 := fun h => by rw [h] at hh2; exact absurd hh2 (by decide)
      obtain rfl := ha_hint0 hH hn1 hn2
      have hht64 : hht ReducibilityHint.opaque < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 0#64 = sl3
      have hS3 : SlotsOf sl3 0 false .opaque cur := by rw [← hL3]; exact slots_false hs0 hs2
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .opaque) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.opaque = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .opaque) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.ews.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.ews y.x.env.et p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.ews.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.ews.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.hbS sl3 false .opaque cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.hbS (sl3.set 2 1#64) true .opaque cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, ha_slots_set2W hl3 hS3 hR3 hH3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.ews.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hh2' : fld (y.x.env.ews.getD o 0#64) 8 8 = 2 :=
        (ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh2
      obtain rfl := ha_hint2 hH hh2'
      have hht64 : hht (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) < 2 ^ 64 := BitVec.isLt _
      have hidx3 : (BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8 = o + 3 := by
        rw [BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
      generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 3 1#64).set 4 (y.x.env.ews.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64) = sl3
      have hS3 : SlotsOf sl3 0 false (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) cur := by
        rw [← hL3]; exact slots_false hs0 hs2
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat)) := by
        rw [← hL3]; rfl
      have hH3 : hrank (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) = 1 →
          sl3.getD 4 0#64 = BitVec.ofNat 64 (hht (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat)) := by
        intro _
        rw [← hL3]
        show y.x.env.ews.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64 = _
        rw [hidx3]
        apply BitVec.eq_of_toNat_eq
        have := BitVec.isLt (y.x.env.ews.getD (o + 3) 0#64)
        simp only [hht, BitVec.toNat_ofNat]; omega
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.ews.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.ews y.x.env.et p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.ews.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.ews.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.hbS sl3 false (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.hbS (sl3.set 2 1#64) true (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, ha_slots_set2W hl3 hS3 hR3 hH3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1
      have hh1' : fld (y.x.env.ews.getD o 0#64) 8 8 = 1 :=
        (ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh1
      obtain rfl := ha_hint1 hH hh1'
      have hht64 : hht ReducibilityHint.abbrev < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 2#64 = sl3
      have hS3 : SlotsOf sl3 0 false .abbrev cur := by rw [← hL3]; exact slots_false hs0 hs2
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .abbrev) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.abbrev = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .abbrev) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.ews.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.ews y.x.env.et p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.ews.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.ews.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.hbS sl3 false .abbrev cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.hbS (sl3.set 2 1#64) true .abbrev cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, ha_slots_set2W hl3 hS3 hR3 hH3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
  ·
    obtain ⟨Rest, hsplit⟩ := ha_env_split_r y.S y.x.env
    rw [hsplit]
    have hlim : y.x.env.rt ≤ y.x.env.rws.length := her.rt_le
    have hgeo := her.rb_geom
    have ho6 := hok.1
    have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by
      simp only [BitVec.toNat_ofNat]; omega
    have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
    rw [ha_regs_eq hra hrd]
    xrunH hk
    ·
      rename_i hk2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
      have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
      obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) (hhd) hvc
        (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
      xcut (.hbS [v0, v1, v2, v3, v4, v5, v6, v7]
        false .opaque cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp,
          ⟨hhd, hlc, hu, hh, by decide⟩,
          (slots_false hs0 hs2),
          hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        rw [hsplit]
        xsep hm
      all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.rws.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hn2 : fld (y.x.env.rws.getD o 0#64) 8 8 ≠ 2 := fun h => by rw [h] at hh2; exact absurd hh2 (by decide)
      obtain rfl := ha_hint0 hH hn1 hn2
      have hht64 : hht ReducibilityHint.opaque < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 0#64 = sl3
      have hS3 : SlotsOf sl3 0 false .opaque cur := by rw [← hL3]; exact slots_false hs0 hs2
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .opaque) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.opaque = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .opaque) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.rws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.rws y.x.env.rt p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.rws.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.rws.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.hbS sl3 false .opaque cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.hbS (sl3.set 2 1#64) true .opaque cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, ha_slots_set2W hl3 hS3 hR3 hH3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.rws.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hh2' : fld (y.x.env.rws.getD o 0#64) 8 8 = 2 :=
        (ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh2
      obtain rfl := ha_hint2 hH hh2'
      have hht64 : hht (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) < 2 ^ 64 := BitVec.isLt _
      have hidx3 : (BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8 = o + 3 := by
        rw [BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
      generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 3 1#64).set 4 (y.x.env.rws.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64) = sl3
      have hS3 : SlotsOf sl3 0 false (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) cur := by
        rw [← hL3]; exact slots_false hs0 hs2
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat)) := by
        rw [← hL3]; rfl
      have hH3 : hrank (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) = 1 →
          sl3.getD 4 0#64 = BitVec.ofNat 64 (hht (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat)) := by
        intro _
        rw [← hL3]
        show y.x.env.rws.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64 = _
        rw [hidx3]
        apply BitVec.eq_of_toNat_eq
        have := BitVec.isLt (y.x.env.rws.getD (o + 3) 0#64)
        simp only [hht, BitVec.toNat_ofNat]; omega
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.rws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.rws y.x.env.rt p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.rws.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.rws.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.hbS sl3 false (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.hbS (sl3.set 2 1#64) true (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, ha_slots_set2W hl3 hS3 hR3 hH3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1
      have hh1' : fld (y.x.env.rws.getD o 0#64) 8 8 = 1 :=
        (ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh1
      obtain rfl := ha_hint1 hH hh1'
      have hht64 : hht ReducibilityHint.abbrev < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 2#64 = sl3
      have hS3 : SlotsOf sl3 0 false .abbrev cur := by rw [← hL3]; exact slots_false hs0 hs2
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .abbrev) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.abbrev = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .abbrev) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.rws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.rws y.x.env.rt p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.rws.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.rws.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.hbS sl3 false .abbrev cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.hbS (sl3.set 2 1#64) true .abbrev cur φc)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, ha_slots_set2W hl3 hS3 hR3 hH3, hφc, hrep, hacc⟩
        · simp only [CutMem, FrameS, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
