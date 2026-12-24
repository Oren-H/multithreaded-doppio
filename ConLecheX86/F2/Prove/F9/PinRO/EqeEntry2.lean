import ConLecheX86.F2.Prove.F9.PinRO.EqeBase2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (node_of_decodeE pack_lo32 decodeE_fvar_view decodeE_sort_view decodeE_const_view decodeE_two_view exitS_tail)
open ConLecheX86.Prove.F9.Exh (exh)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe
open_if_ns ConLecheX86.Prove.F9.PinEq.RO.Eqe ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.PinEq.Eql (setz_val beq_bv beq_bv32 beq_n any2 any_absorb ret_mem tag_eq_of tag32_eq_iff frame_split sub_24_8 toNat_subk join3 ce_rsp ac_eq not_ult below8 rd_tag2 rd_lp2 rd_fields2)

/-! ## Small facts of this region (the tag numbers of a term node, the field units) -/

/-- The tag numbers of the term nodes (this module's copy of the term rows of `tagOf`, tied to it by `rfl`). -/
def tev : NodeE → Nat
  | .bvar _ => 1 | .fvar .. => 2 | .sort _ => 3 | .const .. => 4 | .app .. => 5 | .lam .. => 6
  | .forallE .. => 7 | .letE .. => 8 | .natLit _ => 9 | .strLit _ => 10 | .proj .. => 11

theorem tagOf_e (v : NodeE) : tagOf (.e v) = tev v := by cases v <;> rfl

/-- The F_LPARAM bit read from the header unit itself (`movl (%r15,%rsi,4), %eax; testl $512, %eax`). -/
private theorem rd_lpu {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : (us.getD h 0#32 &&& 512#32 = 0#32) ↔ st.hasLP h = false := by
  have e : BitVec.setWidth 32 (ConLecheX86.Prove.Store.u64At us h) = us.getD h 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have h0 := (us.getD h 0).isLt
    simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.u64At]
    rw [BitVec.toNat_append_eq_mul_add]
    show ((us.getD (h + 1) 0).toNat * 2 ^ 32 + (us.getD h 0).toNat) % 2 ^ 32 = (us.getD h 0).toNat
    omega
  rw [← e]; exact rd_lp2 har hv

/-- `tag_eq_of` at any width of the loaded value. -/
private theorem tag_eq_ofu {n : Nat} {w : BitVec n} {v : ConLecheX86.Model.Node} {c : Nat}
    (hw : BitVec.setWidth 8 w = BitVec.ofNat 8 (tagOf v))
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c) (hc : c < 256) : tagOf v = c := by
  rw [hw] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  have h1 := ConLecheX86.Prove.F10.B3.rd_tagOf_lt v
  omega

/-- A field unit read by `movl c(%r15,%reg,4)`, zero-extended: the unit `J = j` holds `a`. -/
private theorem unit_at {us : List (BitVec 32)} {J j a : Nat} (hJ : J = j) (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : (BitVec.setWidth 64 (us.getD J 0#32)).toNat = a := by
  subst hJ; exact ConLecheX86.F2.Prove.F5.HLB.unit_val hf ha

/-- Two field units compared by `cmpl`: equal iff their fields are. -/
private theorem units_eq_iff {us : List (BitVec 32)} {I J i j a b : Nat} (hI : I = i) (hJ : J = j)
    (hi : us.getD i 0 = BitVec.ofNat 32 a) (hj : us.getD j 0 = BitVec.ofNat 32 b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD I 0#32 = us.getD J 0#32 ↔ a = b := by
  subst hI hJ
  rw [show (0#32 : BitVec 32) = 0 from rfl, hi, hj]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

/-- A field unit below `2 ^ 29` by the machine's compare: its field is. -/
private theorem unit_low {us : List (BitVec 32)} {I i a : Nat} (hI : I = i) (hi : us.getD i 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32)
    (h : (us.getD I 0#32).ult 536870912#32 = true) : a < 2 ^ 29 := by
  subst hI
  rw [show (0#32 : BitVec 32) = 0 from rfl, hi] at h
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  omega

/-- A `cmpl` of two field units that fell to `jne`: the fields differ. -/
private theorem units_ne_of {us : List (BitVec 32)} {I J i j a b : Nat} (hI : I = i) (hJ : J = j)
    (hi : us.getD i 0 = BitVec.ofNat 32 a) (hj : us.getD j 0 = BitVec.ofNat 32 b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (h : (us.getD I 0#32 == us.getD J 0#32) = false) : a ≠ b := fun e => by
  rw [(units_eq_iff hI hJ hi hj ha hb).2 e] at h
  simp at h

/-- A term node that is not 12 bytes (a constant, an fvar, ...) takes at least six units (the handle is
spelled `Nat`, so that the bound is a `Nat` fact for `omega`). -/
private theorem live_big {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {v : NodeE} (hv : st.node? h = some (.e v)) (hs : (Node.e v).small = false) : h + 6 ≤ us.length := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  have h5 := har.len
  have h6 : 6 ≤ ent.node.units := by
    rw [hev]; have := words_e3 v; unfold ConLecheX86.Model.Node.units; split
    · rename_i hsm; rw [hs] at hsm; exact absurd hsm (by decide)
    · omega
  simp only [Handle] at *
  omega

/-- `c(%r15,%r,4)` with `c = 4 i`, a 32-bit read: unit `r + i` of the arena. -/
private theorem rd_u32 {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat + i < us.length) (hc : c = 4 * i) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + BitVec.ofNat 64 c) .W32 (us.getD (r.toNat + i) 0#32) :=
  MemRd.of_words32_ix (c := c) rfl (IxForm.intro B r 4 c) (by omega) (by omega) h hi

/-- `(%r15,%r,4)`, an 8-bit read: the tag byte of unit `r`. -/
private theorem rd_u8 {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + 0#64) .W8 (BitVec.setWidth 8 (us.getD r.toNat 0#32)) :=
  ConLecheX86.Prove.Store.MemRd.of_words32_ix_lowU (c := 0) (w := .W8) rfl (IxForm.intro B r 4 0) rfl rfl h (by decide) hi

variable [XHost]

/-- The access check of a read of `n` bytes at `c(%r15,%r,4)`, inside the arena up to unit `r + i`. -/
private theorem acc_u {B r : BitVec 64} {N : Nat} (c i n : Nat) (h : X86WP.RdOK B (4 * N)) (hi : r.toNat + i < N)
    (hc : c + n ≤ 4 * i + 4) : X86WP.RdOK (B + r * 4#64 + BitVec.ofNat 64 c) n :=
  X86WP.RdOK.within h (by
    have := B.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)

/-! The blocks this region enters by hand, in the function. -/

/-- The block `pin_eqe__lp`. -/
private theorem code_b1 {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt b1 k' := by
  have h := hk
  iterate 22 replace h := X86WP.infix_append_left h
  exact ⟨_, X86WP.infix_append_right h⟩
/-- The block `pin_eqe__const`. -/
private theorem code_b4 {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt b4 k' := by
  have h := hk
  iterate 19 replace h := X86WP.infix_append_left h
  exact ⟨_, X86WP.infix_append_right h⟩
/-- The block `pin_eqe__sort`. -/
private theorem code_b5 {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt b5 k' := by
  have h := hk
  iterate 18 replace h := X86WP.infix_append_left h
  exact ⟨_, X86WP.infix_append_right h⟩
/-- The block `pin_eqe__fvar`. -/
private theorem code_b6 {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt b6 k' := by
  have h := hk
  iterate 17 replace h := X86WP.infix_append_left h
  exact ⟨_, X86WP.infix_append_right h⟩

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : ∀ m < n, (EBX m).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (hl : (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql"))
    (hll : (exh eqllC).Meets 0 (Kraken.Labels.label! "pin_eqll"))
    (x : PArgs Expr) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts n x R ra t).Region ((EBX n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, hal, ⟨⟨hS, hB, hM, hdi, hsi, hwf, har, hmap, hdr, hdp, hlim⟩, hpn⟩,
    ⟨haW, haH, haL, haLim, haM, harea⟩, hrS⟩ := hpre
  obtain ⟨vr, hvr, hnr⟩ := node_of_decodeE hdr
  obtain ⟨vp, hvp, hnp⟩ := node_of_decodeE hdp
  obtain ⟨-, hlr, hW⟩ := live_e hwf har hnr
  obtain ⟨-, hlp, -⟩ := live_e hwf har hnp
  delta Handle at hlr hlp
  have hrw : s.regs.rdi.toBitVec.toNat < x.us.length := by homega
  have hpw : s.regs.rsi.toBitVec.toNat < x.us.length := by homega
  have hrw1 : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by homega
  have hpw1 : s.regs.rsi.toBitVec.toNat + 2 < x.us.length := by homega
  have hr32 : x.r < 2 ^ 32 := by homega
  have hp32 : x.p < 2 ^ 32 := by homega
  simp only [pinC_pre, pcells_def]
  rw [← hS, ← hB, ← hM]
  rw [← hS] at haH haLim
  rw [← hB] at haW
  rw [← hM] at haM
  xstep 3
  ·
    xend
    exact p_exhX (dec := Store.decodeE) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any2 hm)
  refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 0 0 (by xent) hpw rfl)
    (acc_u 0 0 4 haW hpw (by decide)))) X86WP.WrM.reg32 ?_
  xnorm
  xstep 2
  rotate_left
  ·
    xrun hk
    rename_i _ _ hnlp _
    rw [hsi] at hnlp
    have hplp := (rd_lpu har hnp).1 hnlp
    xend
    refine p_retX (dec := Store.decodeE) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun
      rfl ?_ (ret_mem ?_)
    · rw [setz_val, beq_bv hdi hsi, ite_pinEqE hdr]
      simp only [subE_def, se_cut hwf.toWF _ _ hdr hdp hplp, decide_eq_true_eq]
    · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  obtain ⟨k1, hb1⟩ := code_b1 hk
  refine exit_goto_at hb1 (label_head hb1 rfl) rfl ?_
  xstep 1
  refine X86WP.wpS_movzx (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u8 (B := s.regs.r15.toBitVec) (us := x.us) (by xent) hrw)
    (acc_u 0 0 1 haW hrw (by decide))) X86WP.WrM.reg32 ?_
  xnorm
  xrun hk stops ["pin_eql", "pin_eqll", "pin_eqe__const", "pin_eqe__sort", "pin_eqe__fvar"]
  ·
    rename_i hult _ _ heqt h5
    have hge : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by have := not_ult hult; omega
    rw [hsi] at h5
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2 har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.e vp) = 5 := tag_eq_ofu (rd_tag2 har hnp) h5 (by decide)
    have tr : tagOf (.e vr) = 5 := heqt.trans tp
    obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, vr = .app a1 a2 := by
      rw [tagOf_e] at tr; cases vr <;> simp [tev] at tr ⊢
    obtain ⟨b1, b2, rfl⟩ : ∃ b1 b2, vp = .app b1 b2 := by
      rw [tagOf_e] at tp; cases vp <;> simp [tev] at tp ⊢
    xcut .two
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hal,
        ⟨⟨hS, hB, hM, hdi, hsi, hwf, har, hmap, hdr, hdp, hlim⟩, hpn⟩,
        ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩, hrS⟩,
        hge, a1, a2, b1, b2, _, _, hvr, hvp, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [pinC_pre, pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    rename_i hult _ _ heqt _ h7
    have hge : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by have := not_ult hult; omega
    rw [hsi] at h7
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2 har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.e vp) = 7 := tag_eq_ofu (rd_tag2 har hnp) h7 (by decide)
    have tr : tagOf (.e vr) = 7 := heqt.trans tp
    obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, vr = .forallE a1 a2 := by
      rw [tagOf_e] at tr; cases vr <;> simp [tev] at tr ⊢
    obtain ⟨b1, b2, rfl⟩ : ∃ b1 b2, vp = .forallE b1 b2 := by
      rw [tagOf_e] at tp; cases vp <;> simp [tev] at tp ⊢
    xcut .two
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hal,
        ⟨⟨hS, hB, hM, hdi, hsi, hwf, har, hmap, hdr, hdp, hlim⟩, hpn⟩,
        ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩, hrS⟩,
        hge, a1, a2, b1, b2, _, _, hvr, hvp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · simp only [pinC_pre, pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    rename_i hult _ _ heqt _ _ h6
    have hge : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by have := not_ult hult; omega
    rw [hsi] at h6
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2 har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.e vp) = 6 := tag_eq_ofu (rd_tag2 har hnp) h6 (by decide)
    have tr : tagOf (.e vr) = 6 := heqt.trans tp
    obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, vr = .lam a1 a2 := by
      rw [tagOf_e] at tr; cases vr <;> simp [tev] at tr ⊢
    obtain ⟨b1, b2, rfl⟩ : ∃ b1 b2, vp = .lam b1 b2 := by
      rw [tagOf_e] at tp; cases vp <;> simp [tev] at tp ⊢
    xcut .two
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hal,
        ⟨⟨hS, hB, hM, hdi, hsi, hwf, har, hmap, hdr, hdp, hlim⟩, hpn⟩,
        ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩, hrS⟩,
        hge, a1, a2, b1, b2, _, _, hvr, hvp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · simp only [pinC_pre, pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    rename_i _ _ _ heqt _ _ _ h4
    rw [hsi] at h4
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2 har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.e vp) = 4 := tag_eq_ofu (rd_tag2 har hnp) h4 (by decide)
    have tr : tagOf (.e vr) = 4 := heqt.trans tp
    obtain ⟨c1, l1, rfl⟩ : ∃ c l, vr = .const c l := by
      rw [tagOf_e] at tr; cases vr <;> simp [tev] at tr ⊢
    obtain ⟨c2, l2, rfl⟩ : ∃ c l, vp = .const c l := by
      rw [tagOf_e] at tp; cases vp <;> simp [tev] at tp ⊢
    have hlr6 := live_big hwf har hnr rfl
    have hlp6 := live_big hwf har hnp rfl
    have hrw3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by homega
    have hpw3 : s.regs.rsi.toBitVec.toNat + 3 < x.us.length := by homega
    obtain ⟨_, _, -, hc1, hl1, -, -⟩ := decodeE_const_view hvr hdr
    obtain ⟨_, _, -, hc2, hl2, -, -⟩ := decodeE_const_view hvp hdp
    obtain ⟨vs, vs', hvs, hvs', -, hiff⟩ := se_const hwf.toWF x.np (x.nr.map .param) hdr hdp hvr hvp
    have hfr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = pack c1 l1 := rd_fields2 har hnr
    have hfp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = pack c2 l2 := rd_fields2 har hnp
    obtain ⟨hur1, hur2⟩ := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfr (by homega) (by homega)
    obtain ⟨hup1, hup2⟩ := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfp (by homega) (by homega)
    obtain ⟨k4, hb4⟩ := code_b4 hk
    refine exit_goto_at hb4 (label_head hb4 rfl) rfl ?_
    xstep 1
    refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 8 2 (by xent) hrw1 rfl)
      (acc_u 8 2 4 haW hrw1 (by decide)))) X86WP.WrM.reg32 ?_
    xnorm
    refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 8 2 (by xent) hpw1 rfl)
      (acc_u 8 2 4 haW hpw1 (by decide)))) ?_
    xnorm
    xstep 1
    rotate_left
    ·
      refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 12 3 (by xent) hrw3 rfl)
        (acc_u 12 3 4 haW hrw3 (by decide)))) X86WP.WrM.reg32 ?_
      xnorm
      refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 12 3 (by xent) hpw3 rfl)
        (acc_u 12 3 4 haW hpw3 (by decide)))) X86WP.WrM.reg32 ?_
      xnorm
      xrun hk stops ["pin_eql", "pin_eqll"]
      rename_i hnm
      have hnm' : c1 = c2 :=
        (units_eq_iff (by homega) (by homega) hur1 hup1 (by homega) (by homega)).1 hnm
      refine p_tailX (meets_belowX hll (l2 + 1)) (x' := x.re l1 l2 vs vs') ?_ (pcells_re x l1 l2 vs vs') hsp hal hdf
        hsaved hkept hun ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, hvs, hvs', hlim⟩, Nat.lt_succ_self _⟩
        ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩ ?_
      · rw [pcells_re]; simp only [pcells_def]; rw [hsp, ← hS, ← hB, ← hM]; exact SepProp.entails_refl _
      · exact unit_at (a := l1) (by homega) hur2 (by homega)
      · exact unit_at (a := l2) (by homega) hup2 (by homega)
      · show x.st.pinEqLs l1 (subLs x.np x.nr vs') = x.st.pinEqE x.r (subE x.np x.nr x.ep)
        rw [Bool.eq_iff_iff, pinEqLs_iff _ hvs, pinEqE_iff _ hdr]
        exact ⟨fun h => hiff.2 ⟨hnm', h⟩, fun h => (hiff.1 h).2⟩
    ·
      xrun hk
      rename_i hnm _
      have hne : ¬ x.er = subE x.np x.nr x.ep := fun h =>
        units_ne_of (by homega) (by homega) hur1 hup1 (by homega) (by homega) hnm (hiff.1 h).1
      xend
      refine p_retX (dec := Store.decodeE) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun
        rfl ?_ (ret_mem ?_)
      · rw [ite_pinEqE hdr]; simp only [subE_def] at hne ⊢; simp only [hne, ite_false]
      · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    rename_i _ _ _ heqt _ _ _ _ h3
    rw [hsi] at h3
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2 har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.e vp) = 3 := tag_eq_ofu (rd_tag2 har hnp) h3 (by decide)
    have tr : tagOf (.e vr) = 3 := heqt.trans tp
    obtain ⟨u1, rfl⟩ : ∃ u, vr = .sort u := by
      rw [tagOf_e] at tr; cases vr <;> simp [tev] at tr ⊢
    obtain ⟨u2, rfl⟩ : ∃ u, vp = .sort u := by
      rw [tagOf_e] at tp; cases vp <;> simp [tev] at tp ⊢
    obtain ⟨_, -, hu1, -⟩ := decodeE_sort_view hvr hdr
    obtain ⟨_, -, hu2, -⟩ := decodeE_sort_view hvp hdp
    obtain ⟨g1, g2, hg1, hg2, -, hiff⟩ := se_sort x.np (x.nr.map .param) hdr hdp hvr hvp
    have hfr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = pack u1 0 := rd_fields2 har hnr
    have hfp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = pack u2 0 := rd_fields2 har hnp
    obtain ⟨k5, hb5⟩ := code_b5 hk
    refine exit_goto_at hb5 (label_head hb5 rfl) rfl ?_
    xstep 1
    refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 8 2 (by xent) hrw1 rfl)
      (acc_u 8 2 4 haW hrw1 (by decide)))) X86WP.WrM.reg32 ?_
    xnorm
    refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 8 2 (by xent) hpw1 rfl)
      (acc_u 8 2 4 haW hpw1 (by decide)))) X86WP.WrM.reg32 ?_
    xnorm
    xrun hk stops ["pin_eql", "pin_eqll"]
    refine p_tailX (meets_belowX hl (u2 + 1)) (x' := x.re u1 u2 g1 g2) ?_ (pcells_re x u1 u2 g1 g2) hsp hal hdf
      hsaved hkept hun ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, hg1, hg2, hlim⟩, Nat.lt_succ_self _⟩
      ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩ ?_
    · rw [pcells_re]; simp only [pcells_def]; rw [hsp, ← hS, ← hB, ← hM]; exact SepProp.entails_refl _
    · exact unit_at (a := u1) (by homega) (ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfr (by homega) (by decide)).1 (by homega)
    · exact unit_at (a := u2) (by homega) (ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfp (by homega) (by decide)).1 (by homega)
    · show x.st.pinEqL u1 (subL x.np x.nr g2) = x.st.pinEqE x.r (subE x.np x.nr x.ep)
      rw [Bool.eq_iff_iff, pinEqL_iff _ hg1, pinEqE_iff _ hdr]
      exact hiff.symm
  ·
    rename_i _ _ _ heqt _ _ _ _ _ h2
    rw [hsi] at h2
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2 har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.e vp) = 2 := tag_eq_ofu (rd_tag2 har hnp) h2 (by decide)
    have tr : tagOf (.e vr) = 2 := heqt.trans tp
    obtain ⟨i1, y1, rfl⟩ : ∃ i y, vr = .fvar i y := by
      rw [tagOf_e] at tr; cases vr <;> simp [tev] at tr ⊢
    obtain ⟨i2, y2, rfl⟩ : ∃ i y, vp = .fvar i y := by
      rw [tagOf_e] at tp; cases vp <;> simp [tev] at tp ⊢
    have hlr6 := live_big hwf har hnr rfl
    have hlp6 := live_big hwf har hnp rfl
    have hrw3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by homega
    have hpw3 : s.regs.rsi.toBitVec.toNat + 3 < x.us.length := by homega
    obtain ⟨_, -, hy1, -⟩ := decodeE_fvar_view hvr hdr
    obtain ⟨_, -, hy2, -⟩ := decodeE_fvar_view hvp hdp
    obtain ⟨e1, e2, he1, he2, hb2, hfw, hbw⟩ := se_fvar hwf.toWF x.np (x.nr.map .param) hdr hdp hvr hvp
    have hfr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = pack i1 y1 := rd_fields2 har hnr
    have hfp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = pack i2 y2 := rd_fields2 har hnp
    have hi1 := fvar_fits hwf.toWF hnr
    have hi2 := fvar_fits hwf.toWF hnp
    obtain ⟨hur1, hur2⟩ := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfr hi1 (by homega)
    obtain ⟨hup1, hup2⟩ := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfp hi2 (by homega)
    obtain ⟨k6, hb6⟩ := code_b6 hk
    refine exit_goto_at hb6 (label_head hb6 rfl) rfl ?_
    xstep 1
    refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 8 2 (by xent) hrw1 rfl)
      (acc_u 8 2 4 haW hrw1 (by decide)))) X86WP.WrM.reg32 ?_
    xnorm
    refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 8 2 (by xent) hpw1 rfl)
      (acc_u 8 2 4 haW hpw1 (by decide)))) ?_
    xnorm
    xstep 1
    rotate_left
    xstep 2
    ·
      xend
      exact p_exhX (dec := Store.decodeE) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any2 hm)
    ·
      refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 12 3 (by xent) hrw3 rfl)
        (acc_u 12 3 4 haW hrw3 (by decide)))) X86WP.WrM.reg32 ?_
      xnorm
      refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp (rd_u32 (B := s.regs.r15.toBitVec) (us := x.us) 12 3 (by xent) hpw3 rfl)
        (acc_u 12 3 4 haW hpw3 (by decide)))) X86WP.WrM.reg32 ?_
      xnorm
      xrun hk stops ["pin_eql", "pin_eqll"]
      rename_i hix hlow
      have hlow' : i1 < 2 ^ 29 := unit_low (by homega) hur1 hi1 hlow
      have hix' : i1 = i2 := (units_eq_iff (by homega) (by homega) hur1 hup1 hi1 hi2).1 hix
      refine p_tailX (ih x.p hpn) (x' := { x with r := y1, p := y2, er := e1, ep := e2 }) ?_ rfl hsp hal hdf
        hsaved hkept hun ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, he1, he2, hlim⟩, hb2⟩
        ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩ ?_
      · simp only [pcells_def]; rw [hsp, ← hS, ← hB, ← hM]; exact SepProp.entails_refl _
      · exact unit_at (a := y1) (by homega) hur2 (by homega)
      · exact unit_at (a := y2) (by homega) hup2 (by homega)
      · show x.st.pinEqE y1 (subE x.np x.nr e2) = x.st.pinEqE x.r (subE x.np x.nr x.ep)
        rw [Bool.eq_iff_iff, pinEqE_iff _ he1, pinEqE_iff _ hdr]
        exact ⟨fun h => hbw hlow' hix' h, fun h => (hfw h).2⟩
    ·
      xrun hk
      rename_i hix _
      have hne : ¬ x.er = subE x.np x.nr x.ep := fun h =>
        units_ne_of (by homega) (by homega) hur1 hup1 hi1 hi2 hix (hfw h).1
      xend
      refine p_retX (dec := Store.decodeE) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun
        rfl ?_ (ret_mem ?_)
      · rw [ite_pinEqE hdr]; simp only [subE_def] at hne ⊢; simp only [hne, ite_false]
      · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    xend
    exact p_exhX (dec := Store.decodeE) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any2 hm)
  ·
    rename_i _ _ _ htag _
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2 har hnp] at htag
    have ht : tagOf (.e vr) ≠ tagOf (.e vp) := by
      intro h; rw [h] at htag; simp at htag
    have hne := se_ne_of_tag x.np (x.nr.map .param) hdr hdp hvr hvp ht
    xend
    refine p_retX (dec := Store.decodeE) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun
      rfl ?_ (ret_mem ?_)
    · rw [ite_pinEqE hdr]; simp only [subE_def, hne, ite_false]
    · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm

end ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe
