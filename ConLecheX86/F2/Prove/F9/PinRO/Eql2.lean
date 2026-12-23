import ConLecheX86.F2.Prove.F9.PinRO.EqeBase2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (rd_lp rd_tag rd_fields rd_live node_of_decodeL tag8_eq_iff pack_lo32 pack_hi32
  decodeL_param_view)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq.RO.Eql
open_if_ns ConLecheX86.Prove.F9.PinEq.RO.Eql ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.PinEq.Eql
open ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe (p_retX p_exhX p_tailX meets_belowX)
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

variable [XHost]

abbrev CB (n : Nat) := pinBelow Store.decodeL Store.pinEqL subL n

inductive Cut | entry | pj

/-- What the scan keeps of the entry. -/
def PK (n : Nat) (x : PArgs Level) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ eqlC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rdx.toBitVec = x.M ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ MapOK x.st x.hs x.lw x.aP x.oR x.lp x.lr x.np x.nr ∧
  x.st.decodeL x.r = some x.er ∧ x.st.decodeL x.p = some x.ep ∧ x.lo.toNat + 48 ≤ x.lim.toNat ∧ x.p < n

/-- The parameter case: both nodes `param`, their names in `rdi` (record) and `rsi` (pin), `k` in `rcx`, `LP` in
`r8`. -/
def PV (x : PArgs Level) (s : MachineData) (a b : Nat) : Prop :=
  x.st.viewL? x.r = some (.param a) ∧ x.st.viewL? x.p = some (.param b) ∧
  s.regs.rdi.toBitVec.toNat = a ∧ s.regs.rsi.toBitVec.toNat = b ∧
  s.regs.rcx.toBitVec = BitVec.ofNat 64 x.lp.length ∧
  s.regs.r8.toBitVec = x.S + 8192#64 + BitVec.ofNat 64 (4 * x.aP)

def cuts (n : Nat) (x : PArgs Level) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pin_eql"
    | .pj => "pin_eql__pj"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (CB n).args x s ∧ eqlC.acc x s ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8
    | .pj => fun s => PK n x t s ∧ ∃ a b, PV x s a b ∧ s.regs.rax.toBitVec.toNat ≤ x.lp.length ∧
        ∀ j (hj : j < x.lp.length), j < s.regs.rax.toBitVec.toNat → x.lp[j] ≠ b
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (eqlC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .pj => fun s => x.lp.length + 1 - s.regs.rax.toBitVec.toNat

omit [XHost] in
/-- A field unit read by `movl c(%r15,%reg,4)`, zero-extended: the unit `J = j` holds `a`. -/
theorem unit_at {us : List (BitVec 32)} {J j a : Nat} (hJ : J = j) (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : (BitVec.setWidth 64 (us.getD J 0#32)).toNat = a := by
  subst hJ; exact ConLecheX86.F2.Prove.F5.HLB.unit_val hf ha

omit [XHost] in
/-- The low unit of a packed field word, read by `movl c(%r15,%reg,4)`: unit `J = j` holds `a`. -/
theorem unit_lo {us : List (BitVec 32)} {J j a b : Nat} (hJ : J = j)
    (hf : ConLecheX86.Prove.Store.u64At us j = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD J 0#32)).toNat = a :=
  unit_at hJ (ConLecheX86.F2.Prove.F5.HLB.u64At_pack hf ha hb).1 ha

omit [XHost] in
/-- The high unit of a packed field word: unit `J = j + 1` holds `b`. -/
theorem unit_hi {us : List (BitVec 32)} {J j a b : Nat} (hJ : J = j + 1)
    (hf : ConLecheX86.Prove.Store.u64At us j = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD J 0#32)).toNat = b :=
  unit_at hJ (ConLecheX86.F2.Prove.F5.HLB.u64At_pack hf ha hb).2 hb

theorem cbx_pre (m : Nat) (x : PArgs Level) (t : MachineData) :
    (exh (CB m)).pre x t = PCells x t.regs.rsp.toBitVec := rfl
theorem cbx_post (m : Nat) (x : PArgs Level) (t s : MachineData) :
    (exh (CB m)).post x t s = PCells x t.regs.rsp.toBitVec := rfl

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 4000000 in
theorem r_entryX {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : ∀ m < n, (exh (CB m)).Meets 0 (Kraken.Labels.label! "pin_eql")) (x : PArgs Level) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts n x R ra t).Region ((exh (CB n)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, hal, ⟨⟨hS, hB, hM, hdi, hsi, hwf, har, hmap, hdr, hdp, hlim⟩, hpn⟩,
    ⟨haW, haH, haL, haLim, haM, harea⟩, hrS⟩ := hpre
  obtain ⟨vr, hvr, hnr⟩ := node_of_decodeL hdr
  obtain ⟨vp, hvp, hnp⟩ := node_of_decodeL hdp
  obtain ⟨-, hlr, hW⟩ := live_l hwf har hnr
  obtain ⟨-, hlp, -⟩ := live_l hwf har hnp
  delta Handle at hlr hlp
  have hrw : s.regs.rdi.toBitVec.toNat < x.us.length := by homega
  have hpw : s.regs.rsi.toBitVec.toNat < x.us.length := by homega
  have hrw1 : s.regs.rdi.toBitVec.toNat + 1 < x.us.length := by homega
  have hpw1 : s.regs.rsi.toBitVec.toNat + 1 < x.us.length := by homega
  have hr32 : x.r < 2 ^ 32 := by homega
  have hp32 : x.p < 2 ^ 32 := by homega
  have hkl : x.lp.length < 2 ^ 60 := by have := hmap.lp_in; have := hmap.hs_lt; omega
  simp only [pinC_pre, pcells_def]
  rw [← hS, ← hB, ← hM]
  rw [← hS] at haH haLim
  rw [← hB] at haW
  rw [← hM] at haM
  xrun hk
  ·
    xend
    exact p_exhX (dec := Store.decodeL) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any2 hm)
  ·
    rename_i _ _ hnlp _
    rw [hsi] at hnlp
    have hplp := (rd_lp2 har hnp).1 hnlp
    xend
    refine p_retX (dec := Store.decodeL) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun rfl ?_ (ret_mem ?_)
    · rw [setz_val, beq_bv hdi hsi, ite_pinEqL hdr]
      simp only [subL_def, sl_cut hwf.toWF _ _ hdr hdp hplp, decide_eq_true_eq]
    · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    xend
    exact p_exhX (dec := Store.decodeL) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any2 hm)
  ·
    rename_i _ _ _ htag _
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2q har hnp] at htag
    have ht : tagOf (.l vr) ≠ tagOf (.l vp) := by
      intro h; rw [h] at htag; simp at htag
    have hne := sl_ne_of_tag x.np x.nr hdr hdp hvr hvp ht
    xend
    refine p_retX (dec := Store.decodeL) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun rfl ?_ (ret_mem ?_)
    · rw [ite_pinEqL hdr]; simp only [subL_def, hne, ite_false]
    · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    rename_i _ _ hplp heqt h20 _
    rw [hsi] at hplp h20
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2q har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.l vp) = 20 := tag_eq_of (rd_tag2q har hnp) h20 (by decide)
    have tr : tagOf (.l vr) = 20 := heqt.trans tp
    obtain ⟨a, rfl⟩ : ∃ a, vr = .param a := by
      rw [tagOf_l] at tr; cases vr <;> simp [tlv] at tr ⊢
    obtain ⟨b, rfl⟩ : ∃ b, vp = .param b := by
      rw [tagOf_l] at tp; cases vp <;> simp [tlv] at tp ⊢
    have hfr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = pack a 0 := rd_fields2 har hnr
    have hfp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = pack b 0 := rd_fields2 har hnp
    obtain ⟨_, -, hab, -⟩ := decodeL_param_view hvr hdr
    obtain ⟨_, -, hbb, -⟩ := decodeL_param_view hvp hdp
    have hUa : a < 2 ^ 32 := by homega
    have hUb : b < 2 ^ 32 := by homega
    xcut .pj
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hal, ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩, hrS,
        hS, hB, hM, hwf, har, hmap, hdr, hdp, hlim, hpn⟩, a, b, ⟨hvr, hvp, ?_, ?_, rfl, ?_⟩, by simp, ?_⟩
      · exact unit_lo (by first | (rw [hdi]; done) | homega) hfr hUa (by decide)
      · exact unit_lo (by first | (rw [hsi]; done) | homega) hfp hUb (by decide)
      · show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * x.aP) = _
        rw [hS]
      · intro j _ hj; simp at hj
    · simp only [pinC_pre, pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
    · show x.lp.length + 1 - 0 < 2 ^ 64; omega
  ·
    rename_i _ _ hplp heqt _ h17
    rw [hsi] at hplp h17
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2q har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.l vp) = 17 := tag_eq_of (rd_tag2q har hnp) h17 (by decide)
    have tr : tagOf (.l vr) = 17 := heqt.trans tp
    obtain ⟨a, rfl⟩ : ∃ a, vr = .succ a := by
      rw [tagOf_l] at tr; cases vr <;> simp [tlv] at tr ⊢
    obtain ⟨b, rfl⟩ : ∃ b, vp = .succ b := by
      rw [tagOf_l] at tp; cases vp <;> simp [tlv] at tp ⊢
    obtain ⟨ua, ub, hua, hub, hbp, hiff⟩ := sl_succ x.np (x.nr.map .param) hdr hdp hvr hvp
    have hfr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = pack a 0 := rd_fields2 har hnr
    have hfp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = pack b 0 := rd_fields2 har hnp
    obtain ⟨_, -, hna⟩ := node_of_decodeL hua
    obtain ⟨_, -, hnb⟩ := node_of_decodeL hub
    obtain ⟨-, hla, -⟩ := live_l hwf har hna
    obtain ⟨-, hlb, -⟩ := live_l hwf har hnb
    have hUa : a < 2 ^ 32 := by homega
    have hUb : b < 2 ^ 32 := by homega
    refine p_tailX (ih x.p hpn) (x' := { x with r := a, p := b, er := ua, ep := ub }) ?_ rfl hsp hal hdf hsaved
      hkept hun ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, hua, hub, hlim⟩, hbp⟩
      ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩ ?_
    · simp only [pcells_def]; rw [hsp, ← hS, ← hB, ← hM]; exact SepProp.entails_refl _
    · exact unit_lo (by first | (rw [hdi]; done) | homega) hfr hUa (by decide)
    · exact unit_lo (by first | (rw [hsi]; done) | homega) hfp hUb (by decide)
    · show x.st.pinEqL a (subL x.np x.nr ub) = x.st.pinEqL x.r (subL x.np x.nr x.ep)
      rw [Bool.eq_iff_iff, pinEqL_iff _ hua, pinEqL_iff _ hdr]
      exact hiff.symm
  ·
    rename_i hult _ hplp heqt _ _ h18
    have hge : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by have := not_ult hult; omega
    obtain ⟨hfR, hfW⟩ := harea.guard (slack := 48) hge
    rw [hsi] at hplp h18
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2q har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.l vp) = 18 := tag_eq_of (rd_tag2q har hnp) h18 (by decide)
    have tr : tagOf (.l vr) = 18 := heqt.trans tp
    obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, vr = .max a1 a2 := by
      rw [tagOf_l] at tr; cases vr <;> simp [tlv] at tr ⊢
    obtain ⟨b1, b2, rfl⟩ : ∃ b1 b2, vp = .max b1 b2 := by
      rw [tagOf_l] at tp; cases vp <;> simp [tlv] at tp ⊢
    obtain ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, hb1, hb2, hiff⟩ :=
      sl_two x.np (x.nr.map .param) hdr hdp hvr hvp (Or.inl ⟨rfl, rfl⟩)
    have hfr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = pack a1 a2 := rd_fields2 har hnr
    have hfp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = pack b1 b2 := rd_fields2 har hnp
    have hb32 : ∀ {h : Nat} {u : Level}, x.st.decodeL h = some u → h + 6 ≤ x.us.length := by
      intro h u hu
      obtain ⟨_, -, hn⟩ := node_of_decodeL hu
      exact (live_l hwf har hn).2.1
    have ha1 := hb32 hu1; have ha2 := hb32 hu2; have hb1' := hb32 hw1; have hb2' := hb32 hw2
    have hUa1 : a1 < 2 ^ 32 := by homega
    have hUa2 : a2 < 2 ^ 32 := by homega
    have hUb1 : b1 < 2 ^ 32 := by homega
    have hUb2 : b2 < 2 ^ 32 := by homega
    have hT32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [← hsp, frame_split hT32]
    xstep 5
    xcallHe (ih x.p hpn) with ({ x with r := a1, p := b1, er := u1, ep := w1 } : PArgs Level) (frame := F)
    case hd => omega
    case hmem =>
      rw [cbx_pre]; simp only [pcells_def]
      rw [ce_rsp, X86WP.get64_rsp]
      dsimp only
      rw [sub_24_8 (by omega), memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS, ← hM]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      rw [toNat_subk (a := 24) (by omega)]; omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, hu1, hw1, hlim⟩, hb1⟩
      · exact unit_lo (by first | (rw [hdi]; done) | homega) hfr hUa1 hUa2
      · exact unit_lo (by first | (rw [hsi]; done) | homega) hfp hUb1 hUb2
    case hacc =>
      refine ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, ?_⟩
      rw [ce_rsp]
      show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [sub_24_8 (by omega)]
      exact harea.below (n := 32) (by omega)
    case hstk =>
      rw [X86WP.get64_rsp]
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [sub_24_8 (by omega)]
      exact (harea.below (n := 32) (by omega)).guard (slack := 0) (by rw [toNat_subk (by omega)]; omega)
    case hend =>
      intro ra' a' s'' hend hm'
      refine X86WP.Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend.1
        (hsaved.2.2.2.2.1) (hsaved.2.2.2.2.2) hkept, hend.2⟩, ?_⟩))
      exact any_absorb (any_absorb (any_absorb (any_absorb hm')))
    case hret =>
      intro s'' hres
      have hr1 : s''.regs.rax.toBitVec = if x.st.pinEqL a1 (subL x.np x.nr w1) then 1#64 else 0#64 := hres.1
      have hr10 : s''.regs.r10 = s.regs.r10 := hres.2.1
      have hr11 : s''.regs.r11 = s.regs.r11 := hres.2.2
      rw [ite_pinEqL hu1] at hr1
      rw [cbx_post]; simp only [pcells_def]
      rw [ce_rsp, X86WP.get64_rsp, ac_eq]
      dsimp only
      rw [sub_24_8 (by omega), memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS, ← hM]
      xrun hk
      ·
        rename_i hnz
        have h1 : u1 = subL x.np x.nr w1 := by
          by_cases hn : u1 = subL x.np x.nr w1
          · exact hn
          · have e : (if u1 = subL x.np x.nr w1 then (1#64 : BitVec 64) else 0#64) = 0#64 := by simp [hn]
            rw [e] at hr1; rw [hr1] at hnz; simp at hnz
        refine p_tailX (ih x.p hpn) (x' := { x with r := a2, p := b2, er := u2, ep := w2 }) ?_ rfl hsp hal rfl
          hsaved hkept ⟨hr10.trans hun.1, hr11.trans hun.2⟩ ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, hu2, hw2, hlim⟩, hb2⟩
          ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩ ?_
        · dsimp only; simp only [pcells_def]; rw [← hS, ← hB, ← hM]
          exact SepProp.entails_trans (by xent) (join3 (v1 := s.regs.rdx.toBitVec) (v2 := s.regs.rsi.toBitVec)
            (v3 := s.regs.rdi.toBitVec) hT32)
        · exact unit_hi (by first | (rw [hdi]; done) | homega) hfr hUa1 hUa2
        · exact unit_hi (by first | (rw [hsi]; done) | homega) hfp hUb1 hUb2
        · show x.st.pinEqL a2 (subL x.np x.nr w2) = x.st.pinEqL x.r (subL x.np x.nr x.ep)
          rw [Bool.eq_iff_iff, pinEqL_iff _ hu2, pinEqL_iff _ hdr]
          exact ⟨fun h => hiff.2 ⟨h1, h⟩, fun h => (hiff.1 h).2⟩
      ·
        rename_i hz
        have h1 : ¬ u1 = subL x.np x.nr w1 := by
          intro hy
          have e : (if u1 = subL x.np x.nr w1 then (1#64 : BitVec 64) else 0#64) = 1#64 := by simp [hy]
          rw [e] at hr1; rw [hr1] at hz; simp at hz
        have hne : ¬ x.er = subL x.np x.nr x.ep := fun h => h1 (hiff.1 h).1
        xend
        refine p_retX (dec := Store.decodeL) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
          ⟨hr10.trans hun.1, hr11.trans hun.2⟩ hr1 ?_ (ret_mem ?_)
        · rw [ite_pinEqL hdr]; simp only [subL_def, h1, hne, ite_false]
        · rw [← hsp]; simp only [pcells_def]; rw [← hS, ← hB, ← hM]
          exact SepProp.Satisfies.mono (SepProp.entails_trans (by xent) (join3 (v1 := s.regs.rdx.toBitVec)
            (v2 := s.regs.rsi.toBitVec) (v3 := s.regs.rdi.toBitVec) hT32)) hm
  ·
    rename_i hult _ hplp heqt _ _ _ h19
    have hge : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by have := not_ult hult; omega
    obtain ⟨hfR, hfW⟩ := harea.guard (slack := 48) hge
    rw [hsi] at hplp h19
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2q har hnp, tag32_eq_iff] at heqt
    have tp : tagOf (.l vp) = 19 := tag_eq_of (rd_tag2q har hnp) h19 (by decide)
    have tr : tagOf (.l vr) = 19 := heqt.trans tp
    obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, vr = .imax a1 a2 := by
      rw [tagOf_l] at tr; cases vr <;> simp [tlv] at tr ⊢
    obtain ⟨b1, b2, rfl⟩ : ∃ b1 b2, vp = .imax b1 b2 := by
      rw [tagOf_l] at tp; cases vp <;> simp [tlv] at tp ⊢
    obtain ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, hb1, hb2, hiff⟩ :=
      sl_two x.np (x.nr.map .param) hdr hdp hvr hvp (Or.inr ⟨rfl, rfl⟩)
    have hfr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = pack a1 a2 := rd_fields2 har hnr
    have hfp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = pack b1 b2 := rd_fields2 har hnp
    have hb32 : ∀ {h : Nat} {u : Level}, x.st.decodeL h = some u → h + 6 ≤ x.us.length := by
      intro h u hu
      obtain ⟨_, -, hn⟩ := node_of_decodeL hu
      exact (live_l hwf har hn).2.1
    have ha1 := hb32 hu1; have ha2 := hb32 hu2; have hb1' := hb32 hw1; have hb2' := hb32 hw2
    have hUa1 : a1 < 2 ^ 32 := by homega
    have hUa2 : a2 < 2 ^ 32 := by homega
    have hUb1 : b1 < 2 ^ 32 := by homega
    have hUb2 : b2 < 2 ^ 32 := by homega
    have hT32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [← hsp, frame_split hT32]
    xstep 5
    xcallHe (ih x.p hpn) with ({ x with r := a1, p := b1, er := u1, ep := w1 } : PArgs Level) (frame := F)
    case hd => omega
    case hmem =>
      rw [cbx_pre]; simp only [pcells_def]
      rw [ce_rsp, X86WP.get64_rsp]
      dsimp only
      rw [sub_24_8 (by omega), memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS, ← hM]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      rw [toNat_subk (a := 24) (by omega)]; omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, hu1, hw1, hlim⟩, hb1⟩
      · exact unit_lo (by first | (rw [hdi]; done) | homega) hfr hUa1 hUa2
      · exact unit_lo (by first | (rw [hsi]; done) | homega) hfp hUb1 hUb2
    case hacc =>
      refine ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, ?_⟩
      rw [ce_rsp]
      show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [sub_24_8 (by omega)]
      exact harea.below (n := 32) (by omega)
    case hstk =>
      rw [X86WP.get64_rsp]
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [sub_24_8 (by omega)]
      exact (harea.below (n := 32) (by omega)).guard (slack := 0) (by rw [toNat_subk (by omega)]; omega)
    case hend =>
      intro ra' a' s'' hend hm'
      refine X86WP.Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend.1
        (hsaved.2.2.2.2.1) (hsaved.2.2.2.2.2) hkept, hend.2⟩, ?_⟩))
      exact any_absorb (any_absorb (any_absorb (any_absorb hm')))
    case hret =>
      intro s'' hres
      have hr1 : s''.regs.rax.toBitVec = if x.st.pinEqL a1 (subL x.np x.nr w1) then 1#64 else 0#64 := hres.1
      have hr10 : s''.regs.r10 = s.regs.r10 := hres.2.1
      have hr11 : s''.regs.r11 = s.regs.r11 := hres.2.2
      rw [ite_pinEqL hu1] at hr1
      rw [cbx_post]; simp only [pcells_def]
      rw [ce_rsp, X86WP.get64_rsp, ac_eq]
      dsimp only
      rw [sub_24_8 (by omega), memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS, ← hM]
      xrun hk
      ·
        rename_i hnz
        have h1 : u1 = subL x.np x.nr w1 := by
          by_cases hn : u1 = subL x.np x.nr w1
          · exact hn
          · have e : (if u1 = subL x.np x.nr w1 then (1#64 : BitVec 64) else 0#64) = 0#64 := by simp [hn]
            rw [e] at hr1; rw [hr1] at hnz; simp at hnz
        refine p_tailX (ih x.p hpn) (x' := { x with r := a2, p := b2, er := u2, ep := w2 }) ?_ rfl hsp hal rfl
          hsaved hkept ⟨hr10.trans hun.1, hr11.trans hun.2⟩ ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, hu2, hw2, hlim⟩, hb2⟩
          ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩ ?_
        · dsimp only; simp only [pcells_def]; rw [← hS, ← hB, ← hM]
          exact SepProp.entails_trans (by xent) (join3 (v1 := s.regs.rdx.toBitVec) (v2 := s.regs.rsi.toBitVec)
            (v3 := s.regs.rdi.toBitVec) hT32)
        · exact unit_hi (by first | (rw [hdi]; done) | homega) hfr hUa1 hUa2
        · exact unit_hi (by first | (rw [hsi]; done) | homega) hfp hUb1 hUb2
        · show x.st.pinEqL a2 (subL x.np x.nr w2) = x.st.pinEqL x.r (subL x.np x.nr x.ep)
          rw [Bool.eq_iff_iff, pinEqL_iff _ hu2, pinEqL_iff _ hdr]
          exact ⟨fun h => hiff.2 ⟨h1, h⟩, fun h => (hiff.1 h).2⟩
      ·
        rename_i hz
        have h1 : ¬ u1 = subL x.np x.nr w1 := by
          intro hy
          have e : (if u1 = subL x.np x.nr w1 then (1#64 : BitVec 64) else 0#64) = 1#64 := by simp [hy]
          rw [e] at hr1; rw [hr1] at hz; simp at hz
        have hne : ¬ x.er = subL x.np x.nr x.ep := fun h => h1 (hiff.1 h).1
        xend
        refine p_retX (dec := Store.decodeL) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
          ⟨hr10.trans hun.1, hr11.trans hun.2⟩ hr1 ?_ (ret_mem ?_)
        · rw [ite_pinEqL hdr]; simp only [subL_def, h1, hne, ite_false]
        · rw [← hsp]; simp only [pcells_def]; rw [← hS, ← hB, ← hM]
          exact SepProp.Satisfies.mono (SepProp.entails_trans (by xent) (join3 (v1 := s.regs.rdx.toBitVec)
            (v2 := s.regs.rsi.toBitVec) (v3 := s.regs.rdi.toBitVec) hT32)) hm

set_option maxHeartbeats 4000000 in
theorem r_pjX {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : PArgs Level) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((exh (CB n)).Outcome 0 x R ra t) .pj := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hal, ⟨haW, haH, haL, haLim, haM, harea⟩, hrS, hS, hB, hM, hwf, har, hmap,
    hdr, hdp, hlim, hpn⟩, a, b, ⟨hvr, hvp, hdi, hsi, hcx, hr8⟩, hle, hnot⟩ := hpre
  obtain ⟨_, -, hnr⟩ := node_of_decodeL hdr
  obtain ⟨_, -, hnp⟩ := node_of_decodeL hdp
  obtain ⟨-, hlr, hW⟩ := live_l hwf har hnr
  obtain ⟨-, hlp, -⟩ := live_l hwf har hnp
  obtain ⟨_, -, har', -⟩ := decodeL_param_view hvr hdr
  obtain ⟨_, -, hbp', -⟩ := decodeL_param_view hvp hdp
  have ha32 : a < 2 ^ 32 := by homega
  have hb32 : b < 2 ^ 32 := by homega
  have hkl : x.lp.length < 2 ^ 60 := by have := hmap.lp_in; have := hmap.hs_lt; omega
  have hlpin := hmap.lp_in
  have hhs := hmap.hs_lt
  have hlen := hmap.len
  have hdl : (x.hs.drop x.aP).length = x.hs.length - x.aP := List.length_drop
  simp only [pinC_pre, pcells_def]
  rw [← hM, hs_split' (aP := x.aP) (hs := x.hs) (by omega), ← hr8]
  rw [← hM] at haM
  xrun hk
  ·
    rename_i hne
    have hlt : s.regs.rax.toBitVec.toNat < x.lp.length := by
      rcases Nat.lt_or_ge s.regs.rax.toBitVec.toNat x.lp.length with h | h
      · exact h
      · exfalso
        have e : s.regs.rax.toBitVec = s.regs.rcx.toBitVec := by
          apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat]; omega
        rw [e] at hne; simp at hne
    have hlt' : s.regs.rax.toBitVec.toNat < (x.hs.drop x.aP).length := by omega
    have hlr' : s.regs.rax.toBitVec.toNat < x.lr.length := by omega
    have e4 : BitVec.ofNat 64 (4 * s.regs.rax.toBitVec.toNat) = s.regs.rax.toBitVec * 4#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have hrdH : X86WP.RdOK (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 4#64) 4 := by
      refine haH.within ?_
      have e : s.regs.r8.toBitVec + s.regs.rax.toBitVec * 4#64 - (x.S + 8192#64) =
          BitVec.ofNat 64 (4 * x.aP) + s.regs.rax.toBitVec * 4#64 := by
        rw [hr8]; bv_omega
      rw [e, BitVec.toNat_add, BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have hrdL : X86WP.RdOK (x.lb + BitVec.ofNat 64 (8 * x.oR + 4) + s.regs.rax.toBitVec * 4#64) 4 := by
      refine haL.within ?_
      have e : x.lb + BitVec.ofNat 64 (8 * x.oR + 4) + s.regs.rax.toBitVec * 4#64 -
          (x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) = s.regs.rax.toBitVec * 4#64 := by bv_omega
      rw [e, BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    rw [cell_split (j := s.regs.rax.toBitVec.toNat) hlt', e4]
    refine wpS_lrRO (L := x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) (hs := x.lr) (F := ?FR) (by xent) fun vs hvm => ?_
    have hvlen : vs.length = x.lr.length := by rw [← hvm, List.length_map]
    have hjv : s.regs.rax.toBitVec.toNat < vs.length := by omega
    rw [words32RO_splitB (x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) s.regs.rax.toBitVec vs hjv]
    have hr1 : (s.regs.rax.toBitVec + 1#64).toNat = s.regs.rax.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      rename_i hneq
      have hjb : x.lp[s.regs.rax.toBitVec.toNat]'hlt ≠ b := by
        intro h
        have e : BitVec.setWidth 32 s.regs.rsi.toBitVec = (x.hs.drop x.aP).getD s.regs.rax.toBitVec.toNat 0#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [getD_drop, hmap.lpv _ hlt, BitVec.toNat_setWidth, hsi, h]; homega
        rw [e] at hneq; simp at hneq
      xcut .pj
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hal, ⟨haW, haH, haL, haLim, hM ▸ haM, harea⟩, hrS, hS, hB, hM, hwf,
          har, hmap, hdr, hdp, hlim, hpn⟩, a, b, ⟨hvr, hvp, hdi, hsi, hcx, hr8⟩, ?_, ?_⟩
        · show (s.regs.rax.toBitVec + 1#64).toNat ≤ x.lp.length
          rw [hr1]; omega
        · intro j hj hjl
          have hjl' : j < s.regs.rax.toBitVec.toNat + 1 := by rw [← hr1]; exact hjl
          by_cases h : j < s.regs.rax.toBitVec.toNat
          · exact hnot j hj h
          · have e : j = s.regs.rax.toBitVec.toNat := by omega
            subst e
            exact hjb
      · simp only [pinC_pre, pcells_def]
        rw [← hM, hs_split' (aP := x.aP) (hs := x.hs) (by omega), ← hr8, cell_split (j := s.regs.rax.toBitVec.toNat) hlt', e4,
          lrRO_eq hvm, words32RO_splitB (x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) s.regs.rax.toBitVec vs hjv]
        xsep hm
      · show x.lp.length + 1 - (s.regs.rax.toBitVec + 1#64).toNat < x.lp.length + 1 - s.regs.rax.toBitVec.toNat
        rw [hr1]; omega
    ·
      rename_i heqv _
      have hjb : x.lp[s.regs.rax.toBitVec.toNat]'hlt = b := by
        have h1 := congrArg BitVec.toNat heqv
        rw [getD_drop, hmap.lpv _ hlt, BitVec.toNat_setWidth, hsi] at h1
        homega
      have hv : (vs.getD s.regs.rax.toBitVec.toNat 0#32).toNat = x.lr[s.regs.rax.toBitVec.toNat]'hlr' := by
        have h := getD_of_map hvm hlr'
        rw [BitVec.toNat_setWidth] at h
        rw [← h]
        exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (vs.getD _ 0#32).isLt (by decide))).symm
      have hd32 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = a := by
        rw [BitVec.toNat_setWidth, hdi]; omega
      xend
      refine p_retX (dec := Store.decodeL) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun
        rfl ?_ (ret_mem ?_)
      · rw [setz_val, beq_n hd32 hv, ite_pinEqL hdr]
        simp only [subL_def, sl_param_found hwf.toWF hdr hdp hvr hvp hmap.npv hmap.nrv hlen hlt hjb hnot, decide_eq_true_eq]
      · rw [hsp] at hm; simp only [pcells_def]
        rw [← hM, hs_split' (aP := x.aP) (hs := x.hs) (by omega), ← hr8, cell_split (j := s.regs.rax.toBitVec.toNat) hlt', e4,
          lrRO_eq hvm, words32RO_splitB (x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) s.regs.rax.toBitVec vs hjv]
        xsep hm
  ·
    rename_i heq _
    have hrx : s.regs.rax.toBitVec.toNat = x.lp.length := by rw [heq, hcx, BitVec.toNat_ofNat]; omega
    have hnone : ∀ i (hi : i < x.lp.length), x.lp[i] ≠ b := fun i hi => hnot i hi (by omega)
    xend
    refine p_retX (dec := Store.decodeL) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun rfl
      ?_ (ret_mem ?_)
    · rw [setz_val, beq_bv32 hdi hsi ha32 hb32, ite_pinEqL hdr]
      simp only [subL_def, sl_param_none hwf.toWF hdr hdp hvr hvp x.nr hmap.npv hnone, decide_eq_true_eq]
    · rw [hsp] at hm; simp only [pcells_def]; rw [← hM, hs_split' (aP := x.aP) (hs := x.hs) (by omega), ← hr8]; exact hm

/-- **`pin_eql` meets the X form of its contract for pin handles below `n`**, for every `n`. -/
theorem eqlx_below {k : Nat} (hk : XInfixAt code k) :
    ∀ n, (exh (CB n)).Meets 0 (Kraken.Labels.label! "pin_eql") := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts n x R ra t).runs_label (fun | .entry => r_entryX hk n ih x R ra t | .pj => r_pjX hk n x R ra t)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, hal, hargs, hacc,
        by simpa using hstk.1⟩ hmem

/-- **`pin_eql` meets the X form of `eqlC`** on every host that holds the blocks, at every placement `k`. -/
theorem pin_eql_meets_exh_code {k : Nat} (hk : XInfixAt code k) :
    (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql") :=
  fun x R ra t hcall hargs hacc hstk =>
    eqlx_below hk (x.p + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

theorem pin_eql_meets_exh {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_eq k) :
    (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql") :=
  pin_eql_meets_exh_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F9.PinEq.RO.Eql
