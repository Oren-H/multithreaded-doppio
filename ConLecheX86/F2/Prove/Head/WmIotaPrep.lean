import ConLecheX86.F2.Prove.Head.WmIotaFacts
import ConLecheX86.F2.Prove.Head.WmIotaKept
import ConLecheX86.F2.Prove.Head.WmIotaKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

/-- Fewer than two rules: `cmpl $2` jumps. -/
theorem lt_of_cmp {c : Nat} (hc : c < 2 ^ 32) (h : BitVec.ult (BitVec.ofNat 32 c) 2#32 = true) : c < 2 := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  omega

section Tests

variable {fe : EnvV} {st : Store} {isK : Bool} {rules : List RecRuleH}

theorem so_k (h : isK = true) : shortOK fe st isK rules = false := by unfold ConLecheX86.Link.Head.shortOK; rw [h]; rfl

theorem so_len (h : rules.length < 2) : shortOK fe st isK rules = false := by
  unfold ConLecheX86.Link.Head.shortOK
  rw [decide_eq_false (Nat.not_le.2 h), Bool.and_false, Bool.false_and]

/-- Behind the first two tests: the first rule's constructor and its family. -/
theorem so_eq (hk : isK = false) (h2 : 2 ≤ rules.length) (h : 0 < rules.length) : shortOK fe st isK rules =
    match fe.base.findH st rules[0].ctor with
    | some (.ctorInfo _ _ _ T) =>
      match fe.base.findH st T with
      | some (.indInfo _ caps) => caps.neverZero
      | _ => false
    | _ => false := by
  unfold ConLecheX86.Link.Head.shortOK
  rw [hk, decide_eq_true h2]
  cases rules with
  | nil => exact absurd h (by decide)
  | cons rl rs => rfl

theorem lo8 {w : BitVec 64} {c : Nat} (hc : c < 256) :
    BitVec.setWidth 8 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 0 32)) = BitVec.ofNat 8 c ↔ ConLecheX86.Prove.Store.fld w 0 8 = c := by
  have e : (BitVec.setWidth 8 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 0 32))).toNat = ConLecheX86.Prove.Store.fld w 0 8 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    unfold ConLecheX86.Prove.Store.fld
    simp only [Nat.pow_zero, Nat.div_one]
    omega
  constructor
  · intro h; rw [← e, h, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt hc).symm

end Tests

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 64000000 in
/-- `wm_iota__prep`: the tests, and the note of the short way. -/
theorem r_prep (hs : W.Stk) {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) .prep := by
  xenter hk
  obtain ⟨h0, hf, h13, hps⟩ := hpre
  obtain ⟨ws, lim, o, hra, hR, hcr, hlim, hwr, hbN, hE⟩ := rec_area W h0.toEA
  have hrep := h0.hrep
  have hok := hrep.1
  have hacc := h0.hacc
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hf.h14]; exact h0.h14
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ hacc.1.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  have ho6 := hcr.1
  have hbl : 8 * ws.length ≤ 2 ^ 64 := by omega
  have hbx : s.regs.rbx.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := hf.hbx.trans hR
  have hbit : BitIs (ws.getD o 0#64) 8 x.a.isK := hcr.2.2.2.2.2.1
  have hrl := ConLecheX86.Prove.F7.IotaRec.recAt_rules_len hcr
  have hrl32 := ConLecheX86.Prove.F7.IotaRec.recAt_rules_len_lt hcr
  have hER := hrep.2.2.1.1
  have hEA := hacc.2.2.1
  have hfp := fun s' => FP.keep W (x := x) (t := t) (s := s) (s' := s') hf
  have hslow : ∀ (s' : MachineData), FP W x t s' → s'.regs.r13 = s.regs.r13 → shortOK x.fe x.σ.store x.a.isK x.a.rules = false → (cuts W K n x R ra t).pre .slow s' :=
    fun s' a b c => ⟨h0, a, (congrArg (fun r => r.toBitVec.toNat) b).trans h13, hps.trans (pt_no c)⟩
  obtain ⟨Rest, hES⟩ := env_split s.regs.r14.toBitVec x.x.env
  have henvE : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = EnvCells s.regs.r14.toBitVec x.x.env := rfl
  simp only [FMem0, FMem, KCells, StoreCells2]
  rw [← hB15, ← hS14, henvE, hES]
  have hk5 : RdOK s.regs.rbx.toBitVec 4 := ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hwr hbx (by omega) hbl
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32)
    (IotaRecA.kcells_env W (x := x.x) (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec) (by simp only [KCells, StoreCells2]; rw [henvE, hES]; xent) (hE _)) hbx (by omega) (by decide)) fun hr5 => ?_
  refine wpS_crec W 4 0 32 .W32 (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec) (xc := x.x) (by simp only [KCells, StoreCells2]; rw [henvE, hES]; xent) hE hwr hbl hbx rfl (by decide)
    (by omega) fun hr1 hk1 => ?_
  refine wpS_crec W 4 4 36 .W32 (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec) (xc := x.x) (by simp only [KCells, StoreCells2]; rw [henvE, hES]; xent) hE hwr hbl hbx rfl (by decide)
    (by omega) fun hr2 hk2 => ?_
  simp only [Nat.mul_zero] at hr1
  xrun hk
  ·
    rename_i hq
    xcut .slow
    · exact hslow _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl (so_k (by
        cases hv : x.a.isK with
        | true => rfl
        | false => rw [(bit_test (k := 8) (by decide) hbit).2 hv] at hq; exact absurd hq (by decide)))
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
  ·
    rename_i hq
    xcut .slow
    · exact hslow _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl (so_len (by rw [← hrl]; exact lt_of_cmp (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _) hq))
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
  have hK0 : BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 32) &&& 256#32 = 0#32 := by assumption
  have hK : x.a.isK = false := (bit_test (k := 8) (by decide) hbit).1 hK0
  have h2 : 2 ≤ x.a.rules.length := Nat.le_trans (two_of_cmp (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _) (by assumption)) (Nat.le_of_eq hrl)
  have hlt : 0 < x.a.rules.length := by omega
  have hrule : RuleAt ws lim (rulesOff ws o + 2 * 0) x.a.rules[0] := IotaRec.recAt_rule hcr 0 hlt
  have hj2 := ConLecheX86.Prove.F7.IotaRec.ruleAt_lt hrule
  have hq32 : ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 32 32 < 2 ^ 32 := ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _
  have hqa : s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 32 32)) * 8#64 =
      x.a.base + BitVec.ofNat 64 (8 * rulesOff ws o) := by rw [hf.hbp]; exact off_addr hq32
  have hk3 : RdOK (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 32 32)) * 8#64) 4 :=
    ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hwr hqa (by omega) hbl
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32)
    (IotaRecA.kcells_env W (x := x.x) (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec) (by simp only [KCells, StoreCells2]; rw [henvE, hES]; xent) (hE _)) hqa (by omega) (by decide)) fun hr3 => ?_
  have hcv : ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o) 0#64) 0 32 = x.a.rules[0].ctor := ConLecheX86.Prove.F7.IotaRec.ruleAt_ctor hrule
  have hc32 : x.a.rules[0].ctor < 2 ^ 32 := ConLecheX86.Prove.F7.IotaRec.ruleAt_ctor_lt hrule
  obtain ⟨vc, hvc⟩ := h0.hregs.2.2.2.2.2.2.2.2.2.1 x.a.rules[0] (List.getElem_mem hlt)
  obtain ⟨hl5, hlw⟩ := link_unit hok hvc
  have hRA : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o) 0#64) 0 32))).toNat = x.a.rules[0].ctor :=
    (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hcv).trans (zx32 hc32)
  have hb4 : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o) 0#64) 0 32))).toNat + 4 < x.x.img.us.length := by
    rw [hRA]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hl5
  obtain ⟨u, hu⟩ : ∃ u, x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o) 0#64) 0 32))).toNat + 4) 0#32 = u := ⟨_, rfl⟩
  have hun : u.toNat = ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor := by rw [← hu, hRA]; exact hlw
  xrun hk
  ·
    rename_i hq
    rw [hu] at hq
    have hq0 : u = 0#32 := by simpa using hq
    xcut .slow
    · exact hslow _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl (by rw [so_eq hK h2 hlt, findH_none hER hvc (by rw [← hun, hq0]; rfl)])
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
  rename_i hl0
  rw [hu] at hl0 ⊢
  have hw0 : ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor ≠ 0 := by
    rw [← hun]; intro h00
    have : u = 0#32 := BitVec.eq_of_toNat_eq h00
    rw [this] at hl0; exact absurd hl0 (by decide)
  obtain ⟨c0, hfB0, hfV0, hcrc0⟩ := findH_P hER hvc hw0
  have hoL0 := hcrc0.1
  have hetL := hER.et_le
  have hebN := hER.eb_geom.2
  have hel : 8 * x.x.env.ews.length ≤ 2 ^ 64 := by omega
  have hRX0 : x.x.env.eb + BitVec.setWidth 64 u * 8#64 = x.x.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor) := link_addr hun
  have hk4 : RdOK (x.x.env.eb + BitVec.setWidth 64 u * 8#64) 1 := ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 hRX0 (by omega) hel
  have hk6 : RdOK (x.x.env.eb + BitVec.setWidth 64 u * 8#64 + 20#64) 4 := IotaRecA.rdok_fld (c := 20) hEA.1 hRX0 (by omega) hel
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W8) (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) hRX0
    (by omega) (by decide)) fun hr4 => ?_
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (IotaRecA.rd_fld (j := 2) (b := 4) (c := 20) (w := .W32) (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) hRX0
    rfl (by decide) (by omega)) fun hr6 => ?_
  xrun hk
  ·
    rename_i hq
    xcut .slow
    · exact hslow _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl (by
        rw [so_eq hK h2 hlt, hfB0]
        cases c0 <;> first | rfl | (exact absurd (congrArg (BitVec.ofNat 8) hcrc0.kind) (beq_eq_false_iff_ne.1 hq)))
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
  have h5 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor) 0#64) 0 8) = 5#8 := by assumption
  have hk5' : kindOf x.x.env.ews (ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor) = 5 := by
    unfold kindOf
    exact ConLecheX86.Prove.F7.M2c.CtorView.ofNat_eq_lit (n := 8) h5 (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
  obtain ⟨cv0, nP0, nF0, ind, rfl⟩ := ckOf_eq_ctor.mp (hcrc0.kind.symm.trans hk5')
  have hiv : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor + 2) 0#64) 32 32 = ind := hcrc0.2.2.2.2.2.1
  have hi32 : ind < 2 ^ 32 := by rw [← hiv]; exact ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _
  obtain ⟨vi, hvi⟩ := hrep.2.2.1.names.find hfV0
  obtain ⟨hli5, hliw⟩ := link_unit hok hvi
  have hRI : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor + 2) 0#64) 32 32))).toNat = ind :=
    (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hiv).trans (zx32 hi32)
  have hbi4 : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor + 2) 0#64) 32 32))).toNat + 4 <
      x.x.img.us.length := by rw [hRI]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hli5
  obtain ⟨u2, hu2⟩ : ∃ u, x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD
    (ConLecheX86.F2.Prove.Env.nw x.x.img.us x.a.rules[0].ctor + 2) 0#64) 32 32))).toNat + 4) 0#32 = u := ⟨_, rfl⟩
  have hun2 : u2.toNat = ConLecheX86.F2.Prove.Env.nw x.x.img.us ind := by rw [← hu2, hRI]; exact hliw
  xrun hk
  ·
    rename_i hq
    rw [hu2] at hq
    have hq0 : u2 = 0#32 := by simpa using hq
    xcut .slow
    · exact hslow _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl (by rw [so_eq hK h2 hlt, hfB0]; dsimp only; rw [findH_none hER hvi (by rw [← hun2, hq0]; rfl)])
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
  rename_i hl2
  rw [hu2] at hl2 ⊢
  have hw2 : ConLecheX86.F2.Prove.Env.nw x.x.img.us ind ≠ 0 := by
    rw [← hun2]; intro h00
    have : u2 = 0#32 := BitVec.eq_of_toNat_eq h00
    rw [this] at hl2; exact absurd hl2 (by decide)
  obtain ⟨c1, hfB1, hfV1, hcrc1⟩ := findH_P hER hvi hw2
  have hoL1 := hcrc1.1
  have hRX1 : x.x.env.eb + BitVec.setWidth 64 u2 * 8#64 = x.x.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.F2.Prove.Env.nw x.x.img.us ind) := link_addr hun2
  have hk7 : RdOK (x.x.env.eb + BitVec.setWidth 64 u2 * 8#64) 4 := ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 hRX1 (by omega) hel
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32) (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) hRX1
    (by omega) (by decide)) fun hr7 => ?_
  xrun hk
  ·
    rename_i hq
    xcut .slow
    · exact hslow _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl (by
        rw [so_eq hK h2 hlt, hfB0]; dsimp only; rw [hfB1]
        cases c1 <;> first | rfl | (exact absurd ((lo8 (c := 4) (by decide)).2 hcrc1.kind) (beq_eq_false_iff_ne.1 hq)))
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
  ·
    rename_i hq
    have h4 : BitVec.setWidth 8 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us ind) 0#64) 0 32)) = 4#8 := by assumption
    obtain ⟨cvT, caps, rfl⟩ := ckOf_eq_ind.mp (hcrc1.kind.symm.trans ((lo8 (c := 4) (by decide)).1 h4))
    have hbitn : BitIs (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us ind) 0#64) 17 caps.neverZero := hcrc1.2.2.2.2.2.2.1
    xcut .slow
    · exact hslow _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) rfl (by
        rw [so_eq hK h2 hlt, hfB0]; dsimp only; rw [hfB1]
        exact (bit_test (k := 17) (by decide) hbitn).1 (by simpa using hq))
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm
  have h4 : BitVec.setWidth 8 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us ind) 0#64) 0 32)) = 4#8 := by assumption
  obtain ⟨cvT, caps, rfl⟩ := ckOf_eq_ind.mp (hcrc1.kind.symm.trans ((lo8 (c := 4) (by decide)).1 h4))
  have hbitn : BitIs (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us ind) 0#64) 17 caps.neverZero := hcrc1.2.2.2.2.2.2.1
  have h17 : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us ind) 0#64) 0 32) &&& 131072#32 == 0#32) = false := by assumption
  have hnz : caps.neverZero = true := by
    cases hv : caps.neverZero with
    | true => rfl
    | false => rw [(bit_test (k := 17) (by decide) hbitn).2 hv] at h17; exact absurd h17 (by decide)
  have hyes : shortOK x.fe x.σ.store x.a.isK x.a.rules = true := by rw [so_eq hK h2 hlt, hfB0]; dsimp only; rw [hfB1]; exact hnz
  obtain ⟨-, -, hr2, -, hr32⟩ := ConLecheX86.Prove.Store.live_facts2 hok h0.hregs.2.2.2.2.2.2.1
  have hr0 : 0 < x.a.r := Nat.lt_of_lt_of_le (by decide) hr2
  obtain ⟨kx, hkx⟩ : ∃ kx, rkKey x.a.r 0 = kx := ⟨_, rfl⟩
  have hkey : s.regs.r12.toBitVec.toNat = kx := hf.h12.trans ((key_node _).symm.trans hkx)
  have hat : ConLecheX86.Hand.Kept.FrRk.RkAt s.regs.r12.toBitVec 1#64 (some (RkSlot.short x.a.r)) := rkAt_short hf.h12 hr0 hr32
  obtain ⟨hw1, hw2⟩ := rk_wr hs (S := s.regs.r14.toBitVec) hrep (hS14 ▸ hacc) kx
  have hcells := kcells_at hs hrep s.regs.r14.toBitVec x.B kx
  have hcells3 := kcells_put hs hrep s.regs.r14.toBitVec x.B kx s.regs.r12.toBitVec 1#64
  have hP3 : SP W x (rkSet x.σ kx (RkSlot.short x.a.r)) (putRk hs x.x kx s.regs.r12.toBitVec 1#64) x.φ :=
    ⟨krep_put hs hrep (x := kx) hat (fun r c b nf na e => nomatch e), kgeom_put hs (ConLecheX86.F2.Prove.F7.KGeom.refl _) _ _ _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  have hrun3 : Run W K n x x.σ = shortWay x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.r x.a.isK x.a.rules x.a.m (rkSet x.σ kx (RkSlot.short x.a.r)) := by
    rw [← hkx]; exact hps.trans (pt_yes hyes)
  obtain ⟨σs, hσs⟩ : ∃ σs, rkSet x.σ kx (RkSlot.short x.a.r) = σs := ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ : ∃ xs, putRk hs x.x kx s.regs.r12.toBitVec 1#64 = xs := ⟨_, rfl⟩
  rw [hσs] at hP3 hrun3
  rw [hxs] at hP3 hcells3
  obtain ⟨o', ho⟩ : ∃ o', BitVec.ofNat 64 (16 * rkPlace kx) = o' := ⟨_, rfl⟩
  rw [ho] at hw1 hw2 hcells hcells3
  have hoff := (rk_off hkey).trans ho
  refine wpS_ent (P' := FMem0 W x R ra t x.x x.φ s.regs.rsp.toBitVec) ?_ ?_
  · simp only [FMem0, FMem, KCells, StoreCells2]
    rw [← hB15, ← hS14, henvE, hES]
    xent
  simp only [FMem0, FMem]
  rw [← hS14, hcells]
  xrun hk
  rw [hoff]
  xrun hk
  xcut (.sh σs xs)
  · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h13, hP3, hrun3⟩
  · simp only [FMem0, FMem]
    rw [← hS14, hcells3]
    xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
