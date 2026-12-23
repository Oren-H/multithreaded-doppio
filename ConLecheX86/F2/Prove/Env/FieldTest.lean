import ConLecheX86.F2.Prove.Env.FieldApp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.F2.Prove.F9.PinsC.NatShape (wpS_rd)
open ConLecheX86.F2.Prove.F11.G0.PiResult (node_facts tag_byte)

namespace ConLecheX86.F2.Prove.Env.Tests

variable [XHost]

open Tbl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem r_f0 {k : Nat} (hk : XInfixAt codeF0 k)
    (hfp : FindProj.envFindProjKC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (htv : typeValuedC.Meets 0 (Kraken.Labels.label! "type_valued"))
    (x : EArgs FldA) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigF0 x t) :
    (cutsF x R ra t).Region (fieldC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  have hx0 := hx
  obtain ⟨hal, hdf, ⟨hdi, hT, hsi, hdx, hcx, hty, hbo⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom16 : x.x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  refine wpS_wk (body_of_entry (sig := sigF0) (c := x) (t := s) (by omega)) ?_
  xrun hk
  refine call_findProj hfp X86WP.tgt_label (Entails.refl _) rfl rfl rfl hdf hal hrep hroom16 hacc harea (n := x.a.T)
    (i := 0) ?_ hT rfl ?_
  · rw [← hdi]
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat % 2 ^ 32
    simp only [BitVec.toNat_setWidth]; omega
  intro s1 hres h1di h19 h110 h111
  have hd1 : s1.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.a.T := by rw [h1di, ← hdi]; exact sw_mod _
  have h9 : s1.regs.r9.toBitVec.toNat % 2 ^ 32 = x.a.p := by rw [h19, ← hsi]; exact sw_mod _
  have h10 : s1.regs.r10.toBitVec.toNat % 2 ^ 32 = x.a.b := by rw [h110, ← hdx]; exact sw_mod _
  have h11 : s1.regs.r11.toBitVec.toNat % 2 ^ 32 = x.a.k := by rw [h111, ← hcx]; exact sw_mod _
  clear h1di h19 h110 h111
  cases hfv : x.x.V.findProjV x.x.st x.a.T 0 with
  | none =>
    rw [hfv] at hres
    xrun hk
    xcut .no
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fieldM_none hfv⟩
    · exact hm
  | some en =>
    rw [hfv] at hres
    obtain ⟨o, p, ⟨hcx1, hdx1, hax1, hopos, hppos, -, -, hnp, hbd, hl1, hl2, -⟩⟩ := hres
    have hF := fieldM_some (p := x.a.p) (b := x.a.b) (k := x.a.k) hfv
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp (hbo en hfv)
    have hle := hrep.env.et_le
    have hg := hrep.env.eb_geom
    have hwE := hacc.2.1.1
    have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat (hax1.symm.trans h0)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    have e8 : (s1.regs.rax.toBitVec + 8#64 - x.x.e.eb).toNat = 8 * p + 8 := addr_add (k := 8) hax1 hg.2 (by omega)
    have e16 : (s1.regs.rax.toBitVec + 16#64 - x.x.e.eb).toNat = 8 * p + 16 := addr_add (k := 16) hax1 hg.2 (by omega)
    have e12 : (s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat = 8 * o + 12 := addr_add (k := 12) hdx1 hg.2 (by omega)
    have ra8 : RdOK (s1.regs.rax.toBitVec + 8#64) 4 := by
      rw [X86WP.eq_add_of_toNat e8]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have ra16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := by
      rw [X86WP.eq_add_of_toNat e16]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have ra12 : RdOK (s1.regs.rdx.toBitVec + 12#64) 4 := by
      rw [X86WP.eq_add_of_toNat e12]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have i8 : (s1.regs.rax.toBitVec + 8#64 - x.x.e.eb).toNat / 8 = p + 1 := by omega
    have i16 : (s1.regs.rax.toBitVec + 16#64 - x.x.e.eb).toNat / 8 = p + 2 := by omega
    have i12 : (s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8 = o + 1 := by omega
    have m12 : (s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8 = 4 := by omega
    have hP := cmp_lo (n := en.numParams) (w := x.x.e.ews.getD ((s1.regs.rax.toBitVec + 8#64 - x.x.e.eb).toNat / 8) 0#64) h9
      (by rw [i8]; exact hnp)
    have hL0 : ConLecheX86.Prove.Store.fld
        (x.x.e.ews.getD (ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32) 0#64) 0 32 =
        en.levelParams.length := by simpa [u32At] using hl2
    have hL := lo_zero hL0
    have hlw : 1 ≤ listWords en.levelParams.length := by unfold listWords; omega
    have hk4 : (s1.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8) 0#64 >>>
          (8 * ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8)))) * 8#64 - x.x.e.eb).toNat =
        8 * ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32 := by
      rw [i12, m12, hcx1]
      have := x.x.e.eb.isLt
      have := (x.x.e.ews.getD (o + 1) 0#64).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ConLecheX86.Prove.Store.fld]
      omega
    have hbw : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rax.toBitVec + 16#64 - x.x.e.eb).toNat / 8) 0#64))).toNat = en.body := by
      rw [i16, ← hbd]
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.e.ews.getD (p + 2) 0#64))).toNat =
        ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (p + 2 + 0 / 2) 0#64) (32 * (0 % 2)) 32
      simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld, Nat.zero_div, Nat.add_zero, Nat.zero_mod,
        Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega
    unfold Body ECells EnvCells StoreCells2
    refine wpS_rd (ea := s1.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8) 0#64 >>>
          (8 * ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8)))) * 8#64) (w := .W32)
      (v := (x.x.e.ews.getD (ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32) 0#64).setWidth 32) ?_
      (fun hrd4 => ?_)
    · have e8' := Nat.mul_div_cancel_left
        (ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32) (by decide : 0 < 8)
      rw [← e8'] at hk4 ⊢
      rw [e8'] at hk4
      exact ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) (a := x.x.e.eb) (ws := x.x.e.ews)
        (by xent) hk4 (by omega) (by rw [e8']; omega)
    have hacc4 : RdOK (s1.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8) 0#64 >>>
          (8 * ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8)))) * 8#64) 4 := by
      rw [X86WP.eq_add_of_toNat hk4]
      exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    xnorm_at hrd4
    obtain ⟨htag, hfl, hb1, hb3, hus32⟩ := node_facts ⟨hrep.img.wf2, hrep.img.arena⟩ hvb
    have hrB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := RdOK.of_wr hacc.1.arena
    have hbi : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rax.toBitVec + 16#64 - x.x.e.eb).toNat / 8) 0#64))).toNat + 2 < x.x.img.us.length := by
      rw [hbw]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb3
    have hbi0 : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rax.toBitVec + 16#64 - x.x.e.eb).toNat / 8) 0#64))).toNat < x.x.img.us.length := by omega
    xrun hk
    all_goals (try exact absurd ‹s1.regs.rax.toBitVec = 0#64› hne0)
    all_goals simp only [beq_eq_false_iff_ne, ne_eq, hP, hL] at *
    ·
      xcut .no
      · refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
        rw [hF, show (en.numParams == x.a.p) = false from beq_false_of_ne ‹_›]; rfl
      · unfold Body ECells EnvCells StoreCells2; exact hm
    ·
      xcut .no
      · refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
        rw [hF, isEmpty_false ‹¬ en.levelParams.length = 0›, Bool.and_false]; rfl
      · unfold Body ECells EnvCells StoreCells2; exact hm
    ·
      have hk0 : ¬ x.a.k = 0 := fun h => ‹¬ BitVec.setWidth 32 s1.regs.r11.toBitVec = 0#32› (by
        rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, h11, h]; rfl)
      have hnp0 : (en.numParams == x.a.p) = true := beq_iff_eq.2 ‹_›
      have hlp0 : en.levelParams.isEmpty = true := List.isEmpty_iff.2 (List.length_eq_zero_iff.1 ‹_›)
      have hF1 : fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k =
          (appOfConstM x.x.st x.a.b en.body && typeValuedM x.x.st x.x.V x.a.T) := by
        rw [hF, hnp0, hlp0]; unfold bodyM; rw [ite_eq_right hk0]; rfl
      refine wpS_wk (P' := Body x.x R ra s x.x.f) (by unfold Body ECells EnvCells StoreCells2; exact Entails.refl _) ?_
      exact f0_app hk htv hx0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd1, h10⟩ hF1 hvb hbw
    ·
      have hk0 : x.a.k = 0 := by
        have h := congrArg BitVec.toNat ‹BitVec.setWidth 32 s1.regs.r11.toBitVec = 0#32›
        rw [BitVec.toNat_setWidth, h11] at h; exact h
      have hnp0 : (en.numParams == x.a.p) = true := beq_iff_eq.2 ‹_›
      have hlp0 : en.levelParams.isEmpty = true := List.isEmpty_iff.2 (List.length_eq_zero_iff.1 ‹_›)
      have hF1 : fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k = (en.body == x.a.b && typeValuedM x.x.st x.x.V x.a.T) := by
        rw [hF, hnp0, hlp0]; unfold bodyM; rw [ite_eq_left hk0]; rfl
      have hne : ¬ en.body = x.a.b := fun h =>
        ‹¬ BitVec.setWidth 32 (x.x.e.ews.getD ((s1.regs.rax.toBitVec + 16#64 - x.x.e.eb).toNat / 8) 0#64) =
          BitVec.setWidth 32 s1.regs.r10.toBitVec› (body_reg hbw h10 h)
      xcut .no
      · refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
        rw [hF1, show (en.body == x.a.b) = false from beq_false_of_ne hne]; rfl
      · unfold Body ECells EnvCells StoreCells2; exact hm
    ·
      have hk0 : x.a.k = 0 := by
        have h := congrArg BitVec.toNat ‹BitVec.setWidth 32 s1.regs.r11.toBitVec = 0#32›
        rw [BitVec.toNat_setWidth, h11] at h; exact h
      have hnp0 : (en.numParams == x.a.p) = true := beq_iff_eq.2 ‹_›
      have hlp0 : en.levelParams.isEmpty = true := List.isEmpty_iff.2 (List.length_eq_zero_iff.1 ‹_›)
      have heq : en.body = x.a.b := body_reg' hbw h10 ‹_›
      have hF1 : fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k = typeValuedM x.x.st x.x.V x.a.T := by
        rw [hF, hnp0, hlp0]; unfold bodyM; rw [ite_eq_left hk0, heq, beq_self_eq_true]; rfl
      refine tail_eC (sig := sigTV) (sig' := sigF0) (m' := fun x a => fieldM x.st x.V a.T a.p a.b a.k) (t := s)
        (f := x.x.f) x.a.T x.a htv
        (by unfold Body ECells EnvCells StoreCells2; exact Entails.refl _) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
        ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _) (by omega) hroom hacc harea ⟨hd1, hT, hty⟩ hF1.symm ?_
      exact fun st ho => Or.inl ho

set_option maxHeartbeats 4000000 in
theorem r_fno {k : Nat} (hk : XInfixAt codeF0 k) (x : EArgs FldA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hx : Ent sigF0 x t) : (cutsF x R ra t).Region (fieldC.Outcome 0 x R ra t) .no := by
  xenter hk
  obtain ⟨hrsp, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, hF⟩ := hpre
  obtain ⟨hal, -, -, hrep, hroom, -, harea⟩ := hx
  have hroom16 : x.x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := hroom
  have hr0 : RdOK t.regs.rsp.toBitVec 8 := by simpa using (harea.guard (slack := 0) (by omega)).1
  have hr8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [hrsp, show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec by bv_omega]; exact hr0
  have hB : Body x.x R ra t x.x.f = (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
      (ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x.x x.x.f ∗
        memRegion x.x.lo (s.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    unfold Body; rw [hrsp, show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec by bv_omega]
  rw [hB]
  xrun hk
  refine exit_end fun m hm => ?_
  refine ret_eC (f' := x.x.f) (by omega) ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ ⟨rfl, rfl, rfl, rfl⟩ (Nat.le_refl _) ?_
    (by rw [hB]; exact hm)
  · show s.regs.rsp.toBitVec + 16#64 = _; rw [hrsp]; bv_omega
  · show resB (fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k) _; rw [hF]; rfl

/-- **`field0_ok` meets its contract**, given `env_find_proj`'s and `type_valued`'s. -/
theorem field0_ok_test {k : Nat} (hk : XInfixAt codeF0 k)
    (hfp : FindProj.envFindProjKC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (htv : typeValuedC.Meets 0 (Kraken.Labels.label! "type_valued")) :
    fieldC.Meets 0 (Kraken.Labels.label! "field0_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hx : Ent sigF0 x t := ⟨hal, hdf, hargs.1, hargs.2.1, hargs.2.2, hacc.1, hacc.2⟩
  have hr : ∀ i, (cutsF x R ra t).Region (fieldC.Outcome 0 x R ra t) i := by
    intro i
    cases i with
    | entry => exact r_f0 hk hfp htv x R ra t hx
    | no => exact r_fno hk x R ra t hx
  exact (cutsF x R ra t).runs_label hr .entry rfl rfl hmem

end ConLecheX86.F2.Prove.Env.Tests
