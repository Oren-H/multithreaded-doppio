import ConLecheX86.F2.Prove.F9.PinsC.SubstAllPutMissLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllMissLP
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA
open ConLecheX86.Prove.F9.PinsC.SCA.PM (fr_addr toNat_subk' bin_facts toNat_of_sw32' sw32_eq_of' and_false1'
  and_false2')
open ConLecheX86.F2.Prove.F9.PinsC
open ConLecheX86.F2.Prove.F9.PinsC.SCA.PM
open ConLecheX86.F2.Gen.HideBV
open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit acc_unit acc_unit0)

/-- A handle scaled by 4 and divided back (the arena's unit index of `(%r15,%r12,4)`). -/
theorem miss_idx4 {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) : (r * 4#64).toNat / 4 = e := by
  rw [BitVec.toNat_mul, hr]
  have : (4#64).toNat = 4 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The frame's first 8-byte cell as its two 4-byte halves. -/
theorem miss_fr_split (a : BitVec 64) : memRegion a 8 = memRegion a 4 ∗ memRegion (a + 4#64) 4 :=
  memRegion_split a 4 4 (by decide)

theorem miss_sw32_ne {r : BitVec 64} {v : Nat} (hr : r.toNat < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 v) = false) : r.toNat ≠ v := by
  intro he
  rw [sw32_eq_of' hr he] at h
  simp at h

/-- The zero-extended child unit is the child. -/
theorem miss_unit_toNat {u : BitVec 32} {v : Nat} (hu : u = BitVec.ofNat 32 v) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 64 u).toNat = v := by
  rw [hu, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : v % 2 ^ 32 = v := Nat.mod_eq_of_lt hv
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

variable [XHost]

/-- The block `b4d` (`subst_const_all__w1d`) in the code. -/
theorem at_b4d {k : Nat} (hk : XInfixAt code k) : XInfixAt b4d (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 + List.length b4q) := by
  unfold code at hk
  iterate 9 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

/-- The block `b5` (`subst_const_all__bin_mk`) in the code. -/
theorem at_b5 {k : Nat} (hk : XInfixAt code k) : XInfixAt b5 (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 + List.length b4q + List.length b4d) := by
  unfold code at hk
  iterate 8 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

set_option maxHeartbeats 8000000 in
theorem r_miss_bin {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hrec : (scaB T x.a.e).Meets 0 (Kraken.Labels.label! "subst_const_all")) {f a : Handle}
    {ctor : Handle → Handle → NodeE} {mkS : Store → Handle → Handle → Option (Handle × Store)}
    (hv : x.x.st.viewE? x.a.e = some (ctor f a))
    (hk3 : (ctor = NodeE.app ∧ mkS = Store.mkApp2) ∨ (ctor = NodeE.lam ∧ mkS = Store.mkLam2) ∨
      (ctor = NodeE.forallE ∧ mkS = Store.mkForallE2)) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx, hbp, h12, hent0, hic⟩ := hpre
  have hent1 := hent0
  obtain ⟨hal, ⟨⟨h14x, h15x, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩, hlim⟩ := hent1
  obtain ⟨e0, e8, e16, e24, e32, e36, e40, e48, e56⟩ := fr_addr hsp
  have hwf := hq.img.wf
  have he32 : x.a.e < 2 ^ 32 := by obtain ⟨ent, hent⟩ := hen; exact lt32_of_ent hwf hent
  have hsl : x.x.lo.toNat + 331776 ≤ x.x.lim.toNat := hq.slack
  have h56 : x.x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 56) h56
  have e56' : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e56'] at hfR hfW
  have h14s : s.regs.r14.toBitVec = x.x.S := by rw [h14]; exact h14x
  have h15s : s.regs.r15.toBitVec = x.x.B := by rw [h15]; exact h15x
  have hacc0 : QAcc x.x := ⟨hsa, hta, hea, hha, hwa⟩
  rw [← h14s, ← h15s] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  have hs56 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp, toNat_subk' (a := 56) (by omega)]
  have h8 : x.x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hnode : x.x.st.node? x.a.e = some (.e (ctor f a)) := node?_of_viewE hv
  obtain ⟨ent, hent, hentn⟩ := node?_eq_some hnode
  have hspan : (x.a.e : Nat) + ent.node.units ≤ x.x.st.top := (hq.img.wf2.span _ _ hent).2
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : ent.node.units = 3 := by
    rw [hentn]; rcases hk3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hex2 : s.regs.r12.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hex1 : s.regs.r12.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hex0 : s.regs.r12.toBitVec.toNat < x.x.img.us.length := by omega
  have hc3 : ctor = NodeE.app ∨ ctor = NodeE.lam ∨ ctor = NodeE.forallE := by
    rcases hk3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  obtain ⟨hfe, hae, hdf', hda⟩ := bin_facts hwf hc3 hnode
  obtain ⟨hu1, hu2⟩ := bin_word hq.img.arena hc3 hent hentn
  have hf32 : (f : Nat) < 2 ^ 32 := Nat.lt_trans hfe he32
  have ha32 : (a : Nat) < 2 ^ 32 := Nat.lt_trans hae he32
  have htg := bin_tag (f := f) (a := a) hk3
  obtain ⟨N0, hN0⟩ := Option.isSome_iff_exists.mp hnd
  obtain ⟨R0, hR0⟩ := Option.isSome_iff_exists.mp hrd
  have hmod := scaM_bin hwf hN0 hR0 hk3 hv
  have harea8 : StackArea x.x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := toNat_subk' (a := 8) (by omega)
  have hi4 : (s.regs.r12.toBitVec * 4#64).toNat / 4 = x.a.e := miss_idx4 h12 he32
  have hrt : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD x.a.e 0#32)) =
      BitVec.ofNat 32 (tagOf (Node.e (ctor f a))) := tag_rd hq.img.arena hnode
  have hrtA : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD ((s.regs.r12.toBitVec * 4#64).toNat / 4) 0#32)) =
      BitVec.ofNat 32 (tagOf (Node.e (ctor f a))) := by rw [hi4]; exact hrt
  have hrtB : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (Node.e (ctor f a))) := by rw [h12]; exact hrt
  have hn8A : ¬ (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD ((s.regs.r12.toBitVec * 4#64).toNat / 4) 0#32))
      = 8#32) := by rw [hrtA]; rcases htg with h | h | h <;> rw [h] <;> decide
  have hn11A : ¬ (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD ((s.regs.r12.toBitVec * 4#64).toNat / 4) 0#32))
      = 11#32) := by rw [hrtA]; rcases htg with h | h | h <;> rw [h] <;> decide
  have hn8B : ¬ (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 8#32) := by
    rw [hrtB]; rcases htg with h | h | h <;> rw [h] <;> decide
  have hn11B : ¬ (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 11#32) := by
    rw [hrtB]; rcases htg with h | h | h <;> rw [h] <;> decide
  have hu1' : x.x.img.us.getD (s.regs.r12.toBitVec.toNat + 4 / 4) 0#32 = BitVec.ofNat 32 f := by rw [h12]; exact hu1
  have hu2' : x.x.img.us.getD (s.regs.r12.toBitVec.toNat + 8 / 4) 0#32 = BitVec.ofNat 32 a := by rw [h12]; exact hu2
  have hu1'' : x.x.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [h12]; exact hu1
  have hu2'' : x.x.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [h12]; exact hu2
  simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
  rw [e8, e16, e24, e32, e36, e40, e48, e56, e0, ← h14s, ← h15s, below8 h8, miss_fr_split s.regs.rsp.toBitVec]
  xnormt
  have hBr := hBw
  have ga0 := acc_unit0 (i := s.regs.r12.toBitVec) 1 hBr (by omega) (by omega)
  have ga4 := acc_unit (i := s.regs.r12.toBitVec) 4 4 hBr (by omega) (by omega)
  have ga8 := acc_unit (i := s.regs.r12.toBitVec) 8 4 hBr (by omega) (by omega)
  refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s.regs.r12.toBitVec) (us := x.x.img.us) 4 1 (by xent) rfl hex1) (fun _ => ?_)
  refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s.regs.r12.toBitVec) (us := x.x.img.us) (by xent) hex0) (fun _ => ?_)
  xstep 8
  all_goals try (exfalso; first | exact hn8B ‹_› | exact hn11B ‹_›)
  refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s.regs.r12.toBitVec) (us := x.x.img.us) 8 2 (by xent) rfl hex2) (fun _ => ?_)
  xstep 3
  refine X86WP.Loop.exit_goto_at (at_b4d hk) (X86WP.Loop.label_head (at_b4d hk) rfl) rfl ?_
  refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s.regs.r12.toBitVec) (us := x.x.img.us) (by xent) hex0) (fun _ => ?_)
  xrun hk
  all_goals try (exfalso; first | exact hn8A ‹_› | exact hn11A ‹_› | exact hn8B ‹_› | exact hn11B ‹_›)
  all_goals try (xend; exact sc_give GiveUp.exhausted h14 h15 hdf hkept (Satisfies.mono (by xaf) hm))
  xcallHe hrec with (⟨x.x, ⟨x.a.n, x.a.r, f⟩⟩ : QArgs T SC0Args) (frame := F1)
  case hd => omega
  case hmem =>
    rw [pre_eq]
    dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
    rw [memRegion_zero, SepProp.emp_sepConj, ← h14s, ← h15s]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hargs =>
    dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨h14s, h15s, ⟨⟨zext32_toNat hbx hn32, zext32_toNat hbp hr32, ?_, hn32, hr32, nodes_of_dec hdf', hrv⟩,
      hnd, hrd, hmemo⟩, hq, ?_⟩, hfe⟩
    · first | exact miss_unit_toNat hu1' hf32 | exact miss_unit_toNat hu1'' hf32 | exact miss_unit_toNat hu1 hf32
    · show x.x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hacc => exact ⟨hacc0, trivial, harea8⟩
  case hstk => exact harea8.guard (slack := 0) (by omega)
  case hend =>
    intro ra' a' s'' hend hm'
    refine X86WP.Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hend h14 h15 hkept, ?_⟩))
    have h := hm'
    iterate 16 (try replace h := any_absorb h)
    exact h
  case hret =>
    intro s1 _
    refine wpS_open1 (fun x1 hφ => ?_)
    obtain ⟨hms1', hq1, hta1, hgen1, hmo1, hm1⟩ := hφ
    have hms1 : MakeStep x.x x1 := hms1'
    dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm1 ⊢
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hS1 := MakeStep.S'' hms1
    have hB1 := MakeStep.B'' hms1
    have hlo1 := MakeStep.lo'' hms1
    have hx1 := MakeStep.ext'' hms1
    have hacc1 := QAcc_of_step hms1 hacc0
    obtain ⟨hdf1, hwf1, -⟩ := scaM_res hwf hnd hrd hdf' hm1
    have hf'32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hq1.img hdf1).2.2
    have hda1 := isSome_decodeE_ext hx1 hda
    have hnd1 : (x1.st.decodeN x.a.n).isSome := by rw [decodeN_ext hx1 hN0]; rfl
    have hrd1 := isSome_decodeE_ext hx1 hrd
    have hrv1 : ∃ v, x1.st.node? x.a.r = some (.e v) := by
      obtain ⟨v, hv'⟩ := hrv; exact ⟨v, hx1.node? hv'⟩
    have xcA : ∀ b : SC0Args, (sigSCA T).xcells b = emp := fun _ => rfl
    simp only [xcA, SepProp.emp_sepConj]
    xrun hk
    xcallHe hrec with (⟨x1, ⟨x.a.n, x.a.r, a⟩⟩ : QArgs T SC0Args) (frame := F2)
    case hd => omega
    case hmem =>
      rw [pre_eq]
      dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj, hlo1]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => rfl
    case hargs =>
      dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨h14s.trans hS1.symm, h15s.trans hB1.symm, ⟨⟨zext32_toNat hbx hn32, zext32_toNat hbp hr32, ?_, hn32,
        hr32, nodes_of_dec hda1, hrv1⟩, hnd1, hrd1, hmo1⟩, hq1, ?_⟩, hae⟩
      · first | exact miss_unit_toNat hu2' ha32 | exact miss_unit_toNat hu2'' ha32 | exact miss_unit_toNat hu2 ha32
      · show x1.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; rw [hlo1]; omega
    case hacc => exact ⟨hacc1, trivial, by rw [hlo1]; exact harea8⟩
    case hstk => exact harea8.guard (slack := 0) (by omega)
    case hend =>
      intro ra' a' s'' hend hm'
      refine X86WP.Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hend h14 h15 hkept, ?_⟩))
      have h := hm'
      iterate 16 (try replace h := any_absorb h)
      exact h
    case hret =>
      intro s2 _
      refine wpS_open1 (fun x2 hφ => ?_)
      obtain ⟨hms2', hq2, hta2, hgen2, hmo2, hm2⟩ := hφ
      have hms2 : MakeStep x1 x2 := hms2'
      dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm2 ⊢
      rw [memRegion_zero, SepProp.emp_sepConj]
      simp only [xcA, SepProp.emp_sepConj]
      have hS2 : x2.S = x.x.S := (MakeStep.S'' hms2).trans hS1
      have hB2 : x2.B = x.x.B := (MakeStep.B'' hms2).trans hB1
      have hlo2 : x2.lo = x.x.lo := (MakeStep.lo'' hms2).trans hlo1
      have hx2 := MakeStep.ext'' hms2
      have hacc2 := QAcc_of_step hms2 hacc1
      obtain ⟨hda2, hwf2, -⟩ := scaM_res hwf1 hnd1 hrd1 hda1 hm2
      have ha'32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hq2.img hda2).2.2
      have hdf2 := isSome_decodeE_ext hx2 hdf1
      have hms12 : MakeStep x.x x2 := MakeStep.trans hms1 hms2 hq1
      have hnd2 : (x2.st.decodeN x.a.n).isSome := by rw [decodeN_ext hx2 (decodeN_ext hx1 hN0)]; rfl
      have hrd2 := isSome_decodeE_ext hx2 hrd1
      xstep 8
      rotate_right 1
      ·
        rename_i hc1 hc2
        simp only [hu1', hu2'] at hc1 hc2
        have e1 : s1.regs.rax.toBitVec.toNat = f := toNat_of_sw32' hf'32 hf32 hc1
        have e2 : s2.regs.rax.toBitVec.toNat = a := toNat_of_sw32' ha'32 ha32 hc2
        xcut (.put x2 x.a.e)
        · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx, hbp, h12, hent0, hic⟩, zext32_toNat h12 he32, he32, hms12, hq2,
            hta2, hgen2.trans hgen1, hmo2, ?_⟩
          rw [hmod, hm1]
          simp only
          rw [hm2]
          simp only [e1, e2, beq_self_eq_true, Bool.and_self, ite_true]
        · rw [hlo1] at hm
          simp only [Mem7, Pushed4, FrM]
          rw [e8, e16, e24, e32, e36, e40, e48, e56, e0, below8 h8, miss_fr_split s.regs.rsp.toBitVec]
          xsep hm
      all_goals
        have hne : (s1.regs.rax.toBitVec.toNat == f && s2.regs.rax.toBitVec.toNat == a) = false := by
          first
          | (rename_i hc; simp only [hu1'] at hc; exact and_false1' (miss_sw32_ne hf'32 hc))
          | (rename_i hc1 hc2; simp only [hu2'] at hc2; exact and_false2' (miss_sw32_ne ha'32 hc2))
        have hnode2 : x2.st.node? x.a.e = some (.e (ctor f a)) := hx2.node? (hx1.node? hnode)
        obtain ⟨ent2, hent2, hentn2⟩ := node?_eq_some hnode2
        have hspan2 : (x.a.e : Nat) + ent2.node.units ≤ x2.st.top := (hq2.img.wf2.span _ _ hent2).2
        have hlen2 := hq2.img.arena.len
        have htop2 := hwf2.top_le
        have hw32 : ent2.node.units = 3 := by
          rw [hentn2]; rcases hk3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
        have hex0' : s.regs.r12.toBitVec.toNat < x2.img.us.length := by omega
        simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
        rw [hB2, hS2, ← h14s, ← h15s]
        refine X86WP.Loop.exit_goto_at (at_b5 hk) (X86WP.Loop.label_head (at_b5 hk) rfl) rfl ?_
        xnorm
        refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s.regs.r12.toBitVec) (us := x2.img.us) (by xent) hex0') (fun _ => ?_)
        xrun hk
      all_goals
        first
        | (rename_i hn5 hn6; rw [h12, tag_rd hq2.img.arena hnode2] at hn5 hn6
           have hsel : tagOf (Node.e (ctor f a)) ≠ 5 ∧ tagOf (Node.e (ctor f a)) ≠ 6 := ⟨tag_ne' hn5, tag_ne' hn6⟩)
        | (rename_i h5; rw [h12, tag_rd hq2.img.arena hnode2] at h5
           have hsel : tagOf (Node.e (ctor f a)) = 5 := tag_eq' h5 (by decide))
        | (rename_i h5; rw [h12, tag_rd hq2.img.arena hnode2] at h5
           have hsel : tagOf (Node.e (ctor f a)) = 6 := tag_eq' h5 (by decide))
        rcases bin_sel (f := f) (a := a) (c := tagOf (Node.e (ctor f a))) hk3 rfl with
          ⟨hc5, rfl, rfl⟩ | ⟨hc6, rfl, rfl⟩ | ⟨hc7, rfl, rfl⟩
      all_goals try (exfalso; omega)
      all_goals
        first
        | xcallHe hH.app with (⟨x2.st, x2.img, s1.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ :
            ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F3)
        | xcallHe hH.lam with (⟨x2.st, x2.img, s1.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ :
            ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F3)
        | xcallHe hH.pi with (⟨x2.st, x2.img, s1.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ :
            ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F3)
        case hd => omega
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.binC, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [memRegion_zero, SepProp.emp_sepConj]
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
        case hdf => rfl
        case hargs =>
          dsimp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hq2.img, hdf2, hda2, zext32_toNat rfl hf'32, zext32_toNat rfl ha'32⟩
        case hacc =>
          show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x2.img
          have h := hacc2.1
          rw [hB2, hS2, ← h14s, ← h15s] at h
          exact h
        case hstk => exact harea8.guard (slack := 0) (by omega)
        case hend =>
          intro ra' a' s'' hends hm'
          refine X86WP.Runs.done (Or.inl (Or.inr ⟨⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15,
            hends.2.2.2.2.1, ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2⟩, ?_⟩))
          · rw [hends.1]; exact GiveUp.exhausted
          · have h := hm'
            iterate 16 (try replace h := any_absorb h)
            exact h
        case hret =>
          intro s3 _
          refine wpS_open2 (fun st3 img3 hφ => ?_)
          obtain ⟨hmk3, hok3, hg3⟩ := hφ
          dsimp only [ConLecheX86.F2.Prove.Store.binC, callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hmk3 ⊢
          rw [memRegion_zero, SepProp.emp_sepConj]
          have hT3 : T.ok st3 img3 x2.tv := by
            first
            | exact hH.keep.app hmk3 hq2.img hok3 hg3 hq2.tab
            | exact hH.keep.lam hmk3 hq2.img hok3 hg3 hq2.tab
            | exact hH.keep.pi hmk3 hq2.img hok3 hg3 hq2.tab
          obtain ⟨hq3, hss3⟩ := hH.qstep x2 _ st3 img3 x2.tv _ rfl hq2 hmk3 hok3 hT3 hg3
            (by intro w hw; simp [cacheWordsQ2, Node.small] at hw)
            (ConLecheX86.Model.Store.PadsOK2.hot_ok hq2.img (by rfl) (fun _ h => by cases h) hmk3 hg3)
          have hms23 : MakeStep x2 { x2 with st := st3, img := img3 } :=
            ⟨rfl, rfl, hss3, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, id, rfl⟩
          have hfull : scaM x.a.n x.a.r x.x.st x.a.e = some (s3.regs.rax.toBitVec.toNat, st3) := by
            rw [hmod, hm1]
            simp only
            rw [hm2]
            simp only
            rw [hne, if_neg (show ¬ (false = true) by decide)]
            exact hmk3
          have hde : (x.x.st.decodeE x.a.e).isSome := hwf.decodes_of_node hnode
          have he'32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok3 (scaM_res hwf hnd hrd hde hfull).1).2.2
          simp only [StoreCells2]
          xrun hk
          xcut (.put { x2 with st := st3, img := img3 } s3.regs.rax.toBitVec.toNat)
          · exact ⟨⟨hsp, h14, h15, rfl, hkept, hbx, hbp, h12, hent0, hic⟩, rfl, he'32,
              MakeStep.trans hms12 hms23 hq2, hq3, hta2, hgen2.trans hgen1,
              memo_ext hwf2 hok3.wf hss3.1 hnd2 hrd2 hmo2, hfull⟩
          · rw [hlo1] at hm
            simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
              WalkArea]
            rw [hB2, hS2, ← h14s, ← h15s, e8, e16, e24, e32, e36, e40, e48, e56, e0, below8 h8,
              miss_fr_split s.regs.rsp.toBitVec]
            xsep hm

theorem r_miss {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hrec : (scaB T x.a.e).Meets 0 (Kraken.Labels.label! "subst_const_all")) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .miss := by
  rcases hvw : x.x.st.viewE? x.a.e with _ | v
  · intro s hpre
    obtain ⟨w, hw, -⟩ := hpre.2.2.2.2.2.2.2.2.2
    rw [hvw] at hw; cases hw
  · cases v with
    | app f a => exact r_miss_bin hk T hH N x R ra t hrec hvw (Or.inl ⟨rfl, rfl⟩)
    | lam f a => exact r_miss_bin hk T hH N x R ra t hrec hvw (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | forallE f a => exact r_miss_bin hk T hH N x R ra t hrec hvw (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | letE ty v b => exact r_miss_let hk T N x R ra t hvw
    | proj sn i y => exact r_miss_proj hk T N x R ra t hvw
    | _ =>
      intro s hpre
      obtain ⟨w, hw, hcw⟩ := hpre.2.2.2.2.2.2.2.2.2
      rw [hvw] at hw; cases hw; exact False.elim hcw
