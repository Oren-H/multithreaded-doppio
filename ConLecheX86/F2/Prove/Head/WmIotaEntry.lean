import ConLecheX86.F2.Prove.Head.WmIotaCuts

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

section Entry

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **A read of a CREC's word, stated by the proof**: `r` the CREC's address, `c` = 8 j + b the byte, inside a step goal whose memory holds the knot's cells. -/
theorem wpS_crec {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {S B : BitVec 64}
    {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} (j b c : Nat) (w : Width)
    (hP : P ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B xc ∗ F) (hE : ∀ S, EnvCells S xc.env ⊢ (a ↦₆₄* ws) ∗ anyHeap)
    (hw : WrOK a (8 * ws.length)) (hN : 8 * ws.length ≤ 2 ^ 64) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b) (hin : b + w.bytes ≤ 8)
    (hj : o + j < ws.length)
    (h : MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w (BitVec.ofNat w.bits (ConLecheX86.Prove.Store.fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) →
      RdOK (r + BitVec.ofNat 64 c) w.bytes → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  h (IotaRecA.rd_fld (IotaRecA.kcells_env W hP (hE S)) hr hc hin hj) (IotaRecA.rdok_fld hw hr (by omega) hN)

set_option maxHeartbeats 8000000 in
/-- The entry block: the frame, the registers kept, the type and `mI + 1`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hsp, hsaved, hdf, hkept, hEA⟩ := hpre
  obtain ⟨h14, h15, hal, harea, hlo, hφn, hφt, hregs, hxi, hrep, hacc⟩ := id hEA
  obtain ⟨hdi, hsi, hdx, hcx, h8, hlive, hus, hc, hty, hrn, hcn⟩ := id hregs
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14]
  xrun hk
  case ht =>
    xend
    unfold wmIotaC
    rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlo1 : x.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact Nat.le_trans hlo hguard
    have h0 : E0 W n x s := ⟨hEA, hlo1⟩
    have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
    obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := harea.guard h72
    rw [frame9 h72]
    obtain ⟨ws, lim, o, hR, hcr, hlim, hwr, hbN, hE⟩ := IotaRecA.crec_split hxi hrep.2.2.1.1 hacc.2.2.1
    have ho6 := hcr.1
    obtain ⟨-, hcn1, hcl, hct, hck, hci, hcm, hcp, hcrl, hcru⟩ := id hcr
    have hbx : s.regs.rdi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := by rw [hdi, hR]
    have htl : LiveE x.σ.store x.a.cv.type := by
      obtain ⟨_, he⟩ := Option.isSome_iff_exists.1 hty; exact live_of_decodeE he
    have ht32 : x.a.cv.type < 2 ^ 32 := htl.lt32 hrep.1.wf
    have hm32 : x.a.m < 2 ^ 32 := hlive.lt32 hrep.1.wf
    have hu32 : x.a.us < 2 ^ 32 := by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hus
      exact (handle_bounds hrep.1.wf (ConLecheX86.Link.node?_of_viewLs hl)).2
    have hmI32 : x.a.mI < 2 ^ 32 := by rw [← hcm]; exact Nat.mod_lt _ (by decide)
    have hbl : 8 * ws.length ≤ 2 ^ 64 := by omega
    xrun hk
    refine wpS_crec W 2 0 16 .W32 (S := s.regs.r14.toBitVec) (B := x.B) (xc := x.x) (by xent) hE hwr hbl hbx rfl (by decide) (by omega) fun hrd1 hok1 => ?_
    refine wpS_crec W 3 0 24 .W32 (S := s.regs.r14.toBitVec) (B := x.B) (xc := x.x) (by xent) hE hwr hbl hbx rfl (by decide) (by omega) fun hrd2 hok2 => ?_
    simp only [Nat.mul_zero] at hrd1 hrd2
    xrun hk
    xcut (.peel (x.a.mI + 1) x.a.cv.type)
    · refine ⟨h0, ⟨rfl, by first | rfl | exact hdf, hkept, rfl, rfl, hdi, hsi, ?_⟩, ?_, ?_, ?_, trivial, Nat.le_refl _, htl, rfl⟩
      · exact sw32 hdx hu32
      · exact sw32 hcx hm32
      · exact (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hct).trans (zx32 ht32)
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 0 32)) + 1#64).toNat = x.a.mI + 1
        have e : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0#64) 0 32))).toNat = x.a.mI :=
          (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hcm).trans (zx32 hmI32)
        rw [BitVec.toNat_add, e]; simp only [BitVec.toNat_ofNat]; omega
    · unfold FMem
      rw [frame_rel]
      simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14]
      xsep hm
    · show 2 ^ 69 + (x.a.mI + 1) < 2 ^ 70
      omega

omit [XHost] in
theorem meas_w {h : Nat} (hh : h < 2 ^ 32) : 2 ^ 68 + h < 2 ^ 69 + (0 + 1) := by omega

set_option maxHeartbeats 8000000 in
/-- The peel: one product a round; behind the last one the major's spine is walked. -/
theorem r_peel {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (j h : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.peel j h) := by
  xenter hk
  obtain ⟨h0, hf, h13, hrax, hrcx, hj1, hjm, hlive, hpeel⟩ := hpre
  have hrep := h0.hrep
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hB : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ h0.hacc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hrb : s.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hml : LiveE x.σ.store x.a.m := h0.hregs.2.2.2.2.2.1
  have hm32 : x.a.m < 2 ^ 32 := hml.lt32 hrep.1.wf
  simp only [FMem, KCells, StoreCells2]
  rw [← hB15]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hS0 : SP W x x.σ x.x x.φ := ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  xrun hk
  ·
    rename_i hne
    rw [hrax] at hne
    have hnf := IotaRecA.tag_ne7 htag hne
    have hpf : (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = false := by
      rw [hpeel]
      unfold Red.peelPisS
      rw [hv]
      cases v with
      | forallE a b => exact absurd rfl (hnf a b)
      | _ => rfl
    xcut (.none x.σ x.x x.φ)
    · exact ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hS0, wi_peel hpf⟩
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · show 0 < 2 ^ 69 + (j' + 1)
      omega
  ·
    rename_i h7 hr1
    rw [hrax] at h7
    obtain ⟨dom, body, rfl⟩ := IotaRecA.tag_eq7 htag h7
    have hpk : x.x.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 body := hfl1.2
    obtain ⟨hdw, hbw, hld, hlb⟩ := ConLecheX86.Prove.F7.IotaRecA.forall_kids2 hrep.1.wf hv
    have hj2 : j' ≠ 0 := by
      intro h0; subst h0
      have : s.regs.rcx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [hrcx]; rfl)
      rw [this] at hr1; exact absurd hr1 (by decide)
    xcut (.peel j' body)
    · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, h13, ?_, ?_, by omega, by omega, hlb, ?_⟩
      · exact IotaRecA.ld_hi hrax hpk (Nat.lt_trans hbw hh32)
      · show (s.regs.rcx.toBitVec - 1#64).toNat = j'
        rw [BitVec.toNat_sub, hrcx]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hpeel]
        show (match x.σ.store.viewE? h with
          | some (.forallE _ b) => Red.peelPisS x.σ.store j' b
          | _ => none) = _
        rw [hv]
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · show 2 ^ 69 + j' < 2 ^ 69 + (j' + 1)
      omega
  ·
    rename_i h7 hr1 _
    rw [hrax] at h7
    obtain ⟨dom, body, rfl⟩ := IotaRecA.tag_eq7 htag h7
    have hj0 : j' = 0 := by
      have := congrArg BitVec.toNat hr1; rw [hrcx] at this; simp at this; omega
    subst hj0
    have hps : (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true := by
      rw [hpeel]
      show (match x.σ.store.viewE? h with
        | some (.forallE _ b) => Red.peelPisS x.σ.store 0 b
        | _ => none).isSome = true
      rw [hv]
      rfl
    xcut (.w 0 x.a.m)
    · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, h13, ?_, trivial, hml, hps, rfl, rfl⟩
      exact sw32 h13 hm32
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact meas_w hm32

end Entry

end ConLecheX86.F2.Prove.F7.WmIota
