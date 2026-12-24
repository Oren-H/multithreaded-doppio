import ConLecheX86.F2.Again.Restart.Areas
import ConLecheX86.F2.Again.Mark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Again.Restart

/-- The entry and the loop. -/
def codeCopy : Program := r0 ++ r1

inductive CCut | entry | loop (i : Nat)

variable [XHost]

def ccuts (ws vs : List (BitVec 64)) (F : SepProp) (t : MachineData) : Cuts CCut where
  lab | .entry => "cap_restart" | .loop _ => "cap_restart__w"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false
    | .loop i => fun s => Held t s ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * i) ∧ i < 512
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.r14.toBitVec ↦₆₄* vs) ∗ ((s.regs.r14.toBitVec + 57737216#64) ↦₆₄* ws) ∗ F)
    | .loop i => fun s => SepProp.Satisfies ((s.regs.r14.toBitVec ↦₆₄* pre i ws vs) ∗ ((s.regs.r14.toBitVec + 57737216#64) ↦₆₄* ws) ∗ F)
  meas
    | .entry => fun _ => 513
    | .loop i => fun _ => 512 - i

theorem cr_entry {k : Nat} (hk : XInfixAt codeCopy k) (ws vs : List (BitVec 64)) (F : SepProp) (t : MachineData) (T : MachineState → Prop) :
    (ccuts ws vs F t).Region T .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf⟩ := hpre
  xrun hk
  xcut (.loop 0)
  · exact ⟨⟨by rw [← hsp], hsaved, hdf⟩, by simp⟩
  · rw [pre_zero]
    exact hm

set_option maxHeartbeats 1000000 in
theorem cr_loop {k e : Nat} (hk : XInfixAt codeCopy k) (he : k + codeCopy.length = e) (ws vs : List (BitVec 64)) (hw : ws.length = 512) (hv : vs.length = 512) (F : SepProp) (t : MachineData)
    (hwr : WrOK t.regs.r14.toBitVec 4096) (hrd : RdOK (t.regs.r14.toBitVec + 57737216#64) 4096) (T : MachineState → Prop)
    (h : ∀ s', Held t s' → wpS [] (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s'
      (Satisfies ((t.regs.r14.toBitVec ↦₆₄* ws) ∗ ((t.regs.r14.toBitVec + 57737216#64) ↦₆₄* ws) ∗ F))) (i : Nat) :
    (ccuts ws vs F t).Region T (.loop i) := by
  xenter hk
  obtain ⟨hs, hcx, hi⟩ := hpre
  have h14 := hs.r14
  have hlen : (pre i ws vs).length = 512 := by rw [pre_length (hw.trans hv.symm) (by lia), hw]
  have b1 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwr
  have hcn : s.regs.rcx.toBitVec.toNat = 8 * i := by rw [hcx, BitVec.toNat_ofNat]; lia
  have oC : (s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 57737216#64 - (s.regs.r14.toBitVec + 57737216#64)).toNat = 8 * i := by
    rw [← hcn]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have wC : RdOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 57737216#64) 8 := by
    rw [← h14] at hrd; exact hrd.within (by rw [oC]; lia)
  rw [← h14] at h
  generalize hC : s.regs.r14.toBitVec + 57737216#64 = C at oC h ⊢
  have hj : s.regs.rcx.toBitVec.toNat / 8 = i := by lia
  have hb : s.regs.rcx.toBitVec.toNat / 8 < (pre i ws vs).length := by lia
  have hb' : 8 * i / 8 < ws.length := by lia
  have hset : (pre i ws vs).set i (ws.getD (8 * i / 8) 0#64) = pre (i + 1) ws vs := by
    rw [show 8 * i / 8 = i by lia]; exact pre_succ (hw.trans hv.symm) (by lia)
  have hnx : (s.regs.rcx.toBitVec + 8#64).toNat = 8 * (i + 1) := by rw [BitVec.toNat_add, hcn, BitVec.toNat_ofNat]; lia
  xrun hk
  ·
    rename_i hne
    have hi' : i + 1 < 512 := by
      have : (s.regs.rcx.toBitVec + 8#64).toNat ≠ 4096 := fun e => by
        have := BitVec.eq_of_toNat_eq (x := s.regs.rcx.toBitVec + 8#64) (y := 4096#64) (by rw [e]; rfl)
        simp [this] at hne
      lia
    xcut (.loop (i + 1))
    · exact ⟨⟨hs.rsp, hs.saved, hs.df⟩, BitVec.eq_of_toNat_eq (by rw [hnx, BitVec.toNat_ofNat]; lia), hi'⟩
    · rw [oC, hj, hset] at hm
      rw [hC]
      xsep hm
    · lia
  ·
    rename_i heq
    have hi' : i + 1 = 512 := by
      have := congrArg BitVec.toNat heq
      rw [hnx] at this
      have e : (4096#64 : BitVec 64).toNat = 4096 := rfl
      lia
    subst he
    refine wpS_conseq (M' := Satisfies _) (fun m hm => ?_) (wpS_mono (fun _ hr => hr.mono fun _ => Or.inl) (fun _ _ hr => hr.mono fun _ => Or.inl) (h _ ?_))
    · rw [oC, hj, hset, hi', ← hw, pre_full (hw.trans hv.symm)] at hm
      xsep hm
    · exact ⟨hs.rsp, hs.saved, hs.df⟩

/-- **The copy back**, from the entry to the end of the loop. -/
theorem copy_walk {k e : Nat} (hk : XInfixAt codeCopy k) (he : k + codeCopy.length = e) (ws vs : List (BitVec 64)) (hw : ws.length = 512) (hv : vs.length = 512) (F : SepProp) (t : MachineData)
    (hdf : t.df = false) (hwr : WrOK t.regs.r14.toBitVec 4096) (hrd : RdOK (t.regs.r14.toBitVec + 57737216#64) 4096) (T : MachineState → Prop)
    (hmem : t.dmem ⊨ (t.regs.r14.toBitVec ↦₆₄* vs) ∗ ((t.regs.r14.toBitVec + 57737216#64) ↦₆₄* ws) ∗ F)
    (h : ∀ s', Held t s' → wpS [] (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s'
      (Satisfies ((t.regs.r14.toBitVec ↦₆₄* ws) ∗ ((t.regs.r14.toBitVec + 57737216#64) ↦₆₄* ws) ∗ F))) :
    Runs (Kraken.Labels.label! "cap_restart") t T :=
  (ccuts ws vs F t).runs_label
    (fun | .entry => cr_entry hk ws vs F t T
         | .loop i => cr_loop hk he ws vs hw hv F t hwr hrd _ (fun s' hs' m hm => (h s' hs' m hm)) i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf⟩ hmem

end ConLecheX86.F2.Again.Restart
