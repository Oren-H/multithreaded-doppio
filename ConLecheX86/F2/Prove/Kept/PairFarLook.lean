import ConLecheX86.F2.Prove.Kept.PairFarWay

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Kept.PairFar

open ConLecheX86.F2.Prove.Kept.PairHome

/-! ## What stands at the address of a place -/

section
variable {h : HImg} {k : Key} {d : Nat} {A : BitVec 64}

/-- The offset of a place's address. -/
theorem off_at {o : Nat} (hA : A = h.base + BitVec.ofNat 64 (16 * way hLg k d)) (ho : o < 16) : (A + BitVec.ofNat 64 o - h.base).toNat = 16 * way hLg k d + o := by
  have hw : way hLg k d < 2 ^ 24 := (way_ok 24).lt k d
  have e : A + BitVec.ofNat 64 o - h.base = BitVec.ofNat 64 (16 * way hLg k d + o) := by
    rw [hA, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

theorem off_at0 (hA : A = h.base + BitVec.ofNat 64 (16 * way hLg k d)) : (A - h.base).toNat = 16 * way hLg k d := by
  have := off_at (o := 0) hA (by decide)
  rw [show A + BitVec.ofNat 64 0 - h.base = A - h.base by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  exact this

/-- A place's address as a number: nothing wraps. -/
theorem at_nat {m : Std.HashMap Key Bool} (hr : HRel h m) (hA : A = h.base + BitVec.ofNat 64 (16 * way hLg k d)) : A.toNat = h.base.toNat + 16 * way hLg k d := by
  have h1 := hr.way_lt k d
  have h2 := hr.wrap
  rw [hA, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- The number, the word of the pair and the answer's byte, as they are loaded from a place's address. -/
theorem num_at (hA : A = h.base + BitVec.ofNat 64 (16 * way hLg k d)) :
    (BitVec.setWidth 32 (h.ws.getD ((A + 12#64 - h.base).toNat / 8) 0#64 >>> (8 * ((A + 12#64 - h.base).toNat % 8)))).toNat = stamp (h.word1 k d) := by
  rw [off_at (o := 12) hA (by decide), show (16 * way hLg k d + 12) / 8 = 2 * way hLg k d + 1 by lia, show 8 * ((16 * way hLg k d + 12) % 8) = 32 by lia]
  show (BitVec.setWidth 32 (h.word1 k d >>> 32)).toNat = stamp (h.word1 k d)
  have := (h.word1 k d).isLt
  unfold stamp
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

theorem byte_at (hA : A = h.base + BitVec.ofNat 64 (16 * way hLg k d)) : (BitVec.setWidth 8 (h.ws.getD ((A + 8#64 - h.base).toNat / 8) 0#64)).toNat = (h.word1 k d).toNat % 2 ^ 8 := by
  rw [off_at (o := 8) hA (by decide), show (16 * way hLg k d + 8) / 8 = 2 * way hLg k d + 1 by lia]
  exact BitVec.toNat_setWidth ..
end

variable [XHost]

/-- The room of a caller of `pm_way` that has pushed eight bytes: the callee's 16, the return address, the eight. -/
theorem room32w (r : BitVec 64) : memRegion (r - 32#64) 32 = (memRegion (r - 32#64) 16 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  rw [show (32 : Nat) = 16 + 16 from rfl, memRegion_split _ 16 16 (by decide), show r - 32#64 + BitVec.ofNat 64 16 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r - 16#64) 8 8 (by decide), show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

inductive FCut | entry

def fcuts (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "pm_far"
  pre | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 32 ∗ (HCells s.regs.r14.toBitVec x.h ∗ R))
  meas | .entry => fun _ => 1

/-- The return of `pm_far`, said by the state `s` at its label. -/
theorem far_ret {x : WayArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {a : BitVec 64} (hreg : s.regs = t.regs) (hk0 : Kept t s)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs s st) (hkept : Kept s st)
    (hcx : st.regs.rcx.toBitVec = BitVec.ofNat 64 (farW x.m[x.k]?)) (h1 : st.regs.rax = s.regs.rax) (h2 : st.regs.rdx = s.regs.rdx) (h3 : st.regs.rsi = s.regs.rsi) (h4 : st.regs.rdi = s.regs.rdi)
    (h5 : st.regs.r8 = s.regs.r8) (h6 : st.regs.r10 = s.regs.r10)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 32#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ a)) ∗
      (HCells s.regs.r14.toBitVec x.h ∗ R)) : farC.Outcome 32 x R ra t ⟨st, ra⟩ := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsaved
  obtain ⟨k1, k2, k3, k4⟩ := hk0
  obtain ⟨j1, j2, j3, j4⟩ := hkept
  rw [hreg] at hrsp h1 h2 h3 h4 h5 h6 g1 g2 g3 g4 g5 g6 hm
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, ⟨g1, g2, g3, g4, g5, g6⟩, ?_⟩, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, ⟨hcx, h1, h2, h3, h4, h5, h6⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show BitVec.ofNat 64 32 = 32#64 from rfl, room32w]
  exact SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (pointsTo64_memRegion _ _))))) hm

set_option maxHeartbeats 4000000 in
theorem f_entry {k : Nat} (hk : XInfixAt codeF k) (hway : wayC.Meets 16 (Kraken.Labels.label! "pm_way")) (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : Kraken.X64.Stack.EntryAligned t) (hargs : farC.args x t) (hacc : farC.acc x t) (hstk : StackOK 32 t) :
    (fcuts x R ra t).Region (farC.Outcome 32 x R ra t) .entry := by
  xenter hk
  obtain ⟨hrel, hkey, hr8, hcl⟩ := id hargs
  obtain ⟨hS, hM⟩ := id hacc
  obtain ⟨hreg, hdf, hk0⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  unfold Kraken.X64.Stack.EntryAligned at hal
  rw [← hreg] at hr8 hcl hS hsr hsw hal
  have hnum : (⟨BitVec.setWidth 64 (BitVec.ofNat 32 x.h.num)⟩ : UInt64).toBitVec = BitVec.ofNat 64 x.h.num := by
    show BitVec.setWidth 64 (BitVec.ofNat 32 x.h.num) = _
    apply BitVec.eq_of_toNat_eq
    have := hrel.num_lt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  simp only [HCells]
  rw [room32w]
  xrun hk
  xcallHe hway with x (frame := F)
  case hd => decide
  case hmem =>
    simp only [wayC, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact ⟨hS, hM⟩
  case hstk =>
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hargs => exact ⟨hrel, hkey, hr8, hnum, hcl⟩
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 hres
    obtain ⟨⟨d, hend, hax⟩, e1, e2, e3, e4, e5, e6, e7⟩ := hres
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hax e1 e2 e3 e4 e5 e6 e7
    simp only [wayC, HCells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hwl := hrel.way_lt x.k d
    have hwr := hrel.wrap
    have hT : RdOK x.h.base (8 * x.h.ws.length) := RdOK.of_wr hM
    have hA' := at_nat hrel hax
    xrun hk
    ·
      have h1 := ne_of_beq (show (BitVec.setWidth 32 _ == _) = false by assumption)
      rw [num_at hax, e6, hnum, num32 hrel.num_lt] at h1
      xend
      refine far_ret (a := s.regs.rax.toBitVec) hreg hk0 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ rfl e2 e3 e4 e5 e7 ?_
      · rw [hrel.miss hend.1 h1]; rfl
      · simp only [HCells]; xsep hm
    ·
      have h1 := congrArg BitVec.toNat (show BitVec.setWidth 32 _ = _ by assumption)
      rw [num_at hax, e6, hnum, num32 hrel.num_lt] at h1
      obtain ⟨h2, h3⟩ := hend.2 h1
      have hb := hrel.byte_eq x.k d
      xend
      refine far_ret (a := s.regs.rax.toBitVec) hreg hk0 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ rfl e2 e3 e4 e5 e7 ?_
      · rw [hrel.hit h1 h2 h3 ⟨hkey.1, hkey.2.1⟩]
        generalize decide ((x.h.word1 x.k d).toNat % 2 ^ 8 = 1) = r at hb ⊢
        show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 _) + 1#32) = BitVec.ofNat 64 (r.toNat + 1)
        apply BitVec.eq_of_toNat_eq
        have := r.toNat_le
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, byte_at hax, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        lia
      · simp only [HCells]; xsep hm

/-- **`pm_far` meets its contract.** -/
theorem pm_far_code {k : Nat} (hk : XInfixAt codeF k) (hway : wayC.Meets 16 (Kraken.Labels.label! "pm_way")) : farC.Meets 32 (Kraken.Labels.label! "pm_far") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fcuts x R ra t).runs_label (fun | .entry => f_entry hk hway x R ra t hal hargs hacc hstk) .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem

end ConLecheX86.F2.Prove.Kept.PairFar
