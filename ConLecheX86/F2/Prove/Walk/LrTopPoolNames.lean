import ConLecheX86.F2.Prove.Walk.LrTopPoolS

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Hand.Lx (poolBase PoolOK PoolGot PoolExt RecOK bumpOf idxCell recN namesAt poolRec0 poolBytes poolLimit poolIdxN NaP NaEnt naKey naVal naOff poolExt_na)
open ConLecheX86.Hand.Lx.PoolIntern (pm MW ult_t ult_f and_mask off_eq rdBase rdPool npc_ea npc_eq32 got_found ap_add_toNat ap_lit_toNat)

namespace ConLecheX86.F2.Prove.Walk.LrTopPool

variable [XHost]

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (a : PA) (hf : Facts a) (hn : NFacts a)

/-- The end below the stack limit: nothing has changed. -/
def exh (a : PA) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cl_exhausted" ∧ Kept a.t st.data ∧ Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) st.data.dmem

/-- The one cut of that way. -/
def exhCuts (a : PA) : Cuts Unit where
  lab _ := "inst_lr__names"
  pre _ := fun s => Kept a.t s
  mem _ := fun s => Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)
  meas _ := fun _ => 0

include hk in
/-- **The look at the stack, below the limit.** -/
theorem r_exh {lim : BitVec 64} (hr : LimRd a lim) (hlt : a.t.regs.rsp.toBitVec.toNat < lim.toNat) (i : Unit) : (exhCuts a).Region (exh a) i := by
  xenter hk
  have hK := hpre
  obtain ⟨r0, m0⟩ := hr
  replace m0 := m0 (((s.regs.r14.toBitVec + 3632#64) ↦₆₄ a.lxb) ∗ (poolBase a.lxb ↦₆₄* a.pws))
  rw [← hK.r14] at r0 m0
  replace m0 : MemRd (Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)) (s.regs.r14.toBitVec + 56#64) .W64 lim := m0
  rw [← hK.rsp] at hlt
  have hu : s.regs.rsp.toBitVec.ult lim = true := by rw [BitVec.ult_eq_decide]; exact decide_eq_true hlt
  xrun hk
  case h.hf => exact absurd (hu.symm.trans (by assumption)) (by decide)
  xend
  refine ⟨rfl, hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  show Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) m
  rw [← hK.r14]; exact hm

include hk hf hn in
/-- **The question to NA**, behind the look at the stack. -/
theorem r_names {lim : BitVec 64} (hr : LimRd a lim) (hle : lim.toNat ≤ a.t.regs.rsp.toBitVec.toNat) : (cuts a).Region (post a) .names := by
  xenter hk
  have hK := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hrdP, hks, h10⟩ := id hf
  have hlen : a.pws.length = 2097152 := hpok.1
  obtain ⟨r0, m0⟩ := hr
  replace m0 := m0 (((s.regs.r14.toBitVec + 3632#64) ↦₆₄ a.lxb) ∗ (poolBase a.lxb ↦₆₄* a.pws))
  rw [← hK.r14] at r0 m0
  replace m0 : MemRd (Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)) (s.regs.r14.toBitVec + 56#64) .W64 lim := m0
  rw [← hK.rsp] at hle
  have hu : s.regs.rsp.toBitVec.ult lim = false := by rw [BitVec.ult_eq_decide]; exact decide_eq_false (Nat.not_lt.mpr hle)
  xrun hk
  case ht => exact absurd (hu.symm.trans (by assumption)) (by decide)
  clear r0 m0
  obtain ⟨⟨r1, m1⟩, r2, m2⟩ := hn.rd (((s.regs.r14.toBitVec + 3632#64) ↦₆₄ a.lxb) ∗ (poolBase a.lxb ↦₆₄* a.pws))
  rw [← hK.rsp] at r1 m1
  rw [← hK.r15] at r2 m2
  replace m1 : MemRd (Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)) (s.regs.rsp.toBitVec + 56#64) .W64 a.Lw := m1
  replace m2 : MemRd (Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)) (s.regs.r15.toBitVec + a.Lw * 4#64 + 8#64) .W32 a.nm := m2
  have hbs : a.lxb = s.regs.r14.toBitVec + 301989888#64 := by rw [hK.r14]; exact hn.base
  have h10s : s.regs.r10.toBitVec.toNat = a.n := by rw [hK.r10]; exact h10
  have hi := ix_lt a
  have hMW : a.n < MW := Nat.lt_trans hn32 (by decide)
  xstep 5
  clear r1 m1 r2 m2
  rw [show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 a.nm + BitVec.setWidth 64 a.nm) &&& 65520#32) = BitVec.ofNat 64 (16 * a.ix) from ix_off a]
  obtain ⟨e0, e8, m0, m8⟩ := na_cells hbs hlen
  have k0 : RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * a.ix) + 335478784#64) 8 := RdOK.within hrdP (by rw [e0]; simp only [poolBytes, naOff]; omega)
  have k8 : RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * a.ix) + 335478792#64) 8 := RdOK.within hrdP (by rw [e8]; simp only [poolBytes, naOff]; omega)
  by_cases hkey : naKey a.pws a.ix = BitVec.setWidth 64 a.nm
  · obtain ⟨pa, hv, em, hpa, hgot⟩ := na_rec hn hpok hkl hkey
    have km : RdOK (naVal a.pws a.ix - 4#64) 4 := RdOK.within hrdP (by rw [em]; simp only [poolBytes]; omega)
    have mm := ConLecheX86.Hand.Lx.PoolIntern.rdPool (S := s.regs.r14.toBitVec) (F := a.F) (W := a.pws) em (by omega)
    rw [hkey] at m0
    generalize naVal a.pws a.ix = v at m8 hv em km mm
    replace m0 := And.intro k0 m0
    replace mm := And.intro km mm
    clear k0 km
    xstep 1
    clear k8 m8
    obtain ⟨k0, m0⟩ := m0
    xstep 1
    clear k0 m0
    obtain ⟨km, mm⟩ := mm
    xrun hk stops ["inst_lr__pin", "inst_lr__nh"]
    ·
      rename_i _ heq
      have hu : u32Of a.pws (pa - 1) = a.n := by
        have e := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, h10s] at e
        have hu : u32Of a.pws (pa - 1) < 2 ^ 32 := Nat.mod_lt _ (by decide)
        omega
      xend
      refine ⟨rfl, hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, a.pws, hn.now hpok, ?_, Or.inr ⟨pa, hgot hu, hv⟩⟩
      show Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) m
      rw [← hK.r14]; exact hm
    · xcut (.nh 0)
      · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial, hn1⟩
      · exact hm
      · show 2 * MW + (a.n - 0) < 2 * MW + a.n + 1; omega
    ·
      xcut (.nh 0)
      · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial, hn1⟩
      · exact hm
      · show 2 * MW + (a.n - 0) < 2 * MW + a.n + 1; omega
  · generalize naKey a.pws a.ix = q at m0 hkey
    generalize naVal a.pws a.ix = v at m8
    replace m0 := And.intro k0 m0
    clear k0
    xstep 1
    clear k8 m8
    obtain ⟨k0, m0⟩ := m0
    xrun hk stops ["inst_lr__pin", "inst_lr__nh"]
    xcut (.nh 0)
    · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial, hn1⟩
    · exact hm
    · show 2 * MW + (a.n - 0) < 2 * MW + a.n + 1; omega

end ConLecheX86.F2.Prove.Walk.LrTopPool
