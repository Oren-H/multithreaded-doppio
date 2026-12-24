import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

set_option maxHeartbeats 2000000 in
/-- **The entry**: the account. -/
theorem pn_entry {k : Nat} (hk : XInfixAt passCode k) (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts x R ra t).Region (passLaterC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hF⟩ := hpre
  have h14 := hF.r14
  have hw2 : WrOK (t.regs.r14.toBitVec + 58265672#64) 8 := by rw [h14]; exact hF.acc.2.2.2.2.2.2.1.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.v x.q))
  rw [pmem_split, ← h14]
  obtain ⟨rg, zm, fl, df, dm⟩ := s
  dsimp only at hr hdf hmem ⊢
  subst hr
  xrun hk
  · xcut (.bit x.q)
    · exact ⟨⟨hF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩, ⟨rfl, rfl, rfl⟩, hF.ok.ok.later, FrLater.Same.refl _⟩
    · rw [pmem_split, ← h14]
      xsep hm
  · generalize (_ + x.q.sum : BitVec 64) = V
    xcut (.bit { x.q with sum := V })
    · exact ⟨⟨hF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩, ⟨rfl, rfl, rfl⟩, hF.ok.ok.later.setSum _, FrLater.Same.refl _⟩
    · rw [pmem_split, ← h14]
      xsep hm

omit [XHost] in
/-- An entry more. -/
theorem qok_put {x : PLArgs} {q : FrLater.Img} {m : BitVec 64} (h : QOK x { q with n := m }) (hn : m.toNat < FrLater.CAP) {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h32 : n < 2 ^ 32)
    (hd : (x.st.decodeE n).isSome = true) (hlp : x.st.hasLP n = true) : QOK x { q with n := m + 1#64, ws := q.ws.set m.toNat (r.setWidth 32) } := by
  have e : (r.setWidth 32).toNat = n := by rw [BitVec.toNat_setWidth, hr]; exact Nat.mod_eq_of_lt h32
  exact ⟨h.1.put hn (by rw [e]; exact ⟨hd, hlp⟩), by show (q.ws.set m.toNat _).length = _; rw [List.length_set]; exact h.2⟩

set_option maxHeartbeats 2000000 in
/-- **The bit, and the type** goes into the list. -/
theorem pn_bit {k : Nat} (hk : XInfixAt passCode k) (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : FrLater.Img) :
    (pcuts x R ra t).Region (passLaterC.Outcome 0 x R ra t) (.bit q) := by
  xenter hk
  obtain ⟨hI, ⟨e2, e3, e4⟩, hq⟩ := hpre
  have hF := hI.fix
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hI.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hI.r15]; exact hF.r15
  have h8 := hF.r8
  have hdx : s.regs.rdx.toBitVec.toNat = x.t := by rw [e2]; exact hF.dx
  have hcx : s.regs.rcx.toBitVec.toNat = x.v' := by rw [e3]; exact hF.cx
  obtain ⟨hl1, hl2, hl3, hlp⟩ := root_live hF.ok hF.ok.dt
  obtain ⟨hv1, -, -, -⟩ := root_live hF.ok hF.ok.dv
  rw [← hdx] at hl1 hl2 hlp
  have hz1 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) = s.regs.rdx.toBitVec := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  have hz2 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec) = s.regs.rcx.toBitVec := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hF.acc.1
  obtain ⟨hQ1, hQ2, -⟩ := hF.acc.2.2.2.2.2.2.1
  have hw : WrOK (s.regs.r14.toBitVec + 58265664#64) 24 := by rw [h14]; exact hQ1
  have hnR : RdOK (s.regs.r14.toBitVec + 58265664#64) 8 := RdOK.of_wr (hw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
  have hC := FrLater.CAP_eq
  have hql : q.ws.length = 2097136 := by rw [← hC]; exact hq.1.1
  have hsame : q.ws.length = x.q.ws.length := hq.2
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.v q))
  rw [pmem_split, ← h14, ← h15]
  xstep 3
  ·
    xcut (.zero x.v q)
    · exact ⟨⟨hF, hI.rsp, hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15, hI.df⟩, ⟨hF.ok.ok.tabs, Tabs.Le.refl _⟩, hq⟩
    · rw [pmem_split, ← h14, ← h15]
      xsep hm
  have hb1 : t.regs.r8.toBitVec.toNat = 1 := by
    have h0 : (BitVec.setWidth 32 s.regs.r8.toBitVec == 0#32) = false := by assumption
    rw [e4] at h0
    rcases Nat.lt_or_ge t.regs.r8.toBitVec.toNat 1 with h | h
    · have h1 : t.regs.r8.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by show _ = 0; lia)
      rw [h1] at h0; exact absurd h0 (by decide)
    · lia
  xstep 2
  rw [hz1, hz2]
  xrun hk
  ·
    xcut (.full q)
    · exact ⟨⟨hF, hI.rsp, hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15, hI.df⟩, hq⟩
    · rw [pmem_split, ← h14, ← h15]
      xsep hm
  ·
    have hn : q.n.toNat < FrLater.CAP := by
      have h : (2097134#64).ult q.n = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
      lia
    xcut (.v q q.n)
    · exact ⟨⟨hF, hI.rsp, hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15, hI.df⟩, by rw [← e3], rfl, hn, hb1, hq⟩
    · rw [pmem_split, ← h14, ← h15]
      xsep hm
  ·
    have hn : q.n.toNat + 1 < FrLater.CAP := by
      have h : (2097134#64).ult q.n = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
      lia
    have hlpT : x.st.hasLP s.regs.rdx.toBitVec.toNat = true := by
      have h : (x.us.getD s.regs.rdx.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false := by assumption
      cases h1 : x.st.hasLP s.regs.rdx.toBitVec.toNat
      · rw [hlp.mpr h1] at h; exact absurd h (by decide)
      · rfl
    have hwE : WrOK (s.regs.r14.toBitVec + q.n * 4#64 + 58720320#64) 4 := by
      rw [ent_addr, h14]
      exact hQ2.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
    refine wpS_given (ent_wr (S := s.regs.r14.toBitVec) (i := q.n) (ws := q.ws) (v := BitVec.setWidth 32 s.regs.rdx.toBitVec) (by xent) ent_addr (by lia) (by lia)) (fun hw => ?_)
    xrun hk
    have he : (q.n + 1#64).toNat = q.n.toNat + 1 := by rw [BitVec.toNat_add]; show (q.n.toNat + 1) % 2 ^ 64 = _; lia
    xcut (.v { q with ws := q.ws.set q.n.toNat (BitVec.setWidth 32 s.regs.rdx.toBitVec) } (q.n + 1#64))
    · exact ⟨⟨hF, hI.rsp, hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15, hI.df⟩, by rw [← e3], rfl, by rw [he]; exact hn, hb1,
        qok_put (q := q) (m := q.n) hq (by lia) hdx (by lia) hF.ok.dt (by rw [← hdx]; exact hlpT)⟩
    · rw [pmem_split, ← h14, ← h15]
      xsep hm

set_option maxHeartbeats 2000000 in
/-- **The value** goes into the list. -/
theorem pn_v {k : Nat} (hk : XInfixAt passCode k) (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : FrLater.Img) (m0 : BitVec 64) :
    (pcuts x R ra t).Region (passLaterC.Outcome 0 x R ra t) (.v q m0) := by
  xenter hk
  obtain ⟨hI, e3, hax, hn, hb1, hq⟩ := hpre
  have hF := hI.fix
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hI.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hI.r15]; exact hF.r15
  have hcx : s.regs.rcx.toBitVec.toNat = x.v' := by rw [e3]; exact hF.cx
  obtain ⟨hl1, hl2, hl3, hlp⟩ := root_live hF.ok hF.ok.dv
  rw [← hcx] at hl1 hl2 hlp
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hF.acc.1
  obtain ⟨-, hQ2, -⟩ := hF.acc.2.2.2.2.2.2.1
  have hC := FrLater.CAP_eq
  have hql : q.ws.length = 2097136 := by rw [← hC]; exact hq.1.1
  have hsame : q.ws.length = x.q.ws.length := hq.2
  rw [hC] at hn
  subst hax
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.v q))
  rw [pmem_split, ← h14, ← h15]
  xrun hk
  ·
    xcut (.put q s.regs.rax.toBitVec)
    · exact ⟨⟨hF, hI.rsp, hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15, hI.df⟩, rfl, hb1, hq⟩
    · rw [pmem_split, ← h14, ← h15]
      xsep hm
  ·
    have hlpT : x.st.hasLP s.regs.rcx.toBitVec.toNat = true := by
      have h : (x.us.getD s.regs.rcx.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false := by assumption
      cases h1 : x.st.hasLP s.regs.rcx.toBitVec.toNat
      · rw [hlp.mpr h1] at h; exact absurd h (by decide)
      · rfl
    have hwE : WrOK (s.regs.r14.toBitVec + s.regs.rax.toBitVec * 4#64 + 58720320#64) 4 := by
      rw [ent_addr, h14]
      exact hQ2.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
    refine wpS_given (ent_wr (S := s.regs.r14.toBitVec) (i := s.regs.rax.toBitVec) (ws := q.ws) (v := BitVec.setWidth 32 s.regs.rcx.toBitVec) (by xent) ent_addr (by lia) (by lia)) (fun hw => ?_)
    xrun hk
    xcut (.put { q with ws := q.ws.set s.regs.rax.toBitVec.toNat (BitVec.setWidth 32 s.regs.rcx.toBitVec) } (s.regs.rax.toBitVec + 1#64))
    · exact ⟨⟨hF, hI.rsp, hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15, hI.df⟩, rfl, hb1,
        qok_put (q := q) (m := s.regs.rax.toBitVec) hq (by lia) hcx (by lia) hF.ok.dv (by rw [← hcx]; exact hlpT)⟩
    · rw [pmem_split, ← h14, ← h15]
      xsep hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
