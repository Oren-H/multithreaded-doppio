import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Mem
import ConLecheX86.F2.Prove.F9.UcShape

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Lp (LpKind LpSpec PsOK names lpKind kidsW)
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells ls_len ls_kid rd_lp2 contains_true)
open ConLecheX86.F2.Prove.F9.Uc (rd_live2)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

/-- **One node more waits**: it stands below one that waits. -/
theorem Inv.push {st : Store} {P : List Handle} {h c k : Handle} {V W : List Handle} (H : Inv st P h V (c :: W)) (hk : k < c) (hv : ∃ w, st.node? k = some w ∧ LpKind w) :
    Inv st P h V (c :: k :: W) := by
  have move : ∀ j, j ∈ c :: W → j ∈ c :: k :: W := fun j hj => by
    rcases List.mem_cons.mp hj with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine ⟨fun n hn => ?_, H.root.imp id (move h), fun j hj => ?_⟩
  · obtain ⟨w, h1, h2, h3, h4⟩ := H.met n hn
    exact ⟨w, h1, h2, h3, fun j a b => (h4 j a b).imp id (move j)⟩
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact H.wait j List.mem_cons_self
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hk (H.wait c List.mem_cons_self).1), hv⟩
      · exact H.wait j (List.mem_cons_of_mem _ hj)

variable [XHost]

/-- The same facts behind steps that change none of the walk's registers. -/
theorem Com.keep {ans : Handle → Option Bool} {x : LArgs} {t s s' : MachineData} {g : G} {V : List Handle} (h : Com ans x t s g V)
    (hs : s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdx = s.regs.rdx ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r8 = s.regs.r8 ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧
      s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.df = s.df) : Com ans x t s' g V := by
  obtain ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩ := h.no hs
  exact ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩

set_option maxHeartbeats 1000000 in
theorem r_param {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c n : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.param g c n) := by
  xenter hk
  obtain ⟨hcom, hdi, hinv, hv, hu, hf, hn32⟩ := hpre
  obtain ⟨⟨hargs, hacc, hlim⟩, rk, htab, hlow⟩ := id hcom
  obtain ⟨h14, h15, hbx, h12, -, hwf, har, -, -, hps, hspec, hal, hfr, hst, hlo, hA⟩ := id hargs
  obtain ⟨hrB, hrP, hrL, hrG, hwA, hsa⟩ := id hacc
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [rk.r12]; exact h12
  have h15s : s.regs.r15.toBitVec = x.B := by rw [rk.r15]; exact h15
  obtain ⟨hl1, hl2, hl3, hl4⟩ := rd_live2 hwf har hv
  have hc32 : (c : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have e1 : s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64 = x.B + BitVec.ofNat 64 (4 * (c + 2)) := by
    rw [h15s]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hdi]; simp only [Handle] at *; lia
  have m1 := rd_unit (R := R) (ra := ra) (t := t) (g := g) e1 hu
  rw [hf] at m1
  have r1 : RdOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64) 4 := by
    rw [e1]; refine hrB.within ?_
    rw [show x.B + BitVec.ofNat 64 (4 * (c + 2)) - x.B = BitVec.ofNat 64 (4 * (c + 2)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have m2 : MemRd (Satisfies (WMem x R ra t g)) s.regs.r12.toBitVec .W32 (x.pv.getD 0 0#32) := rd_name (by rw [h12s]; simp) hps.1
  have r2 : RdOK s.regs.r12.toBitVec 4 := by rw [h12s]; exact hrP.within (by rw [BitVec.sub_self]; have := hps.1; simp; lia)
  have hp32 := (x.pv.getD 0 0#32).isLt
  have hz : (BitVec.setWidth 64 (x.pv.getD 0 0#32)).toNat = (x.pv.getD 0 0#32).toNat := by rw [BitVec.toNat_setWidth]; lia
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  xrun hk
  · xcut (.no { g with V := c :: g.V })
    · exact hcom.no ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hm
    · simp only [turns]; lia
  · rename_i hc
    have hc := of_decide_eq_false (show decide (s.regs.r10.toBitVec.toNat < (BitVec.setWidth 64 (x.pv.getD 0 0#32)).toNat) = false from hc)
    xcut (.scan g c n (x.pv.getD 0 0#32).toNat)
    · exact ⟨hcom.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hinv, hv, rfl, hn32, hz, by have := hps.2; lia⟩
    · exact hm
    · simp only [turns]
      have : (s.regs.r10.toBitVec - BitVec.setWidth 64 (x.pv.getD 0 0#32)).toNat = s.regs.r10.toBitVec.toNat - (x.pv.getD 0 0#32).toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia), hz]
      lia

set_option maxHeartbeats 1000000 in
/-- **The search**: from the list's end; a name found answers the node. -/
theorem r_scan {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c n : Handle) (i : Nat) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.scan g c n i) := by
  xenter hk
  obtain ⟨hcom, hinv, hv, hax, hn32, hcx, hi⟩ := hpre
  obtain ⟨⟨hargs, hacc, hlim⟩, rk, htab, hlow⟩ := id hcom
  obtain ⟨h14, h15, hbx, h12, -, hwf, har, -, -, hps, hspec, hal, hfr, hst, hlo, hA⟩ := id hargs
  obtain ⟨hrB, hrP, hrL, hrG, hwA, hsa⟩ := id hacc
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [rk.r12]; exact h12
  have hp32 := (x.pv.getD 0 0#32).isLt
  have hpl := hps.2
  have hax32 : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 n := by
    rw [hax]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  by_cases hi0 : i = 0
  ·
    have hc : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = true := by rw [hcx, hi0]; rfl
    xrun hk
    all_goals try (exfalso; have h : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = false := by assumption
                   rw [hc] at h; exact absurd h (by decide))
    xcut (.no { g with V := c :: g.V })
    · exact hcom.no ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hm
    · simp only [turns]; lia
  · have hc : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = false := by rw [hcx]; simp; lia
    have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = i - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcx]; simp; lia), hcx]; rfl
    have e1 : s.regs.r12.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 4#64 + 4#64 = x.ps + BitVec.ofNat 64 (4 * i) := by
      rw [h12s]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hcx1]; lia
    have m1 := rd_name (R := R) (ra := ra) (t := t) (g := g) e1 hi
    have r1 : RdOK (s.regs.r12.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 4#64 + 4#64) 4 := by
      rw [e1]; refine hrP.within ?_
      rw [show x.ps + BitVec.ofNat 64 (4 * i) - x.ps = BitVec.ofNat 64 (4 * i) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
    xrun hk
    all_goals try (exfalso; have h : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = true := by assumption
                   rw [hc] at h; exact absurd h (by decide))
    ·
      xcut (.scan g c n (i - 1))
      · exact ⟨hcom.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hinv, hv, hax, hn32, hcx1, by lia⟩
      · exact hm
      · simp only [turns]; lia
    ·
      rename_i he
      rw [hax32] at he
      have he' : (x.pv.getD (i - 1 + 1) 0#32).toNat = n := by
        rw [show i - 1 + 1 = i by lia, he, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn32
      have hown : OwnOK (names x.pv) (.l (.param n)) := contains_true (by lia) he'
      xcut (.pop { g with V := c :: g.V })
      · exact ⟨hcom.no ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          hinv.step hwf.toWF hv trivial hown (fun _ h => h) (fun _ h => by cases h) fun _ h => .inl h⟩
      · exact hm
      · simp only [turns]; lia

set_option maxHeartbeats 1000000 in
/-- **A level list**: its length is paid. -/
theorem r_list {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) (ls : List Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.list g c ls) := by
  xenter hk
  obtain ⟨hcom, hdi, hinv, hv⟩ := hpre
  obtain ⟨⟨hargs, hacc, hlim⟩, rk, htab, hlow⟩ := id hcom
  obtain ⟨h14, h15, hbx, h12, -, hwf, har, -, -, hps, hspec, hal, hfr, hst, hlo, hA⟩ := id hargs
  obtain ⟨hrB, hrP, hrL, hrG, hwA, hsa⟩ := id hacc
  have h15s : s.regs.r15.toBitVec = x.B := by rw [rk.r15]; exact h15
  obtain ⟨hl1, hl2, hl3, hl4⟩ := rd_live2 hwf har hv
  have hwds : (Node.ls ls).units = 2 * (2 + (ls.length + 1) / 2) := rfl
  obtain ⟨hlen, hlen32⟩ := ls_len hwf.toWF har hv
  have hc32 : (c : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have e1 : s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64 = x.B + BitVec.ofNat 64 (4 * (c + 2)) := by
    rw [h15s]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hdi]; simp only [Handle] at *; lia
  have m1 := rd_unit8 (R := R) (ra := ra) (t := t) (g := g) e1 (by simp only [Handle] at *; lia)
  rw [hlen] at m1
  have r1 : RdOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64) 8 := by
    rw [e1]; refine hrB.within ?_
    rw [show x.B + BitVec.ofNat 64 (4 * (c + 2)) - x.B = BitVec.ofNat 64 (4 * (c + 2)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hz : (BitVec.ofNat 64 ls.length).toNat = ls.length := by rw [BitVec.toNat_ofNat]; lia
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  xrun hk
  · xcut (.no { g with V := c :: g.V })
    · exact hcom.no ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hm
    · simp only [turns]; lia
  · rename_i hc
    have hc := of_decide_eq_false (show decide (s.regs.r10.toBitVec.toNat < (BitVec.ofNat 64 ls.length).toNat) = false from hc)
    xcut (.item g c ls ls.length)
    · refine ⟨hcom.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hinv, hv, hz, Nat.le_refl _, ?_, fun j hj h => absurd hj (by lia)⟩
      show s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 16#64 = _
      rw [h15s]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hdi]; simp only [Handle] at *; lia
    · exact hm
    · simp only [turns]
      have : (s.regs.r10.toBitVec - BitVec.ofNat 64 ls.length).toNat = s.regs.r10.toBitVec.toNat - ls.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia), hz]
      lia

set_option maxHeartbeats 1000000 in
/-- **The items**: from the list's end; an item with a level name waits. -/
theorem r_item {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) (ls : List Handle) (i : Nat) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.item g c ls i) := by
  xenter hk
  obtain ⟨hcom, hinv, hv, hcx, hi, h9, hall⟩ := hpre
  obtain ⟨⟨hargs, hacc, hlim⟩, rk, htab, hlow⟩ := id hcom
  obtain ⟨h14, h15, hbx, h12, -, hwf, har, -, -, hps, hspec, hal, hfr, hst, hlo, hA⟩ := id hargs
  obtain ⟨hrB, hrP, hrL, hrG, hwA, hsa⟩ := id hacc
  have h14s : s.regs.r14.toBitVec = x.S := by rw [rk.r14]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [rk.r15]; exact h15
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  by_cases hi0 : i = 0
  ·
    have hc : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = true := by rw [hcx, hi0]; rfl
    xrun hk
    all_goals try (exfalso; have h : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = false := by assumption
                   rw [hc] at h; exact absurd h (by decide))
    xcut (.pop { g with V := c :: g.V })
    · refine ⟨hcom.no ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hinv.step hwf.toWF hv trivial trivial (fun _ h => h) (fun a h ha => ?_) fun _ h => .inl h⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (show a ∈ ls from h)
      exact hall j hj (by lia) ha
    · exact hm
    · simp only [turns]; lia
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
    have hj : j < ls.length := by lia
    obtain ⟨hkr, hklt, hkv⟩ := ls_kid hwf.toWF har hv hj
    obtain ⟨hl1, hl2, hl3, hl4⟩ := rd_live2 hwf har hv
    have hwds : (Node.ls ls).units = 2 * (2 + (ls.length + 1) / 2) := rfl
    have hc32 : (c : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
    obtain ⟨w, hw, hwk⟩ := id hkv
    have hlp : (x.us.getD ls[j] 0#32 &&& 512#32 = 0#32) ↔ x.st.hasLP ls[j] = false := rd_lp2 har hw
    generalize hkd : ls[j] = q at *
    have hc : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = false := by rw [hcx]; simp
    have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = j := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcx]; simp), hcx]; rfl
    have e1 : s.regs.r9.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 4#64 = x.B + BitVec.ofNat 64 (4 * (c + 4 + j)) := by
      rw [h9]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hcx1]; simp only [Handle] at *; lia
    have m1 := rd_unit (R := R) (ra := ra) (t := t) (g := g) e1 (by simp only [Handle] at *; lia)
    rw [hkr] at m1
    have r1 : RdOK (s.regs.r9.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 4#64) 4 := by
      rw [e1]; refine hrB.within ?_
      rw [show x.B + BitVec.ofNat 64 (4 * (c + 4 + j)) - x.B = BitVec.ofNat 64 (4 * (c + 4 + j)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; simp only [Handle] at *; lia
    have hqN : (BitVec.setWidth 64 (BitVec.ofNat 32 q)).toNat = q := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
    have e2 : s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 q) * 4#64 = x.B + BitVec.ofNat 64 (4 * q) := by
      rw [h15s]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, hqN]; simp only [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
    have hqu : q < x.us.length := by simp only [Handle] at *; lia
    have m2 := rd_unit (R := R) (ra := ra) (t := t) (g := g) e2 hqu
    have r2 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 q) * 4#64) 4 := by
      rw [e2]; refine hrB.within ?_
      rw [show x.B + BitVec.ofNat 64 (4 * q) - x.B = BitVec.ofNat 64 (4 * q) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; simp only [Handle] at *; lia
    have m3 := rd_lim (x := x) (R := R) (ra := ra) (t := t) (g := g) (ea := s.regs.r14.toBitVec + 56#64) (by rw [h14s])
    have r3 : RdOK (s.regs.r14.toBitVec + 56#64) 8 := by rw [h14s]; exact hrL
    have hp := s.regs.rsp.toBitVec.isLt
    have skip : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rdx = s.regs.rdx → s2.regs.rsi = s.regs.rsi → s2.regs.r8 = s.regs.r8 → s2.regs.rbx = s.regs.rbx → s2.regs.rbp = s.regs.rbp →
        s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.df = s.df → s2.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 → s2.regs.r9 = s.regs.r9 →
        x.us.getD q 0#32 &&& 512#32 = 0#32 → (cuts ans x R ra t).pre (.item g c ls j) s2 := fun s2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 hz => by
      refine ⟨hcom.keep ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, hinv, hv, by rw [a12]; exact hcx1, by lia, by rw [a13]; exact h9, fun a ha h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le h1 with h | rfl
      · exact hall a ha (by lia) h2
      · rw [hkd, hlp.mp hz] at h2; cases h2
    by_cases hroom : s.regs.rsp.toBitVec.toNat < x.lim.toNat
    ·
      have hr : decide (s.regs.rsp.toBitVec.toNat < x.lim.toNat) = true := by simpa using hroom
      xrun hk
      all_goals try (exfalso; have h : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = true := by assumption
                     rw [hc] at h; exact absurd h (by decide))
      all_goals try (exfalso; have h : decide (s.regs.rsp.toBitVec.toNat < x.lim.toNat) = false := by assumption
                     rw [hr] at h; exact absurd h (by decide))
      · rename_i hz
        xcut (.item g c ls j)
        · exact skip _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hz
        · exact hm
        · simp only [turns]; lia
      · xcut (.no { g with V := c :: g.V })
        · exact hcom.no ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact hm
        · simp only [turns]; lia
    ·
      have hr : decide (s.regs.rsp.toBitVec.toNat < x.lim.toNat) = false := by simpa using hroom
      have hrsp := rk.rsp
      have m4 := wr_push (x := x) (R := R) (ra := ra) (t := t) (g := g) (ea := s.regs.rsp.toBitVec - 8#64) (v := BitVec.setWidth 64 (BitVec.ofNat 32 q)) (k := q) (by rw [hrsp])
        (by apply BitVec.eq_of_toNat_eq; rw [hqN, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hqu (Nat.le_trans hl4 (by decide)))).symm) (by rw [← hrsp]; lia)
      have hrl := s.regs.rsp.toBitVec.isLt
      have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; lia)]; rfl
      have r4 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hcom.st.wr (by rw [hs8]; lia) (by rw [hs8, hrsp]; have := rk.top; lia)
      xrun hk
      all_goals try (exfalso; have h : decide (s.regs.rcx.toBitVec.toNat < (1#64 : BitVec 64).toNat) = true := by assumption
                     rw [hc] at h; exact absurd h (by decide))
      all_goals try (exfalso; have h : decide (s.regs.rsp.toBitVec.toNat < x.lim.toNat) = true := by assumption
                     rw [hr] at h; exact absurd h (by decide))
      · rename_i hz
        xcut (.item g c ls j)
        · exact skip _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hz
        · exact hm
        · simp only [turns]; lia
      · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := id rk
        have hpp : g.p.toNat = s.regs.rsp.toBitVec.toNat := by rw [hrsp]
        have hqh : q < x.h := Nat.lt_of_lt_of_le hklt (hinv.wait c List.mem_cons_self).1
        xcut (.item { g with W := q :: g.W, p := g.p - 8#64 } c ls j)
        · refine ⟨⟨hcom.st, ⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hrsp], ?_, ?_, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩, htab, fun a ha => ?_⟩, hinv.push hklt hkv, hv, hcx1, by lia, h9, fun a ha h1 h2 => ?_⟩
          · show (g.p - 8#64).toNat + 8 * (q :: g.W).length + 8 = _
            rw [← hrsp, hs8, List.length_cons]; lia
          · show _ ≤ (g.p - 8#64).toNat
            rw [← hrsp, hs8]; lia
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact hqh
            · exact hlow a ha
          · rcases Nat.lt_or_eq_of_le h1 with h | rfl
            · exact List.mem_cons_of_mem _ (hall a ha (by lia) h2)
            · rw [hkd]; exact List.mem_cons_self
        · exact hm
        · simp only [turns, List.length_cons]; lia

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
