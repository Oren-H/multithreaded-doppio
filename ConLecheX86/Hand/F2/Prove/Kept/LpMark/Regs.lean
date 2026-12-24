import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Cuts

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Lp (LpKind LpSpec PsOK names lpKind kidsW)
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells rd_live2 rd_lp2 rd_tag2)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

variable [XHost]

/-- Registers that a step of the walk leaves. -/
def Same (s s' : MachineData) : Prop :=
  s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdx = s.regs.rdx ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r8 = s.regs.r8 ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧
    s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.df = s.df

variable {ans : Handle → Option Bool} {x : LArgs} {t s s' : MachineData} {g : G} {V W : List Handle}

theorem Com.to (h : Com ans x t s g V) (hs : Same s s') : Com ans x t s' g V := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hs
  obtain ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩ := h
  exact ⟨b1, ⟨by rw [a1]; exact c1, c2, c3, a2.trans c4, a3.trans c5, by rw [a4]; exact c6, a5.trans c7, a6.trans c8, a7.trans c9, a8.trans c10, a9.trans c11, a10.trans c12, a11.trans c13⟩, b3, b4⟩

/-- The registers' values and the access facts at a cut. -/
theorem Com.facts (h : Com ans x t s g V) : s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.r12.toBitVec = x.ps ∧ s.regs.rbx.toBitVec = x.A + 6291456#64 ∧ RdOK s.regs.r15.toBitVec (4 * x.us.length) ∧
    RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧ RdOK s.regs.r12.toBitVec (4 * x.pv.length) := by
  obtain ⟨a1, a2, a3, a4, -⟩ := h.st.args
  obtain ⟨b1, b2, b3, -⟩ := h.st.acc
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h.rk.r14]; exact a1
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h.rk.r15]; exact a2
  have e12 : s.regs.r12.toBitVec = x.ps := by rw [h.rk.r12]; exact a4
  exact ⟨e14, e15, e12, by rw [h.rk.rbx]; exact a3, by rw [e15]; exact b1, by rw [e14]; exact b3, by rw [e12]; exact b2⟩

/-- A node that waits lies in the arena; its header says whether a level name stands below it. -/
theorem Com.live (h : Com ans x t s g V) {V' : List Handle} (hI : WInv x V' W) {k : Handle} (hk : k ∈ W) :
    k < x.us.length ∧ k < 2 ^ 32 ∧ ((x.us.getD k 0#32 &&& 512#32 = 0#32) ↔ x.st.hasLP k = false) := by
  obtain ⟨-, v, hv, -⟩ := hI.wait k hk
  obtain ⟨-, -, -, -, -, hwf, har, -⟩ := h.st.args
  have hl := rd_live2 hwf har hv
  have h1 := hl.2.1
  have h2 := hl.2.2.1
  have h3 := hl.2.2.2
  simp only [Handle] at *
  exact ⟨by omega, by omega, rd_lp2 har hv⟩

/-- Registers that a push leaves. -/
def SameP (s s' : MachineData) : Prop :=
  s'.regs.rdx = s.regs.rdx ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r8 = s.regs.r8 ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧
    s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.df = s.df

/-- The ghost with one node more on the stack. -/
def G.put (g : G) (c : Handle) : G := { g with W := c :: g.W, p := g.p - 8#64 }

theorem Com.put (h : Com ans x t s g V) {c : Handle} (hc : c < x.h) (hlo : x.lo.toNat + 8 ≤ g.p.toNat) (hsp : s'.regs.rsp.toBitVec = g.p - 8#64) (hs : SameP s s') : Com ans x t s' (g.put c) V := by
  obtain ⟨a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hs
  obtain ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩ := h
  have hp := g.p.isLt
  have e8 : (g.p - 8#64).toNat = g.p.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨b1, ⟨hsp, ?_, ?_, a2.trans c4, a3.trans c5, by rw [a4]; exact c6, a5.trans c7, a6.trans c8, a7.trans c9, a8.trans c10, a9.trans c11, a10.trans c12, a11.trans c13⟩, b3, fun k hk => ?_⟩
  · show (g.p - 8#64).toNat + 8 * (c :: g.W).length + 8 = _
    rw [e8, List.length_cons]; omega
  · show x.lo.toNat ≤ (g.p - 8#64).toNat
    omega
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact hc
    · exact b4 k hk

/-- The limit is not reached: there is room, and the word below the stack pointer may be written. -/
theorem Com.room (h : Com ans x t s g V) (hl : s.regs.rsp.toBitVec.ult x.lim = false) : x.lo.toNat + 8 ≤ g.p.toNat ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
  have h1 := h.st.args.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := h.rk.top
  have h3 := h.rk.rsp
  have hp := g.p.isLt
  have h4 : x.lim.toNat ≤ g.p.toNat := by
    rw [h3] at hl
    simpa [BitVec.ult] using hl
  have e8 : (g.p - 8#64).toNat = g.p.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨by omega, by rw [h3]; exact h.st.wr (by rw [e8]; omega) (by rw [e8]; omega)⟩

/-- The memory with one node more. -/
theorem wmem_put {R : SepProp} {ra : Int64} {t : MachineData} {c : Handle} : WMem x R ra t (g.put c) = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ (ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗
    (((x.S + 56#64) ↦₆₄ x.lim) ∗ (((x.S + 532#64) ↦₃₂ x.gen) ∗ ((x.A ↦₆₄* g.aws) ∗ (memRegion x.lo ((g.p - 8#64).toNat - x.lo.toNat) ∗ (((g.p - 8#64) ↦₆₄ BitVec.ofNat 64 c) ∗ ((g.p ↦₆₄* (g.W.map (BitVec.ofNat 64))) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R))))))))) := by
  unfold WMem G.put
  dsimp only
  rw [List.map_cons, X86WP.Heap.pointsToWords64_cons, BitVec.sub_add_cancel]
  ac_rfl

/-- The register behind the load of a handle. -/
theorem fld_val {y : BitVec 32} {k : Nat} (h : y = BitVec.ofNat 32 k) (h32 : k < 2 ^ 32) : (BitVec.setWidth 64 y).toNat = k := by
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (by omega)]

theorem slot_eq (c : Nat) : slot c = 393216 + c % 65536 := by
  have h : slot c = 6 * 2 ^ 16 + c % 2 ^ 16 := rfl
  omega

theorem slot_lt (c : Nat) : 2 * slot c + 1 < aWords := by
  have h := slot_eq c
  have h2 : aWords = 2097152 := by decide
  omega

/-- The address of a slot's second word, as the text computes it. -/
theorem slot_ea {A b r : BitVec 64} {c : Nat} (hb : b = A + 6291456#64) (hr : r.toNat = 2 * (c % kSlots)) (o : Nat) (ho : o < 8) :
    b + r * 8#64 + BitVec.ofNat 64 (8 + o) = A + BitVec.ofNat 64 (8 * (2 * slot c + 1)) + BitVec.ofNat 64 o := by
  have hs := slot_eq c
  have hr' : r.toNat = 2 * (c % 65536) := hr
  generalize slot c = j at *
  generalize c % 65536 = i at *
  have er : r = BitVec.ofNat 64 (2 * i) := by rw [← hr', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : r * 8#64 = BitVec.ofNat 64 (2 * i * 8) := by rw [er, ← BitVec.ofNat_mul]
  rw [hb, e1, show (6291456#64 : BitVec 64) = BitVec.ofNat 64 6291456 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- **The number and the handle of a slot**, read. -/
theorem Com.rd (h : Com ans x t s g V) {P F : SepProp} (hP : P ⊢ (x.A ↦₆₄* g.aws) ∗ F) {r : BitVec 64} {c : Nat} (hr : r.toNat = 2 * (c % kSlots)) :
    (MemRd (Satisfies P) (s.regs.rbx.toBitVec + r * 8#64 + 8#64) .W32 (wGen g.aws (slot c)) ∧ WrOK (s.regs.rbx.toBitVec + r * 8#64 + 8#64) 4) ∧
      MemRd (Satisfies P) (s.regs.rbx.toBitVec + r * 8#64 + 12#64) .W32 (wRes g.aws (slot c)) ∧ WrOK (s.regs.rbx.toBitVec + r * 8#64 + 12#64) 4 := by
  have hb := h.facts.2.2.2.1
  have hw := h.st.acc.2.2.2.2.1
  have hl : 2 * slot c + 1 < g.aws.length := by rw [h.tab.1.1]; exact slot_lt c
  have hs := slot_lt c
  have e0 := slot_ea (c := c) hb hr 0 (by decide)
  have e4 := slot_ea (c := c) hb hr 4 (by decide)
  have wa : ∀ o : Nat, o + 4 ≤ 8 → WrOK (x.A + BitVec.ofNat 64 (8 * (2 * slot c + 1)) + BitVec.ofNat 64 o) 4 := fun o ho => hw.within (by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [aWords, kWords] at *
    omega)
  have m0 := MemRd.of_words64_word (o := 0) (w := .W32) (j := 2 * slot c + 1) hP (by decide) hl
  have m4 := MemRd.of_words64_word (o := 4) (w := .W32) (j := 2 * slot c + 1) hP (by decide) hl
  refine ⟨⟨?_, by rw [e0]; exact wa 0 (by decide)⟩, ?_, by rw [e4]; exact wa 4 (by decide)⟩
  · rw [e0]; exact m0
  · rw [e4]; exact m4

/-- A put that leaves the key. -/
theorem wPut_key {ws : List (BitVec 64)} {j : Nat} (h : 2 * j < ws.length) (gen res : BitVec 32) :
    wPut ws j (wKey ws j) gen res = ws.set (2 * j + 1)
      (putW ((ws.set (2 * j + 1) (putW (ws.getD (2 * j + 1) 0#64) 0 .W32 gen)).getD (2 * j + 1) 0#64) 4 .W32 res) := by
  have e : ws.set (2 * j) (wKey ws j) = ws := by
    unfold wKey
    apply List.ext_getElem (List.length_set ..)
    intro n h1 h2
    rw [List.getElem_set]
    split
    · rename_i he; subst he; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    · rfl
  unfold wPut
  rw [e]
  exact List.set_set ..

/-- **A stamp more.** -/
theorem TabOK.put {aws : List (BitVec 64)} (h : TabOK x V aws) {c : Nat} {key : BitVec 64} {res : BitVec 32} (hr : res.toNat = c) : TabOK x (c :: V) (wPut aws (slot c) key x.gen res) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hi : c % kSlots < kSlots := Nat.mod_lt _ (by decide)
  have hj : 2 * slot c + 1 < aws.length := by rw [h1]; exact slot_lt c
  refine ⟨⟨by rw [length_wPut]; exact h1, stamps_put h2 _ hj key res, fun k hk hne => LiveFrom.put_ne (h3 k hk hne) hne hi key x.gen res⟩, fun i hi' hg => ?_⟩
  by_cases e : i = c % kSlots
  · subst e
    rw [show kslot lpKind (c % kSlots) = slot c from rfl, wRes_wPut_same _ _ _ _ _ hj, hr]
    exact List.mem_cons_self
  · have ne : kslot lpKind i ≠ slot c := by unfold slot kslot; omega
    rw [wGen_wPut_ne _ _ _ _ ne] at hg
    rw [wRes_wPut_ne _ _ _ _ ne]
    exact List.mem_cons_of_mem _ (h4 i hi' hg)

/-- The index as the text computes it. -/
theorem idx_val (y : BitVec 32) (n : Nat) (h : y.toNat = 2 * n % 2 ^ 32) : (BitVec.setWidth 64 (y &&& 131070#32)).toNat = 2 * (n % kSlots) := by
  have e : (y &&& 131070#32).toNat = 2 * (y.toNat / 2 % 2 ^ 16) := by
    rw [BitVec.toNat_and]
    show y.toNat &&& 131070 = _
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (131070 : Nat) = 2 ^ 1 * (2 ^ 16 - 1) by decide, show 2 * (y.toNat / 2 % 2 ^ 16) = 2 ^ 1 * (y.toNat / 2 % 2 ^ 16) by rfl, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow]
    by_cases h1 : 1 ≤ i
    · have e2 : (y.toNat / 2).testBit (i - 1) = y.toNat.testBit i := by
        have := Nat.testBit_div_two_pow (n := 1) y.toNat (i - 1)
        rw [show (2 : Nat) ^ 1 = 2 by rfl, show i - 1 + 1 = i by omega] at this
        exact this
      rw [e2, decide_eq_true h1, Bool.true_and, Bool.true_and, Bool.and_comm]
    · rw [decide_eq_false h1, Bool.false_and, Bool.false_and, Bool.and_false]
  rw [BitVec.toNat_setWidth, e, h]
  simp only [kSlots]
  omega

theorem Com.wa (h : Com ans x t s g V) {r : BitVec 64} {c : Nat} (hr : r.toNat = 2 * (c % kSlots)) :
    WrOK (s.regs.rbx.toBitVec + r * 8#64 + 8#64) 4 ∧ WrOK (s.regs.rbx.toBitVec + r * 8#64 + 12#64) 4 := by
  have hb := h.facts.2.2.2.1
  have hw := h.st.acc.2.2.2.2.1
  have hs := slot_lt c
  have e0 := slot_ea (c := c) hb hr 0 (by decide)
  have e4 := slot_ea (c := c) hb hr 4 (by decide)
  have wa : ∀ o : Nat, o + 4 ≤ 8 → WrOK (x.A + BitVec.ofNat 64 (8 * (2 * slot c + 1)) + BitVec.ofNat 64 o) 4 := fun o ho => hw.within (by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [aWords, kWords] at *
    omega)
  exact ⟨by rw [e0]; exact wa 0 (by decide), by rw [e4]; exact wa 4 (by decide)⟩

/-- A store of the slot's number. -/
theorem slot_wr0 {P F : SepProp} {A b r : BitVec 64} {aws : List (BitVec 64)} {c : Nat} (hP : P ⊢ (A ↦₆₄* aws) ∗ F) (hl : aws.length = aWords) (hb : b = A + 6291456#64) (hr : r.toNat = 2 * (c % kSlots)) (v : BitVec 32) :
    MemWr (Satisfies P) (b + r * 8#64 + 8#64) .W32 v (Satisfies ((A ↦₆₄* aws.set (2 * slot c + 1) (putW (aws.getD (2 * slot c + 1) 0#64) 0 .W32 v)) ∗ F)) := by
  have e0 : b + r * 8#64 + 8#64 = _ := slot_ea (c := c) hb hr 0 (by decide)
  rw [e0]
  exact MemWr.of_words64_word (o := 0) (w := .W32) hP (by decide) (by rw [hl]; exact slot_lt c)

/-- A store of the slot's handle. -/
theorem slot_wr4 {P F : SepProp} {A b r : BitVec 64} {aws : List (BitVec 64)} {c : Nat} (hP : P ⊢ (A ↦₆₄* aws) ∗ F) (hl : aws.length = aWords) (hb : b = A + 6291456#64) (hr : r.toNat = 2 * (c % kSlots)) (v : BitVec 32) :
    MemWr (Satisfies P) (b + r * 8#64 + 12#64) .W32 v (Satisfies ((A ↦₆₄* aws.set (2 * slot c + 1) (putW (aws.getD (2 * slot c + 1) 0#64) 4 .W32 v)) ∗ F)) := by
  have e4 : b + r * 8#64 + 12#64 = _ := slot_ea (c := c) hb hr 4 (by decide)
  rw [e4]
  exact MemWr.of_words64_word (o := 4) (w := .W32) hP (by decide) (by rw [hl]; exact slot_lt c)

/-- The memory of a goal under a name. -/
theorem wpS_name {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : SepProp} (h : ∀ P, P = M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies M) := h M rfl

theorem wpS_given {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop}
    (hw : MemWr (Satisfies P) a w v M) (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

/-- Another table, other registers. -/
theorem Com.stamp (h : Com ans x t s g V) {V' : List Handle} {aws : List (BitVec 64)} (hs : Same s s') (ht : TabOK x V' aws) : Com ans x t s' { g with aws := aws } V' := by
  have h' := h.to hs
  obtain ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩ := h'
  exact ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, ht, b4⟩

/-- The node under the walk is met from here on. -/
theorem Com.met (h : Com ans x t s g V) (hs : Same s s') : Com ans x t s' { g with V := V } V := by
  obtain ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩ := h.to hs
  exact ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩

/-- **The node is through**: its children wait. -/
theorem kids_in {V W : List Handle} {c : Handle} {v : Node} (hI : WInv x V (c :: W)) (hwf : x.st.WF) (hv : x.st.node? c = some v) (hk : LpKind v) (ho : OwnOK (names x.pv) v) {ks : List Handle} (hks : kidsW v = ks) :
    WInv x (c :: V) (ks ++ W) := by
  subst hks
  exact hI.step hwf hv hk ho (fun k h => List.mem_append_right _ h) (fun k h _ => List.mem_append_left _ h) (fun k h => (List.mem_append.mp h).symm)

/-- The memory at a give-up. -/
theorem wmem_any {R : SepProp} {ra : Int64} {t : MachineData} {g : G} : WMem x R ra t g ⊢ anyHeap ∗ R := by
  unfold WMem
  have key : ∀ A B C D E F G H I R : SepProp, A ∗ (B ∗ (C ∗ (D ∗ (E ∗ (F ∗ (G ∗ (H ∗ (I ∗ R)))))))) = (A ∗ (B ∗ (C ∗ (D ∗ (E ∗ (F ∗ (G ∗ (H ∗ I)))))))) ∗ R := by intros; ac_rfl
  rw [key]
  exact sepConj_mono_left (entails_anyHeap _)

section
variable {v : Node}
theorem shape3 (h : tagOf v = 3) : ∃ u, v = .e (.sort u) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf] at h ⊢
theorem shape5 (h : tagOf v = 5) : ∃ a b, v = .e (.app a b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf] at h ⊢
theorem shape6 (h : tagOf v = 6) : ∃ a b, v = .e (.lam a b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf] at h ⊢
theorem shape7 (h : tagOf v = 7) : ∃ a b, v = .e (.forallE a b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf] at h ⊢
theorem shape17 (h : tagOf v = 17) : ∃ u, v = .l (.succ u) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf] at h ⊢
theorem shape18 (h : tagOf v = 18) : ∃ a b, v = .l (.max a b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf] at h ⊢
theorem shape19 (h : tagOf v = 19) : ∃ a b, v = .l (.imax a b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf] at h ⊢
end

theorem tag8_of {w : BitVec 8} {v : Node} {k : Nat} (ht : w = BitVec.ofNat 8 (tagOf v)) (hk : k < 256) (h : w = BitVec.ofNat 8 k) : tagOf v = k := ConLecheX86.Prove.F9.Lp.tag_eq (ht.symm.trans h) hk

theorem tag32_of {w : BitVec 8} {k : Nat} (hk : k < 256) (h : BitVec.setWidth 32 w = BitVec.ofNat 32 k) : w = BitVec.ofNat 8 k := by
  have := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
  omega

/-- The two children of a node of three units. -/
theorem two_flds {c a b : Handle} {v : Node} (hC : Com ans x t s g V) (hle : c ≤ x.h) (hv : x.st.node? c = some v) (hc : ConLecheX86.F2.Prove.F9.Lp.Compound3 v)
    (ha : ConLecheX86.Prove.F9.Lp.kid1 v = a) (hb : ConLecheX86.Prove.F9.Lp.kid2 v = b) : (Fld x c 1 a ∧ Fld x c 2 b) ∧ b < x.h := by
  subst ha; subst hb
  obtain ⟨-, -, -, -, -, hwf, har, -⟩ := hC.st.args
  have hl := rd_live2 hwf har hv
  obtain ⟨f1, f2⟩ := ConLecheX86.F2.Prove.F9.Lp.kid1_read3 hwf.toWF har hv hc
  obtain ⟨u1, u2⟩ := ConLecheX86.F2.Prove.F9.Lp.kid2_read3 hwf.toWF har hv hc
  have h1 := hl.2.1
  have h2 := hl.2.2.1
  have h3 := hl.2.2.2
  simp only [Handle] at *
  exact ⟨⟨⟨by omega, f1, by omega⟩, by omega, u1, by omega⟩, by omega⟩

open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3 kid1_read kid2_read kid3_read compound_units)
open ConLecheX86.Prove.F9.Lp (K1 K2 kid1 kid2 kid3 isLet)

/-- A node's units, from its words. -/
theorem units_lt {v : Node} {n o : Nat} (hs : v.small = false) (hw : v.words = n) (h : o < 2 * n) : o < v.units := by
  unfold Node.units; rw [hs, hw]; exact h

/-- The fields of a node of more units. -/
theorem fld_units {c : Handle} {v : Node} (hC : Com ans x t s g V) (hv : x.st.node? c = some v) {o a : Nat} (hu : o < v.units) (h : x.us.getD (c + o) 0#32 = BitVec.ofNat 32 a) (hlt : a < c) : Fld x c o a := by
  obtain ⟨-, -, -, -, -, hwf, har, -⟩ := hC.st.args
  have hl := rd_live2 hwf har hv
  have h1 := hl.2.1
  have h3 := hl.2.2.2
  simp only [Handle] at *
  exact ⟨by omega, h, by omega⟩

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
