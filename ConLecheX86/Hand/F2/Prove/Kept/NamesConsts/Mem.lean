import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Cuts
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Kids
import ConLecheX86.Hand.Prove.Lpu.Arms

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE)
open ConLecheX86.Prove.F9.Lp (LpKind)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

/-- The walk's cells one by one: the arena at `B`, the state block `S`, the masks' region `G`, the stack area below `p`. -/
def NOpen (B S G : BitVec 64) (x : NArgs) (v : NSt) (p : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 B v.us) ∗ (((S + 56#64) ↦₆₄ x.r.lim) ∗ (((S + 704#64) ↦₆₄ x.r.lit) ∗ (memRegion x.r.lo (p.toNat - x.r.lo.toNat) ∗
    ((X86WP.Heap.pointsToWords32 G v.dw) ∗ (((G + 256#64) ↦₃₂ BitVec.ofNat 32 v.D.length) ∗ ((G + tOff) ↦₆₄* v.ws))))))

theorem ncells_eq {x : NArgs} {B S G : BitVec 64} {v : NSt} {p : BitVec 64} (hG : G = x.R) : NCells B S x v p = NOpen B S G x v p := by
  subst hG
  unfold NCells rwCells RCells NOpen
  simp only [sepConj_assoc]

/-- The words above the stack pointer behind the push of the node. -/
def Fr1 (R : SepProp) (ra : Int64) (p : BitVec 64) (d : BitVec 64) : SepProp := ((p + 8#64) ↦₆₄ ra.toBitVec) ∗ ((p ↦₆₄ d) ∗ R)

/-- The words above the stack pointer while the first child's mask waits: `p` is the stack pointer of the call. -/
def Fr3 (R : SepProp) (ra : Int64) (p : BitVec 64) (d w : BitVec 64) : SepProp := memRegion p 8 ∗ (((p + 8#64) ↦₆₄ w) ∗ (((p + 24#64) ↦₆₄ ra.toBitVec) ∗ (((p + 16#64) ↦₆₄ d) ∗ R)))

variable [XHost]

omit [XHost] in
theorem omem_eq {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {v : NSt} (hs : R0 t s) (hb : t.regs.rbx.toBitVec = x.R) :
    OMem x R ra t v = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NOpen s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec x v s.regs.rsp.toBitVec ∗ R) := by
  obtain ⟨h1, ⟨h2, -, -, -, h6, h7⟩, -, -⟩ := hs
  unfold OMem
  rw [ncells_eq (G := s.regs.rbx.toBitVec) (by rw [h2, hb]), h1, h6, h7]

omit [XHost] in
theorem pmem_eq {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {v : NSt} (hs : R1 t s) (hb : t.regs.rbx.toBitVec = x.R) :
    PMem x R ra t v = Fr1 (NOpen s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec x v s.regs.rsp.toBitVec ∗ R) ra s.regs.rsp.toBitVec t.regs.rdi.toBitVec := by
  obtain ⟨h1, ⟨h2, -, -, -, h6, h7⟩, -⟩ := hs
  have e : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec := by rw [h1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold PMem Fr1
  rw [ncells_eq (G := s.regs.rbx.toBitVec) (by rw [h2, hb]), e, h1, h6, h7]

omit [XHost] in
/-- The memory behind the push of the node, by the registers in front of it. -/
theorem pmem_push {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {v : NSt} (hs : R0 t s) (hb : t.regs.rbx.toBitVec = x.R) :
    PMem x R ra t v = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      (NOpen s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec x v (s.regs.rsp.toBitVec - 8#64) ∗ R)) := by
  obtain ⟨h1, ⟨h2, -, -, -, h6, h7⟩, -, h8⟩ := hs
  unfold PMem
  rw [ncells_eq (G := s.regs.rbx.toBitVec) (by rw [h2, hb]), h1, h6, h7, h8]

omit [XHost] in
/-- The registers behind the push of the node. -/
theorem R0.push {t s s2 : MachineData} (hs : R0 t s) (h1 : s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64) (h2 : Kraken.X64.SysV.SavedRegs s s2) (h3 : s2.df = false) : R1 t s2 := by
  obtain ⟨hrs, ⟨hbx, hbp, h12, h13, h14, h15⟩, -, -⟩ := hs
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
  exact ⟨by rw [h1, hrs], ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, h3⟩

omit [XHost] in
/-- The registers of a later cut with the node pushed. -/
theorem R1.next {t s s2 : MachineData} (hs : R1 t s) (h1 : s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec) (h2 : Kraken.X64.SysV.SavedRegs s s2) (h3 : s2.df = false) : R1 t s2 := by
  obtain ⟨hrs, ⟨hbx, hbp, h12, h13, h14, h15⟩, -⟩ := hs
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
  exact ⟨by rw [h1, hrs], ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, h3⟩

omit [XHost] in
/-- The slot of `c` apart from the table. -/
theorem nopen_slot {x : NArgs} {B S G p : BitVec 64} {v : NSt} (c : BitVec 64) (h : v.ws.length = tWords) :
    NOpen B S G x v p = (X86WP.Heap.pointsToWords32 B v.us) ∗ (((S + 56#64) ↦₆₄ x.r.lim) ∗ (((S + 704#64) ↦₆₄ x.r.lit) ∗ (memRegion x.r.lo (p.toNat - x.r.lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 G v.dw) ∗ (((G + 256#64) ↦₃₂ BitVec.ofNat 32 v.D.length) ∗ (((G + uidx c * 8#64 + tOff) ↦₆₄ v.ws.getD (2 * uslot c) 0#64) ∗
        (((G + uidx c * 8#64 + tOff8) ↦₆₄ v.ws.getD (2 * uslot c + 1) 0#64) ∗ ConLecheX86.F2.Prove.F9.Lp.MarkRest (G + tOff) v.ws (16 * uslot c)))))))) := by
  unfold NOpen
  rw [ConLecheX86.Hand.Prove.Lpu.slot_cells G v.ws c h]

omit [XHost] in
/-- The slot of `c` written, in the table. -/
theorem nopen_slot_set {x : NArgs} {B S G p : BitVec 64} {v : NSt} (c k m : BitVec 64) (h : v.ws.length = tWords) :
    NOpen B S G x { v with ws := (v.ws.set (2 * uslot c) k).set (2 * uslot c + 1) m } p = (X86WP.Heap.pointsToWords32 B v.us) ∗ (((S + 56#64) ↦₆₄ x.r.lim) ∗ (((S + 704#64) ↦₆₄ x.r.lit) ∗
      (memRegion x.r.lo (p.toNat - x.r.lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 G v.dw) ∗ (((G + 256#64) ↦₃₂ BitVec.ofNat 32 v.D.length) ∗ (((G + uidx c * 8#64 + tOff) ↦₆₄ k) ∗
        (((G + uidx c * 8#64 + tOff8) ↦₆₄ m) ∗ ConLecheX86.F2.Prove.F9.Lp.MarkRest (G + tOff) v.ws (16 * uslot c)))))))) := by
  have hu := ConLecheX86.Hand.Prove.Lpu.uslot_words c
  have e := ConLecheX86.F2.Prove.F9.Lp.slot_join2 (G + tOff) v.ws (J := 16 * uslot c) (by lia) (by rw [h]; lia) k m
  rw [ConLecheX86.Hand.Prove.Lpu.slot_addr8, ConLecheX86.Hand.Prove.Lpu.slot_addr, show 16 * uslot c / 8 = 2 * uslot c by lia] at e
  unfold NOpen
  simp only []
  rw [← e]

omit [XHost] in
/-- The stack area below `p`, its top 8 bytes, or its top two words of 8 bytes, apart. -/
theorem area8 {lo p : BitVec 64} (h : lo.toNat + 8 ≤ p.toNat) :
    memRegion lo (p.toNat - lo.toNat) = (memRegion (p - 8#64) 8 ∗ memRegion lo ((p - 8#64).toNat - lo.toNat)) := by
  rw [memRegion_split_below (n := 8) (by lia), sub8_toNat h]

theorem area16 {lo p : BitVec 64} (h : lo.toNat + 16 ≤ p.toNat) :
    memRegion lo (p.toNat - lo.toNat) = (memRegion (p - 8#64) 8 ∗ (memRegion (p - 16#64) 8 ∗ memRegion lo ((p - 16#64).toNat - lo.toNat))) := by
  have h8 := sub8_toNat (p := p) (lo := lo.toNat) (by lia)
  rw [area8 (by lia), area8 (p := p - 8#64) (by lia), show p - 8#64 - 8#64 = p - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-! ## The access facts -/

/-- What the walk's instructions may read and write, by the registers of `s` (the callee-saved ones are the entry's). -/
structure Acc (x : NArgs) (v : NSt) (s : MachineData) : Prop where
  wB : RdOK s.regs.r15.toBitVec (4 * v.us.length)
  rB : RdOK s.regs.r15.toBitVec (4 * v.us.length)
  rS : RdOK s.regs.r14.toBitVec 4096
  wT : WrOK (s.regs.rbx.toBitVec + tOff) (8 * tWords)
  gR : s.regs.rbx.toBitVec = x.R
  len : v.us.length = x.r.us.length
  l32 : v.us.length ≤ 2 ^ 32

theorem Stat.acc {x : NArgs} {t s : MachineData} {v : NSt} (h : Stat x t) (hs : Kraken.X64.SysV.SavedRegs t s) (hv : Good x v) : Acc x v s := by
  obtain ⟨h2, -, -, -, h6, h7⟩ := hs
  have e : v.us.length = x.r.us.length := hv.fr.1
  have hw : RdOK s.regs.r15.toBitVec (4 * v.us.length) := by rw [e, h7]; exact h.fix.wrB
  refine ⟨hw, hw, by rw [h6]; exact h.fix.rdS, by rw [h2, h.rbx]; exact h.fix.wrT, by rw [h2, h.rbx], e, ?_⟩
  have h1 : x.r.us.length = x.r.st.cap := h.good.ar.len
  have h3 := h.fix.wf.cap_le
  rw [e]; lia

/-- The stack: 80 bytes below the entry's stack pointer. -/
theorem Stat.room {x : NArgs} {t : MachineData} (h : Stat x t) : x.r.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans h.fix.lim h.ge

theorem Stat.wrS {x : NArgs} {t : MachineData} (h : Stat x t) (k : Nat) (hk : k ≤ 64) : WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 k) 8 := by
  have hr := h.room
  have hl := t.regs.rsp.toBitVec.isLt
  have := (h.area.guard (slack := 64) (by lia)).2
  refine this.within ?_
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 k - (t.regs.rsp.toBitVec - BitVec.ofNat 64 64) = BitVec.ofNat 64 (64 - k) by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, BitVec.toNat_ofNat]
  lia

/-- **The premises of a call**, at `8` or `24` bytes below the entry's stack pointer. -/
theorem Stat.call {x : NArgs} {t s : MachineData} {v : NSt} {c : Handle} (h : Stat x t) (k : Nat) (hk : k = 8 ∨ k = 24) (hs : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 k) (hv : Good x v) (hdi : s.regs.rdi.toBitVec.toNat = c) : AtCall x v c s := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := id hs
  have hr := h.room
  have hl := t.regs.rsp.toBitVec.isLt
  have hal := h.al
  have e : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - k := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; rcases hk with rfl | rfl <;> lia
  refine ⟨by rw [h6, h7]; exact h.fix, hv, by rw [h2, h.rbx], hdi, ?_, by rw [e]; rcases hk with rfl | rfl <;> lia, by rw [e]; rcases hk with rfl | rfl <;> lia, hdf⟩
  have := h.area.below (n := k + 8) (by rcases hk with rfl | rfl <;> lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (k + 8) = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; rcases hk with rfl | rfl <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  exact this

/-- The slot's two words may be written. -/
theorem slot_wr {b : BitVec 64} (h : BitVec 64) (hw : WrOK (b + tOff) (8 * tWords)) :
    WrOK (b + uidx h * 8#64 + tOff) 8 ∧ WrOK (b + uidx h * 8#64 + tOff8) 8 := by
  have hu := ConLecheX86.Hand.Prove.Lpu.uslot_words h
  have hl := ConLecheX86.Hand.Prove.Lpu.uslot_lt h
  have hTr : WrOK ((b + tOff) + BitVec.ofNat 64 (16 * uslot h)) 16 := hw.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
  refine ⟨?_, ?_⟩
  · rw [← ConLecheX86.Hand.Prove.Lpu.slot_addr]
    exact hTr.within (by rw [BitVec.sub_self]; decide)
  · rw [← ConLecheX86.Hand.Prove.Lpu.slot_addr8]
    exact hTr.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)

/-- The same for the joint walk's own routines. -/
theorem Stat.walk {x : NArgs} {t s : MachineData} {v : NSt} {c : Handle} (h : Stat x t) (k : Nat) (hk : k = 8 ∨ k = 24) (hs : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 k) (hv : Good x v) (hdi : s.regs.rdi.toBitVec.toNat = c) : AtWalk x v c s := by
  refine ⟨h.call k hk hs hdf hsp hv hdi, ?_⟩
  have hr := h.room
  have hl := t.regs.rsp.toBitVec.isLt
  rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; rcases hk with rfl | rfl <;> lia

/-! ## The node -/

omit [XHost] in
/-- A bit that is set. -/
theorem bit_false {w : BitVec 32} {k : BitVec 32} {p : Bool} (h : (w &&& k = 0#32) ↔ p = true) (hb : (w &&& k == 0#32) = false) : p = false := by
  cases p
  · rfl
  · exact absurd (h.2 rfl) (beq_eq_false_iff_ne.mp hb)

omit [XHost] in
/-- A bit that is set, of a test for `false`. -/
theorem bit_true {w : BitVec 32} {k : BitVec 32} {p : Bool} (h : (w &&& k = 0#32) ↔ p = false) (hb : (w &&& k == 0#32) = false) : p = true := by
  cases p
  · exact absurd (h.2 rfl) (beq_eq_false_iff_ne.mp hb)
  · rfl

/-- A child's F_LPARAM bit. -/
theorem kid_lp {x : NArgs} {v : NSt} {c : Handle} (hv : Good x v) (hdc : (x.r.st.decodeE c).isSome = true) : (v.us.getD c 0#32 &&& 512#32 = 0#32) ↔ x.r.st.hasLP c = false := by
  obtain ⟨vc, hvc⟩ := viewE_of_decodeE hdc
  obtain ⟨w, hw, -⟩ := nodes_of_viewE hvc
  exact ConLecheX86.F2.Prove.F9.Lp.rd_lp2 (st := { x.r.st with res := v.vis }) hv.ar (v := w.node) (by show x.r.st.node? c = _; simp [Store.node?, hw])

/-- A child's F_NRES bit. -/
theorem kid_res {x : NArgs} {v : NSt} {c : Handle} (hv : Good x v) (hdc : (x.r.st.decodeE c).isSome = true) : (v.us.getD c 0#32 &&& 1024#32 = 0#32) ↔ v.vis.contains c = true :=
  ConLecheX86.F2.Prove.Kept.Fresh.E.kid_bit (x := x.r) ⟨hv.ar, hv.fr⟩ hdc

omit [XHost] in
/-- An expression is a node of one of the mask walk's kinds. -/
theorem kid_kind {st : Store} {c : Handle} (hdc : (st.decodeE c).isSome = true) : ∃ w, st.node? c = some w ∧ LpKind w := by
  obtain ⟨vc, hvc⟩ := viewE_of_decodeE hdc
  obtain ⟨w, hw, he⟩ := nodes_of_viewE hvc
  exact ⟨w.node, by simp [Store.node?, hw], by rw [he]; exact True.intro⟩

/-- A child without a level name has none. -/
theorem used_none {x : NArgs} {c : Handle} (hU : UsedSpec x.r.st x.U) (hdc : (x.r.st.decodeE c).isSome = true) (h : x.r.st.hasLP c = false) : x.U c = some [] := by
  obtain ⟨w, hw, hk⟩ := kid_kind hdc
  exact UsedSpec.cut hU hw hk h

/-- A kept mask is the child's. -/
theorem kept_claim {x : NArgs} {v : NSt} {c : BitVec 64} (hwf : x.r.st.WF2) (hv : Good x v) (hdc : (x.r.st.decodeE c.toNat).isSome = true) (hk : v.ws.getD (2 * uslot c) 0#64 = c) :
    Claim v.D (x.U c.toNat) (v.ws.getD (2 * uslot c + 1) 0#64) := by
  obtain ⟨w, hw, -⟩ := kid_kind hdc
  exact ConLecheX86.Hand.Prove.Lpu.hit_claim hv.inv hv.len (ConLecheX86.Hand.Prove.Lpu.kid_ne_zero hwf.toWF hw) hk

omit [XHost] in
/-- The marks keep the words of a node behind its first. -/
theorem keep_unit {x : NArgs} {v : NSt} (hwf : x.r.st.WF2) (hv : Good x v) {w : NodeE} (hw : x.r.st.viewE? x.r.h = some w) {j : Nat} (h0 : 0 < j) (hj : j < (Node.e w).units) :
    v.us.getD (x.r.h + j) 0#32 = x.r.us.getD (x.r.h + j) 0#32 := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hw
  exact hv.fr.keep hwf hent (by simp only [Handle]; lia) (by rw [hentv]; simp only [Handle]; lia)

/-- A node's units lie in the arena. -/
theorem unit_room {x : NArgs} (hwf : x.r.st.WF2) (har : ArenaOK2 { x.r.st with res := x.r.vis } x.r.us) {w : NodeE} (hw : x.r.st.viewE? x.r.h = some w) :
    x.r.h + (Node.e w).units ≤ x.r.us.length ∧ 3 ≤ (Node.e w).units := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hw
  have h := ConLecheX86.F2.Prove.F9.Lp.rd_live2 (wf2_marks hwf x.r.vis) har (h := x.r.h) (v := .e w) (by show x.r.st.node? _ = _; simp [Store.node?, hent, hentv])
  exact ⟨h.2.1, h.2.2.1⟩

/-! ## The ways out from a call -/

/-- A constant is missing below the first child, or below a child with nothing pushed but the node. -/
theorem out_miss1 {x : NArgs} {R : SepProp} {ra : Int64} {t s0 : MachineData} {st : MachineState} {v : NSt} (hr : x.r.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat)
    (hs : Kraken.X64.SysV.SavedRegs t s0) (hsp : s0.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hat : AtMissing s0.regs.r13.toBitVec st) (hsv : Kraken.X64.SysV.SavedRegs s0 st.data)
    (hdf : st.data.df = false) (hres : RwRes x.r false v.vis) (hg : Good x v)
    (hm : st.data.dmem ⊨ NCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x v s0.regs.rsp.toBitVec ∗ Fr1 R ra s0.regs.rsp.toBitVec t.regs.rdi.toBitVec) : NOut x R ra t st := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := hsv
  refine .inr (.inl ⟨by rw [← h5]; exact hat, ⟨g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6, g7.trans h7⟩, hdf, v, hres, hg, ?_⟩)
  rw [h6, h7, hsp] at hm
  unfold Fr1 at hm
  rw [show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
  rw [ncells_push (x := x) (v := v) (p := t.regs.rsp.toBitVec) (by lia)]
  refine Satisfies.mono (entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (pointsTo64_memRegion _ t.regs.rdi.toBitVec))))) hm
  exact Entails.of_eq (by ac_rfl)

/-- A constant is missing below a later child, while a mask waits. -/
theorem out_miss3 {x : NArgs} {R : SepProp} {ra : Int64} {t s0 : MachineData} {st : MachineState} {v : NSt} {w : BitVec 64} (hr : x.r.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat)
    (hs : Kraken.X64.SysV.SavedRegs t s0) (hsp : s0.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64) (hat : AtMissing s0.regs.r13.toBitVec st) (hsv : Kraken.X64.SysV.SavedRegs s0 st.data)
    (hdf : st.data.df = false) (hres : RwRes x.r false v.vis) (hg : Good x v)
    (hm : st.data.dmem ⊨ NCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x v s0.regs.rsp.toBitVec ∗ Fr3 R ra s0.regs.rsp.toBitVec t.regs.rdi.toBitVec w) : NOut x R ra t st := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := hsv
  have hl := t.regs.rsp.toBitVec.isLt
  have a1 := sub8_toNat (p := t.regs.rsp.toBitVec) (lo := x.r.lo.toNat) (by lia)
  have a2 := sub8_toNat (p := t.regs.rsp.toBitVec - 8#64) (lo := x.r.lo.toNat) (by lia)
  refine .inr (.inl ⟨by rw [← h5]; exact hat, ⟨g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6, g7.trans h7⟩, hdf, v, hres, hg, ?_⟩)
  rw [h6, h7, hsp] at hm
  unfold Fr3 at hm
  rw [show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
  rw [ncells_push (x := x) (v := v) (p := t.regs.rsp.toBitVec) (by lia), ncells_push (x := x) (v := v) (p := t.regs.rsp.toBitVec - 8#64) (by lia),
    ncells_push (x := x) (v := v) (p := t.regs.rsp.toBitVec - 8#64 - 8#64) (by lia)]
  have e : ∀ {A M W W' D D' RA : SepProp}, (W ⊢ W') → (D ⊢ D') → A ∗ (M ∗ (W ∗ (RA ∗ (D ∗ R)))) ⊢ RA ∗ ((D' ∗ (W' ∗ (M ∗ A))) ∗ R) := by
    intro A M W W' D D' RA hW hD
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono hW (sepConj_mono_right (sepConj_mono_left hD))))) ?_
    exact Entails.of_eq (by ac_rfl)
  exact Satisfies.mono (e (pointsTo64_memRegion _ w) (pointsTo64_memRegion _ t.regs.rdi.toBitVec)) hm

/-- A give-up below a call. -/
theorem out_give {x : NArgs} {R : SepProp} {ra ra' : Int64} {t s0 : MachineData} {a : Int64} {s' : MachineData} (hs : Kraken.X64.SysV.SavedRegs t s0)
    (hg : GiveUpAt (callEntry s0 ra').noMem a s'.noMem) (ha : a = Kraken.Labels.label! "cl_exhausted") (hm : s'.dmem ⊨ anyHeap ∗ R) : NOut x R ra t ⟨s', a⟩ := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hs
  exact .inr (.inr ⟨⟨hg.1, hg.2.1.trans h6, hg.2.2.1.trans h7, hg.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩, ha, hm⟩)

omit [XHost] in
theorem any1 {R : SepProp} {ra : Int64} {p d : BitVec 64} {m : Mem 64} (hm : m ⊨ anyHeap ∗ Fr1 R ra p d) : m ⊨ anyHeap ∗ R := any_front (any_front hm)

omit [XHost] in
theorem any3 {R : SepProp} {ra : Int64} {p d w : BitVec 64} {m : Mem 64} (hm : m ⊨ anyHeap ∗ Fr3 R ra p d w) : m ⊨ anyHeap ∗ R := any_front (any_front (any_front (any_front hm)))

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
