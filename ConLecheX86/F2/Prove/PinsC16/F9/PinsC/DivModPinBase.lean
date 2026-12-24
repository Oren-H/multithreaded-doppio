import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.Env.Base
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons pointsToWords32RO_nil words32RO_append)
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

/-! ## Ghosts of a check's steps -/

/-- The ghost with its fuel replaced (an `env_find`'s step). -/
abbrev qf {T : Tables2} (y : QX T) (f : Nat) : QX T := { y with f := f }

theorem checkStep_trans {T : Tables2} {x y z : QX T} (h1 : CheckStep x y) (h2 : CheckStep y z) : CheckStep x z := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1', i1, j1, k1, l1, m1, n1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, h2', i2, j2, k2, l2, m2, n2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1, g2.trans g1, h2'.trans h1',
    i2.trans i1, Nat.le_trans j2 j1, k2.trans k1, l2.trans l1, m2.trans m1, n2.trans n1⟩

theorem qacc_of_check [XHost] {T : Tables2} {x y : QX T} (h : CheckStep x y) (hq : QAcc x) : QAcc y := by
  obtain ⟨hS, hB, -, himg, htv, -, -, he, hhs, -, -, hwb, -⟩ := h
  unfold QAcc; rw [hS, hB, himg, htv, he, hhs, hwb]; exact hq

theorem checkStep_qf {T : Tables2} (y : QX T) {f : Nat} (h : f ≤ y.f) : CheckStep y (qf y f) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl, rfl⟩

theorem qrep_qf {T : Tables2} {y : QX T} {f : Nat} (h : QRep y) (hf : f ≤ y.f) : QRep (qf y f) :=
  ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩

/-! ## Small facts -/

theorem sw_hof (hs : List (BitVec 32)) (i : Nat) : (BitVec.setWidth 64 (hs.getD i 0#32)).toNat = hslot hs i := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]; rfl

theorem sw_ofNat (v : BitVec 32) : BitVec.setWidth 64 v = BitVec.ofNat 64 v.toNat := (BitVec.ofNat_toNat _ _).symm

/-- An H slot at a literal byte offset `c` from `S` may be read. -/
theorem hrd [XHost] {S : BitVec 64} (hH : RdOK (S + 8192#64) 16384) (c : Nat) (h1 : 8192 ≤ c) (h2 : c + 4 ≤ 24576) :
    RdOK (S + BitVec.ofNat 64 c) 4 := by
  have := hH.sub (c - 8192) 4 (by lia)
  rwa [BitVec.add_assoc, show (8192#64 : BitVec 64) = BitVec.ofNat 64 8192 from rfl, BitVec.ofNat_add_ofNat,
    Nat.add_sub_cancel' h1] at this

theorem ns_bool {b : Bool} {s s1 : MachineData} (h : resB b (afterCall s s1)) :
    (BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 → b = false) ∧
      ((BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false → b = true) := by
  simp only [resB, afterCall] at h
  rw [h]
  cases b <;> decide

/-- A handle that decodes to a name is a name node. -/
theorem node_of_decodeN {st : Store} {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  unfold Store.decodeN at hd
  rcases hv : st.viewN? h with _ | v
  · rw [hv] at hd; exact absurd hd (by simp)
  · exact ⟨v, ConLecheX86.Link.node?_of_viewN hv⟩

/-! ## The calls -/

variable [XHost]

theorem wpS_weaken {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (hw : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => hw m (Satisfies.mono h hm)

omit [XHost] in
theorem callEntry_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.set64, Reg64s.get64]

omit [XHost] in
/-- The stack area at a call: its return cell taken off the top. -/
theorem area_call {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ memRegion (r - 8#64) 8 :=
  ConLecheX86.Prove.F9.Decl.stack_split (n := 8) h

/-- **A call of `nat_shape`** over `natShapeC T`: the continuation gets
the model's answer in `rax`, a ghost `x'` one check's step on, and the same shape back. -/
theorem dcall_ns {T : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "nat_shape").toBitVec)
    (hns : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape")) {y : QX T} {a : NSArgs}
    (hmem : P ⊢ QCells y ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (hregs : (sigNS T).regs y a s)
    (hrep : QRep y) (hroom : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : QAcc y) (harea : StackArea y.lo s.regs.rsp.toBitVec)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hk : ∀ (s' : MachineData) (x' : QX T), CheckStep y x' → QRep x' →
      resB (natShapeM y a.n a.kd a.t a.lp) (afterCall s s') →
      wpS rest Q E (afterCall s s')
        (Satisfies (QCells x' ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine wpS_callHe (x := (⟨y, a⟩ : QArgs T NSArgs)) (F := F) htgt hns (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · simp only [natShapeC, qC, sigNS, callEntry_rsp, MachineData.noMem, Reg64s.get64, BitVec.sub_zero,
      memRegion_zero]
    refine Entails.trans hmem ?_
    rw [area_call hr8]
    exact Entails.of_eq (by ac_rfl)
  · simp only [natShapeC, qC, MachineData.noMem]
    refine ⟨?_, ?_, ?_, hrep, ?_⟩
    · simp only [callEntry, Reg64s.set64, Reg64s.get64]; exact h14
    · simp only [callEntry, Reg64s.set64, Reg64s.get64]; exact h15
    · simpa only [sigNS, callEntry, Reg64s.set64, Reg64s.get64] using hregs
    · show y.lo.toNat + 32 ≤ (callEntry s 0).regs.rsp.toBitVec.toNat
      rw [callEntry_rsp, hsub]; lia
  · intro s' hres
    simp only [natShapeC, qC, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero,
      memRegion_zero] at hres ⊢
    obtain ⟨b, hb, hrax⟩ := hres
    simp only [Option.some.injEq] at hb
    subst hb
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x' hx' => ?_)
    refine wpS_weaken ?_ (hk s' x' hx'.1 hx'.2 hrax)
    rw [area_call hr8]
    simp only [sigNS, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  · intro ra a' s' hends hm'
    exact hend ra a' s' hends hm'
  · simp only [natShapeC, qC, sigNS, MachineData.noMem]
    refine ⟨hacc, trivial, ?_⟩
    rw [callEntry_rsp]
    exact harea.below (n := 8) hr8
  · simp only [Reg64s.get64]
    have ha := harea.below (n := 8) hr8
    exact ha.guard (slack := 0) (by rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at ha ⊢; rw [hsub]; lia)

theorem dcall_ef {T : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find").toBitVec)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) {y : QX T} {n : Handle}
    (hmem : P ⊢ QCells y ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hdi : s.regs.rdi.toBitVec.toNat = n) (hn : ∃ v, y.st.node? n = some (.n v))
    (hrep : QRep y) (hroom : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : QAcc y) (harea : StackArea y.lo s.regs.rsp.toBitVec)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ ((T.cells y.S y.tv ∗ LimitCell y.S y.lim ∗ HCells y.S y.hs ∗ WalkArea y.S y.gen y.wb y.ws ∗
        ConLecheX86.Prove.Store.LitCell y.S y.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells y.S y.num) ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)) → E a' s')
    (hk : ∀ (s' : MachineData) (f' : Nat), f' ≤ y.f → QRep (qf y f') →
      ((afterCall s s').regs.rax.toBitVec = 0#64 ↔ (y.V.findV y.st n).isSome = false) →
      wpS rest Q E (afterCall s s')
        (Satisfies (QCells (qf y f') ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := hroom
  refine wpS_callHe (x := ({ st := y.st, V := y.V, img := y.img, e := y.e, n := n, f := y.f } : ConLecheX86.F2.Prove.Env.FindArgs))
    (F := (T.cells y.S y.tv ∗ LimitCell y.S y.lim ∗ HCells y.S y.hs ∗ WalkArea y.S y.gen y.wb y.ws ∗
        ConLecheX86.Prove.Store.LitCell y.S y.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells y.S y.num) ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    htgt hef (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
      memRegion_zero, h14, h15]
    refine Entails.trans hmem ?_
    rw [area_call hr8]
    simp only [QCells, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  · simp only [ConLecheX86.F2.Prove.Env.envFindC, ConLecheX86.F2.Prove.Env.FindPre, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrep.img, hrep.env, hn, hdi⟩, hrep.fuel⟩
  · intro s' hres
    simp only [ConLecheX86.F2.Prove.Env.envFindC, MachineData.noMem, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
      memRegion_zero, h14, h15] at hres ⊢
    obtain ⟨hfd, -⟩ := hres
    have hz : (afterCall s s').regs.rax.toBitVec = 0#64 ↔ (y.V.findV y.st n).isSome = false := by
      revert hfd
      rcases y.V.findV y.st n with _ | c
      · intro h; simp only [Option.isSome_none, iff_true]; exact h.1
      · intro h
        simp only [Option.isSome_some, Bool.true_eq_false, iff_false]
        exact ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.env h
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun f' hf' => ?_)
    refine wpS_weaken ?_ (hk s' f' hf' (qrep_qf hrep hf') hz)
    rw [area_call hr8]
    simp only [QCells, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  · intro ra a' s' hends hm'
    exact hend ra a' s' hends hm'
  · simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
    exact ⟨hacc.1, hacc.2.2.1⟩
  · simp only [Reg64s.get64]
    have ha := harea.below (n := 8) (by lia)
    exact ha.guard (slack := 0) (by rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at ha ⊢; rw [hsub]; lia)

/-! ## The table's entries -/

/-- Entry `j` of the table (the default of `natOpGuardM` beyond 15). -/
abbrev ent (j : Nat) : OpEntry := natOpTbl.getD j ⟨0, 0, 0, 0, []⟩

/-- The 12 words of entry `j`. -/
def entW (j : Nat) : List (BitVec 32) := (ent j).nums.map (BitVec.ofNat 32)

omit [XHost] in
theorem tbl_parts : ∀ j : Fin 15, natOpWords.take (12 * j.val) ++ entW j.val ++ natOpWords.drop (12 * j.val + 12) =
    natOpWords := by decide +kernel

omit [XHost] in
theorem take_len : ∀ j : Fin 15, (natOpWords.take (12 * j.val)).length = 12 * j.val := by decide +kernel

omit [XHost] in
theorem entW_len : ∀ j : Fin 15, (entW j.val).length = 12 := by decide +kernel

/-- The table split at entry `j`. -/
theorem tbl_split (j : Nat) (hj : j < 15) :
    NatOpTblCells = (tblAddr ↦₃₂ᵣ* natOpWords.take (12 * j)) ∗
      ((tblAddr + BitVec.ofNat 64 (48 * j)) ↦₃₂ᵣ* entW j) ∗
        ((tblAddr + BitVec.ofNat 64 (48 * j) + 48#64) ↦₃₂ᵣ* natOpWords.drop (12 * j + 12)) := by
  unfold NatOpTblCells
  conv => lhs; rw [← tbl_parts ⟨j, hj⟩]
  rw [List.append_assoc, words32RO_append, words32RO_append, take_len ⟨j, hj⟩, entW_len ⟨j, hj⟩]
  have e : tblAddr + BitVec.ofNat 64 (4 * (12 * j)) + BitVec.ofNat 64 (4 * 12) =
      tblAddr + BitVec.ofNat 64 (48 * j) + 48#64 := by
    rw [show 4 * (12 * j) = 48 * j by lia]
  rw [e, show 4 * (12 * j) = 48 * j by lia]

/-- The 7 dependency words of entry `j` (padded with 0). -/
def depW (j : Nat) : List (BitVec 32) :=
  ((ent j).deps ++ List.replicate (7 - (ent j).deps.length) 0).map (BitVec.ofNat 32)

omit [XHost] in
theorem entW_eq (j : Nat) : entW j = BitVec.ofNat 32 (ent j).nm :: BitVec.ofNat 32 (ent j).flags ::
    BitVec.ofNat 32 (ent j).ty :: BitVec.ofNat 32 (ent j).dat :: BitVec.ofNat 32 (ent j).deps.length :: depW j := by
  simp only [entW, OpEntry.nums, depW, List.cons_append, List.nil_append, List.map_cons, List.map_append]

omit [XHost] in
/-- Five read-only u32 cells, then a list. -/
theorem ro5 (a : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 32) (ds : List (BitVec 32)) :
    (a ↦₃₂ᵣ* (v0 :: v1 :: v2 :: v3 :: v4 :: ds)) = (a ↦₃₂ᵣ v0) ∗ ((a + 4#64) ↦₃₂ᵣ v1) ∗ ((a + 8#64) ↦₃₂ᵣ v2) ∗
      ((a + 12#64) ↦₃₂ᵣ v3) ∗ ((a + 16#64) ↦₃₂ᵣ v4) ∗ ((a + 20#64) ↦₃₂ᵣ* ds) := by
  simp only [pointsToWords32RO_cons]
  have e1 : a + 4#64 + 4#64 = a + 8#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : a + 8#64 + 4#64 = a + 12#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 12#64 + 4#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : a + 16#64 + 4#64 = a + 20#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e3, e4]

/-- The table split at entry `j`, the entry as cells at `r = tblAddr + 48 j`. -/
theorem tbl_cells (j : Nat) (hj : j < 15) {r : BitVec 64} (hr : r = tblAddr + BitVec.ofNat 64 (48 * j)) :
    NatOpTblCells = (tblAddr ↦₃₂ᵣ* natOpWords.take (12 * j)) ∗
      ((r ↦₃₂ᵣ BitVec.ofNat 32 (ent j).nm) ∗ ((r + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).flags) ∗
        ((r + 8#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).ty) ∗ ((r + 12#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).dat) ∗
        ((r + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).deps.length) ∗ ((r + 20#64) ↦₃₂ᵣ* depW j)) ∗
      ((r + 48#64) ↦₃₂ᵣ* natOpWords.drop (12 * j + 12)) := by
  rw [tbl_split j hj, ← hr, entW_eq, ro5]

omit [XHost] in
/-- The div-mod entries: entry `7 + f` has the flags `1 + 256 f` (bit 0: the Bool checks; the op's field `f` in bits
8..15) and its CERT area at byte `11392 + 64 f` (slot `certBase f`). -/
theorem ent_dm : ∀ f : Fin 8, (ent (7 + f.val)).flags = 1 + 256 * f.val ∧ (ent (7 + f.val)).dat = 11392 + 64 * f.val := by
  decide

omit [XHost] in
theorem slot_nm : ∀ j : Fin 15, (ent j.val).nm = 8192 + 4 * (27 + j.val) := by decide

omit [XHost] in
theorem allNames_some : ∀ j : Fin 15,
    (natOpNames ++ natDivModNames)[j.val]? = some ((natOpNames ++ natDivModNames).getD j.val .anonymous) := by
  decide

omit [XHost] in
theorem opNames_dm : ∀ j : Fin 15, ∀ N : Name, (natOpNames ++ natDivModNames)[j.val]? = some N → N ∈ natDivModNames →
    7 ≤ j.val ∧ natDivModNames[j.val - 7]? = some N := by
  decide

omit [XHost] in
theorem slot_nm' {j : Nat} (hj : j < 15) : (ent j).nm = 8192 + 4 * (27 + j) := slot_nm ⟨j, hj⟩

omit [XHost] in
theorem opNames_dm' {j : Nat} (hj : j < 15) {N : Name} (hN : (natOpNames ++ natDivModNames)[j]? = some N)
    (hm : N ∈ natDivModNames) : 7 ≤ j ∧ natDivModNames[j - 7]? = some N := opNames_dm ⟨j, hj⟩ N hN hm

omit [XHost] in
theorem ent_dm' {f : Nat} (hf : f < 8) : (ent (7 + f)).flags = 1 + 256 * f ∧ (ent (7 + f)).dat = 11392 + 64 * f :=
  ent_dm ⟨f, hf⟩

/-- **The entry `j` that `nat_op_guard` found for `c`** (`nogIdx`): with `c` one of the div-mod names at the view's
`wk`, it is entry `7 + f` of the `f`-th div-mod name, `c` decodes to that name. -/
theorem dm_of_idx {st : Store} {hs : List (BitVec 32)} (hp : PinsOK st hs) {wk : Wk} (hwk : WkOK st wk)
    {c : Handle} {j : Nat} (hj : nogIdx hs c = some j) (hn : natDivModNamesH wk c = true) :
    ∃ f N, j = 7 + f ∧ f < 8 ∧ natDivModNames[f]? = some N ∧ st.decodeN c = some N := by
  obtain ⟨hlt, hpj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hj15 : j < 15 := by simpa [natOpTbl_length] using hlt
  have e : ent j = natOpTbl[j] := by
    simp only [ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rfl
  have hc : hof hs (ent j).nm = c := by rw [e]; exact beq_iff_eq.mp hpj
  have hslotj : hof hs (ent j).nm = hslot hs (27 + j) := by
    unfold hof; rw [slot_nm' hj15]; congr 1; lia
  obtain ⟨M, hM⟩ : ∃ M, (natOpNames ++ natDivModNames)[j]? = some M := ⟨_, allNames_some ⟨j, hj15⟩⟩
  have hd := dec_ops hp hM
  rw [← hslotj, hc] at hd
  simp only [natDivModNamesH, nameIn, List.any_eq_true, nameIs, beq_iff_eq] at hn
  obtain ⟨k, hk, rfl⟩ := hn
  have hkn := hwk k
  rw [hkn, Option.some.injEq] at hd
  have hkm : k.name ∈ natDivModNames := by
    rw [← ConLecheX86.Link.wkN_natDivModNames_name]; exact List.mem_map_of_mem hk
  obtain ⟨h7, hf⟩ := opNames_dm' hj15 hM (hd ▸ hkm)
  refine ⟨j - 7, M, by lia, by lia, hf, by rw [hkn, hd]⟩

/-! ## The stack -/

omit [XHost] in
/-- The stack below the entry `rsp` of `div_mod_pin`: the area below the callees' return slot, the return slot,
the 104-byte frame, the four pushes. -/
theorem stack_layout (lo r : BitVec 64) (h : lo.toNat + 144 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 144#64).toNat - lo.toNat) ∗ memRegion (r - 144#64) 8 ∗ memRegion (r - 136#64) 104 ∗
        memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  rw [F2.Prove.F9.Arms.stack_split lo r 144 h]
  congr 1
  rw [memRegion_split _ 8 136 (by lia), memRegion_split _ 104 32 (by lia), memRegion_split _ 8 24 (by lia),
    memRegion_split _ 8 16 (by lia), memRegion_split _ 8 8 (by lia)]
  have e1 : r - BitVec.ofNat 64 144 + BitVec.ofNat 64 8 = r - 136#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 136#64 + BitVec.ofNat 64 104 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

omit [XHost] in
/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

omit [XHost] in
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

omit [XHost] in
/-- A region of `4k` bytes is `k` u32 cells of any contents. -/
theorem region_w32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a ws := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    refine entails_trans ?_ (sepExists_intro [])
    rw [X86WP.Heap.pointsToWords32_nil]
    exact pure_intro rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four,
      sepExists_sepConj_left]
    refine sepExists_elim (fun v => ?_)
    refine entails_trans (sepConj_mono_right (ih _ (by lia))) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim (fun ws => ?_)
    refine entails_trans ?_ (sepExists_intro (v :: ws))
    rw [X86WP.Heap.pointsToWords32_cons, sepConj_left_comm, pure_sepConj, pure_sepConj]
    intro h ⟨hl, hh⟩
    exact ⟨by simp [hl], hh⟩

omit [XHost] in
/-- u32 cells are a region again. -/
theorem w32_region (a : BitVec 64) (ws : List (BitVec 32)) (h : 4 * ws.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons w ws ih =>
    simp only [List.length_cons] at h ⊢
    rw [X86WP.Heap.pointsToWords32_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by lia,
      memRegion_split a 4 (4 * ws.length) (by lia), memRegion_four]
    exact sepConj_mono (sepExists_intro w) (ih _ (by lia))

omit [XHost] in
/-- **The frame's cells from its region** (any contents). -/
theorem frame_of_region (fp : BitVec 64) :
    memRegion fp 104 ⊢ ∃∗ stw : List (BitVec 32), ∃∗ spw : List (BitVec 32), ∃∗ off : BitVec 64,
      ∃∗ ns : BitVec 32, ∃∗ np : BitVec 32, ∃∗ vw : BitVec 64,
        ⌜stw.length = 12 ∧ spw.length = 8⌝ ∗ FrameCells fp stw spw off ns np vw := by
  rw [memRegion_split fp 48 56 (by lia), memRegion_split _ 32 24 (by lia), memRegion_split _ 8 16 (by lia),
    memRegion_split _ 4 12 (by lia), memRegion_split _ 4 8 (by lia)]
  have e1 : fp + BitVec.ofNat 64 48 = fp + 48#64 := rfl
  have e2 : fp + 48#64 + BitVec.ofNat 64 32 = fp + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : fp + 80#64 + BitVec.ofNat 64 8 = fp + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : fp + 88#64 + BitVec.ofNat 64 4 = fp + 92#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : fp + 92#64 + BitVec.ofNat 64 4 = fp + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, memRegion_eight, memRegion_four, memRegion_four, memRegion_eight]
  refine entails_trans (sepConj_mono (region_w32 fp 12 (by lia))
    (sepConj_mono_left (region_w32 (fp + 48#64) 8 (by lia)))) ?_
  intro h hh
  obtain ⟨h1, h2, hd1, rfl, ⟨stw, hst⟩, hr⟩ := hh
  obtain ⟨h3, h4, hd2, rfl, ⟨spw, hsp⟩, hr2⟩ := hr
  obtain ⟨h5, h6, hd3, rfl, ⟨off, hoff⟩, hr3⟩ := hr2
  obtain ⟨h7, h8, hd4, rfl, ⟨ns, hns⟩, hr4⟩ := hr3
  obtain ⟨h9, h10, hd5, rfl, ⟨np, hnp⟩, ⟨vw, hvw⟩⟩ := hr4
  dsimp only at hst hsp
  rw [pure_sepConj] at hst hsp
  refine ⟨stw, spw, off, ns, np, vw, ?_⟩
  show (⌜stw.length = 12 ∧ spw.length = 8⌝ ∗ FrameCells fp stw spw off ns np vw).holds _
  rw [pure_sepConj]
  exact ⟨⟨hst.1, hsp.1⟩, h1, _, hd1, rfl, hst.2, h3, _, hd2, rfl, hsp.2, h5, _, hd3, rfl, hoff, h7, _, hd4, rfl, hns,
    h9, h10, hd5, rfl, hnp, hvw⟩

omit [XHost] in
/-- The frame's cells are its region again (the epilogue). -/
theorem region_of_frame (fp : BitVec 64) (stw spw : List (BitVec 32)) (off : BitVec 64) (ns np : BitVec 32)
    (vw : BitVec 64) (h1 : stw.length = 12) (h2 : spw.length = 8) :
    FrameCells fp stw spw off ns np vw ⊢ memRegion fp 104 := by
  rw [memRegion_split fp 48 56 (by lia), memRegion_split _ 32 24 (by lia), memRegion_split _ 8 16 (by lia),
    memRegion_split _ 4 12 (by lia), memRegion_split _ 4 8 (by lia)]
  have e1 : fp + BitVec.ofNat 64 48 = fp + 48#64 := rfl
  have e2 : fp + 48#64 + BitVec.ofNat 64 32 = fp + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : fp + 80#64 + BitVec.ofNat 64 8 = fp + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : fp + 88#64 + BitVec.ofNat 64 4 = fp + 92#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : fp + 92#64 + BitVec.ofNat 64 4 = fp + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, memRegion_eight, memRegion_four, memRegion_four, memRegion_eight]
  have r1 := w32_region fp stw (by lia)
  have r2 := w32_region (fp + 48#64) spw (by lia)
  rw [h1] at r1; rw [h2] at r2
  unfold FrameCells
  exact sepConj_mono r1 (sepConj_mono r2 (sepConj_mono (sepExists_intro off) (sepConj_mono (sepExists_intro ns)
    (sepConj_mono (sepExists_intro np) (sepExists_intro vw)))))

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
