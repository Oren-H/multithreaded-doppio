import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.F2.Prove.Env.Base
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.NatOpGuardCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons pointsToWords32RO_nil words32RO_append)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-! ## Ghost updates -/

/-- A ghost with the fuel, the walk generation and the memo's words replaced. -/
def _root_.ConLecheX86.F2.Prove.F9.PinsC.QX.upd {T : Tables2} (x : QX T) (p : Nat × BitVec 32 × List (BitVec 64) × ConLecheX86.F2.Prove.Walk.Wn.NumK) : QX T :=
  { x with f := p.1, gen := p.2.1, ws := p.2.2.1, num := p.2.2.2 }

theorem _root_.ConLecheX86.F2.Prove.F9.PinsC.CheckStep.eq_upd {T : Tables2} {x y : QX T} (h : CheckStep x y) : y = x.upd (y.f, y.gen, y.ws, y.num) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12, h13, h14⟩ := h
  cases y; cases x
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14
  rfl

theorem _root_.ConLecheX86.F2.Prove.F9.PinsC.CheckStep.upd {T : Tables2} {x : QX T} {p : Nat × BitVec 32 × List (BitVec 64) × ConLecheX86.F2.Prove.Walk.Wn.NumK} (h : p.1 ≤ x.f) :
    CheckStep x (x.upd p) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl, rfl⟩

theorem _root_.ConLecheX86.F2.Prove.F9.PinsC.QRep.fuel_down {T : Tables2} {x : QX T} {f' : Nat} (h : QRep x) (hf : f' ≤ x.f) :
    QRep (x.upd (f', x.gen, x.ws, x.num)) :=
  ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩

/-! ## The table -/

/-- Entry `j` of the table (the default of `natOpGuardM` beyond 15). -/
abbrev ent (j : Nat) : OpEntry := natOpTbl.getD j ⟨0, 0, 0, 0, []⟩

/-- The 12 words of entry `j`. -/
def entW (j : Nat) : List (BitVec 32) := (ent j).nums.map (BitVec.ofNat 32)

theorem tbl_parts : ∀ j : Fin 15, natOpWords.take (12 * j.val) ++ entW j.val ++ natOpWords.drop (12 * j.val + 12) =
    natOpWords := by decide +kernel

theorem take_len : ∀ j : Fin 15, (natOpWords.take (12 * j.val)).length = 12 * j.val := by decide +kernel

theorem entW_len : ∀ j : Fin 15, (entW j.val).length = 12 := by decide +kernel

/-- The table split at entry `j`. -/
theorem tbl_split [XHost] (j : Nat) (hj : j < 15) :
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

/-! ## The body's memory -/

variable [XHost]

/-- **The memory between the prologue and the epilogue** (`t` the entry state, `ra` the return address, `R` the
caller's frame, `y` the cells' ghost): the four saved words and the return cell above the pad word, the cells, DECL /
BLOCK and the table, the stack area below the frame. -/
def BodyMem {T : Tables2} (x : QArgs T NOGArgs) (t : MachineData) (ra : Int64) (R : SepProp) (y : QX T) : SepProp :=
  ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((QCells y ∗ (DeclCells x.a.S x.a.d ∗ NatOpTblCells)) ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.x.lo.toNat) ∗
        memRegion (t.regs.rsp.toBitVec - 40#64) 8) ∗ R

/-- The memory at a cut of the body: some ghost `x.x.upd p` that a check's steps reached. -/
def CutMem {T : Tables2} (x : QArgs T NOGArgs) (t : MachineData) (ra : Int64) (R : SepProp) : SepProp :=
  ∃∗ p : Nat × BitVec 32 × List (BitVec 64) × ConLecheX86.F2.Prove.Walk.Wn.NumK, ⌜p.1 ≤ x.x.f ∧ QRep (x.x.upd p)⌝ ∗ BodyMem x t ra R (x.x.upd p)

/-- Opening the cut's ghost under a WP judgement. -/
theorem wpS_cut {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {T : Tables2} {x : QArgs T NOGArgs} {t : MachineData} {ra : Int64} {R : SepProp}
    (h : ∀ q : Nat × BitVec 32 × List (BitVec 64) × ConLecheX86.F2.Prove.Walk.Wn.NumK, q.1 ≤ x.x.f → QRep (x.x.upd q) →
      wpS p Q E s (Satisfies (BodyMem x t ra R (x.x.upd q)))) :
    wpS p Q E s (Satisfies (CutMem x t ra R)) := by
  intro m hm
  obtain ⟨hh, ⟨q, hq⟩, hk⟩ := hm
  simp only [pure_sepConj] at hq
  exact h q hq.1.1 hq.1.2 m ⟨hh, hq.2, hk⟩

/-- Closing a cut's memory. -/
theorem sat_cut {T : Tables2} {x : QArgs T NOGArgs} {t : MachineData} {ra : Int64} {R : SepProp} {m : DataMem}
    (q : Nat × BitVec 32 × List (BitVec 64) × ConLecheX86.F2.Prove.Walk.Wn.NumK) (h1 : q.1 ≤ x.x.f) (h2 : QRep (x.x.upd q))
    (hm : m ⊨ BodyMem x t ra R (x.x.upd q)) : m ⊨ CutMem x t ra R :=
  let ⟨hh, hq, hk⟩ := hm
  ⟨hh, ⟨q, by simp only [pure_sepConj]; exact ⟨⟨h1, h2⟩, hq⟩⟩, hk⟩

/-! ## The calls -/

theorem wpS_weaken {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (hw : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => hw m (Satisfies.mono h hm)

theorem callEntry_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.set64, Reg64s.get64]

/-- The stack area at a call: its return cell taken off the top. -/
theorem area_call {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ memRegion (r - 8#64) 8 :=
  stack_split (n := 8) h

/-- **A call of `nat_shape`** over `natShapeC T`, at a state whose memory holds the cells `y`, the stack area below
`rsp` and a frame `F`: the continuation gets the model's answer in `rax`, a ghost `y.upd p` (fuel down) and the same
shape back. -/
theorem call_ns {T : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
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
    (hk : ∀ (s' : MachineData) (p : Nat × BitVec 32 × List (BitVec 64) × ConLecheX86.F2.Prove.Walk.Wn.NumK), p.1 ≤ y.f → QRep (y.upd p) →
      resB (natShapeM y a.n a.kd a.t a.lp) (afterCall s s') →
      wpS rest Q E (afterCall s s')
        (Satisfies (QCells (y.upd p) ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine wpS_callHe (x := (⟨y, a⟩ : QArgs T NSArgs)) (F := F) htgt hns (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    simp only [natShapeC, qC, sigNS, callEntry_rsp, MachineData.noMem, Reg64s.get64, BitVec.sub_zero,
      memRegion_zero]
    refine Entails.trans hmem ?_
    rw [area_call hr8]
    exact Entails.of_eq (by ac_rfl)
  ·
    simp only [natShapeC, qC, MachineData.noMem]
    refine ⟨?_, ?_, ?_, hrep, ?_⟩
    · simp only [callEntry, Reg64s.set64, Reg64s.get64]; exact h14
    · simp only [callEntry, Reg64s.set64, Reg64s.get64]; exact h15
    · simpa only [sigNS, callEntry, Reg64s.set64, Reg64s.get64] using hregs
    · show y.lo.toNat + 32 ≤ (callEntry s 0).regs.rsp.toBitVec.toNat
      rw [callEntry_rsp, hsub]; lia
  ·
    intro s' hres
    simp only [natShapeC, qC, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero,
      memRegion_zero] at hres ⊢
    obtain ⟨b, hb, hrax⟩ := hres
    simp only [Option.some.injEq] at hb
    subst hb
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x' hx' => ?_)
    have he := hx'.1.eq_upd
    have hp : x'.f ≤ y.f := hx'.1.2.2.2.2.2.2.2.2.2.1
    refine wpS_weaken ?_ (hk s' (x'.f, x'.gen, x'.ws, x'.num) hp (he ▸ hx'.2) hrax)
    rw [← he, area_call hr8]
    simp only [sigNS, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  ·
    intro ra a' s' hends hm'
    exact hend ra a' s' hends hm'
  ·
    simp only [natShapeC, qC, sigNS, MachineData.noMem]
    refine ⟨hacc, trivial, ?_⟩
    rw [callEntry_rsp]
    exact harea.below (n := 8) hr8
  ·
    simp only [Reg64s.get64]
    have ha := harea.below (n := 8) hr8
    exact ha.guard (slack := 0) (by rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at ha ⊢; rw [hsub]; lia)

theorem call_ef {T : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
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
    (hk : ∀ (s' : MachineData) (f' : Nat), f' ≤ y.f → QRep (y.upd (f', y.gen, y.ws, y.num)) →
      ((afterCall s s').regs.rax.toBitVec = 0#64 ↔ (y.V.findV y.st n).isSome = false) →
      wpS rest Q E (afterCall s s')
        (Satisfies (QCells (y.upd (f', y.gen, y.ws, y.num)) ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F))) :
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
  ·
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
      memRegion_zero, h14, h15]
    refine Entails.trans hmem ?_
    rw [area_call hr8]
    simp only [QCells, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  ·
    simp only [ConLecheX86.F2.Prove.Env.envFindC, ConLecheX86.F2.Prove.Env.FindPre, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrep.img, hrep.env, hn, hdi⟩, hrep.fuel⟩
  ·
    intro s' hres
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
    refine wpS_weaken ?_ (hk s' f' hf' (hrep.fuel_down hf') hz)
    rw [area_call hr8]
    simp only [QCells, QX.upd, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  ·
    intro ra a' s' hends hm'
    exact hend ra a' s' hends hm'
  ·
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
    exact ⟨hacc.1, hacc.2.2.1⟩
  ·
    simp only [Reg64s.get64]
    have ha := harea.below (n := 8) (by lia)
    exact ha.guard (slack := 0) (by rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at ha ⊢; rw [hsub]; lia)

/-! ## Names, and the table's entries as cells -/

omit [XHost] in
/-- A handle that decodes to a name is a name node. -/
theorem node_of_decodeN {st : Store} {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  unfold Store.decodeN at hd
  rcases hv : st.viewN? h with _ | v
  · rw [hv] at hd; exact absurd hd (by simp)
  · exact ⟨v, ConLecheX86.Link.node?_of_viewN hv⟩

/-- The 7 dependency words of entry `j` (padded with 0). -/
def depW (j : Nat) : List (BitVec 32) :=
  ((ent j).deps ++ List.replicate (7 - (ent j).deps.length) 0).map (BitVec.ofNat 32)

omit [XHost] in
theorem entW_eq (j : Nat) : entW j = BitVec.ofNat 32 (ent j).nm :: BitVec.ofNat 32 (ent j).flags ::
    BitVec.ofNat 32 (ent j).ty :: BitVec.ofNat 32 (ent j).dat :: BitVec.ofNat 32 (ent j).deps.length :: depW j := by
  simp only [entW, OpEntry.nums, depW, List.cons_append, List.nil_append, List.map_cons, List.map_append]

omit [XHost] in
theorem depW_len : ∀ j : Fin 15, (depW j.val).length = 7 := by decide +kernel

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

/-- **The entry at `r` (= `tblAddr + 48 j`) as cells**: name, flags, type, data, count, the 7 dependency words. -/
theorem ent_cells (r : BitVec 64) (j : Nat) :
    (r ↦₃₂ᵣ* entW j) = (r ↦₃₂ᵣ BitVec.ofNat 32 (ent j).nm) ∗ ((r + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).flags) ∗
      ((r + 8#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).ty) ∗ ((r + 12#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).dat) ∗
      ((r + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).deps.length) ∗ ((r + 20#64) ↦₃₂ᵣ* depW j) := by
  rw [entW_eq, ro5]

/-- The table split at entry `j`, the entry as cells at `r = tblAddr + 48 j`. -/
theorem tbl_cells (j : Nat) (hj : j < 15) {r : BitVec 64} (hr : r = tblAddr + BitVec.ofNat 64 (48 * j)) :
    NatOpTblCells = (tblAddr ↦₃₂ᵣ* natOpWords.take (12 * j)) ∗
      ((r ↦₃₂ᵣ BitVec.ofNat 32 (ent j).nm) ∗ ((r + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).flags) ∗
        ((r + 8#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).ty) ∗ ((r + 12#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).dat) ∗
        ((r + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 (ent j).deps.length) ∗ ((r + 20#64) ↦₃₂ᵣ* depW j)) ∗
      ((r + 48#64) ↦₃₂ᵣ* natOpWords.drop (12 * j + 12)) := by
  rw [tbl_split j hj, ← hr, ent_cells]

end ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
