import ConLecheX86.F2.Prove.Walk.LiftGoEC
import ConLecheX86.F2.Prove.Walk.LiftGoEnds
import ConLecheX86.F2.Prove.Walk.LiftGoModel
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Mech.CallRoom
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

/-- The memo's key of a visit: the node at the depth `satLbr`. -/
def keyE (t : MachineData) : BitVec 64 := liftKey (ConLecheX86.Prove.Walk.LiftGo.hOf t) satLbr

/-- The visit's slot in the area. -/
def slotE (t : MachineData) : Nat := kslot liftKind (slotOf (keyE t))

/-- The visit's slot address without kind 3's offset. -/
def addrE (x : LiftEArgs) (t : MachineData) : BitVec 64 := x.wbase + BitVec.ofNat 64 (16 * slotOf (keyE t))

/-- The memo's area at a stage of the visit. -/
structure WOK (x : LiftEArgs) (ws : List (BitVec 64)) : Prop where
  len : ws.length = aWords
  memo : MemoOK (LiftP x.amount x.st) liftKind x.gen ws
  stamps : StampsLe x.gen ws
  live : ∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws x.gen ws

/-- The walk at the depth `satLbr` leaves the child `c` as it is. -/
abbrev Edge (x : LiftEArgs) (c : Nat) : Prop := lwE x.amount c satLbr x.st = some (c, x.st)

/-- The walk at the depth `satLbr` leaves the visited node as it is. -/
abbrev Self (x : LiftEArgs) (t : MachineData) : Prop :=
  Stable x.amount x.st (ConLecheX86.Prove.Walk.LiftGo.hOf t) satLbr (ConLecheX86.Prove.Walk.LiftGo.hOf t)

variable [XHost]

/-- What holds of the entry `t` for the whole visit. -/
structure Ctx (dd : Nat) (x : LiftEArgs) (t : MachineData) : Prop where
  img : StoreImgOK2 x.st x.img
  h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32
  dec : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  nw : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64
  lim : 32 ≤ x.lim.toNat
  room : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 ≤ dd + x.lim.toNat
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  acc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  wr : WrOK x.wbase (8 * aWords)
  stk : StackOK dd t
  d64 : dd < 2 ^ 64

/-- The registers with the three words pushed. -/
structure In3 (x : LiftEArgs) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s
  lim : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  rbx : s.regs.rbx = t.regs.rdi

/-- The store's cells and the walk's. -/
def Cells (x : LiftEArgs) (t : MachineData) (ws : List (BitVec 64)) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws

/-- The memory before the pushes. -/
def Mem0 (dd : Nat) (x : LiftEArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (Cells x t x.ws ∗ R)

/-- The memory with the three words pushed. -/
def Mem3 (dd : Nat) (x : LiftEArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyE t) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ addrE x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ (Cells x t ws ∗ R)

/-- The cuts: the visited node's view, the last child, the memo's area. -/
inductive Cut
  | entry
  | bvar (i : Nat)
  | miss
  | app (f a : Nat)
  | appA (f a : Nat) (ws : List (BitVec 64))
  | bin (ty : Nat)
  | lett (ty v b : Nat)
  | letV (ty v b : Nat) (ws : List (BitVec 64))
  | proj (sn i e : Nat)
  | last (c : Nat) (ws : List (BitVec 64))
  | out (ws : List (BitVec 64))

/-- The registers before the pushes. -/
def Pre0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi

def cuts (dd : Nat) (x : LiftEArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "lift_go_e" | .bvar .. => "lift_go_e__bvar" | .miss => "lift_go_e__miss"
    | .app .. => "lift_go_e__app" | .appA .. => "lift_go_e__app_a" | .bin .. => "lift_go_e__bin"
    | .lett .. => "lift_go_e__let" | .letV .. => "lift_go_e__let_v" | .proj .. => "lift_go_e__proj"
    | .last .. => "lift_go_e__last" | .out .. => "lift_go_e__out"
  pre
    | .entry => fun s => Pre0 t s
    | .bvar i => fun s => Pre0 t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.bvar i)
    | .miss => fun s => Pre0 t s ∧ s.regs.rdx.toBitVec = keyE t ∧ s.regs.rcx.toBitVec = addrE x t ∧
        ∀ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) ≠ some (.bvar i)
    | .app f a => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.app f a)
    | .appA f a ws => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.app f a) ∧
        Edge x f ∧ WOK x ws
    | .bin ty => fun s => In3 x t s ∧ ∃ b, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.lam ty b) ∨
        x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.forallE ty b)
    | .lett ty v b => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b)
    | .letV ty v b ws => fun s => In3 x t s ∧
        x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b) ∧ Edge x ty ∧ WOK x ws
    | .proj sn i e => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.proj sn i e)
    | .last c ws => fun s => In3 x t s ∧ s.regs.rdi.toBitVec.toNat = c ∧ (x.st.decodeE c).isSome ∧
        (Edge x c → Self x t) ∧ WOK x ws
    | .out ws => fun s => In3 x t s ∧ Self x t ∧ WOK x ws
  mem
    | .entry | .bvar _ | .miss => fun _ => SepProp.Satisfies (Mem0 dd x R ra t)
    | .app .. | .bin .. | .lett .. | .proj .. => fun _ => SepProp.Satisfies (Mem3 dd x R ra t x.ws)
    | .appA _ _ ws | .letV _ _ _ ws | .last _ ws | .out ws => fun _ => SepProp.Satisfies (Mem3 dd x R ra t ws)
  meas
    | .entry => fun _ => 30 | .bvar _ => fun _ => 29 | .miss => fun _ => 28
    | .app .. => fun _ => 20 | .bin .. => fun _ => 20 | .lett .. => fun _ => 20 | .proj .. => fun _ => 20
    | .appA .. => fun _ => 15 | .letV .. => fun _ => 15 | .last .. => fun _ => 10 | .out .. => fun _ => 1

/-- The walk at every reservation below `dd` (the induction hypothesis). -/
def Below (dd : Nat) : Prop := ∀ d, d < dd → (liftGoEC d).Meets d (Kraken.Labels.label! "lift_go_e")

/-! ## The memory of the frame -/

omit [XHost] in
/-- The grant below the return cell, the three words apart. -/
theorem room3 (r : BitVec 64) {dd : Nat} (h : 24 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24))) := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 16#64) (n := 8) (by lia) (by lia),
    show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd - 8 - 8 - 8 = dd - 24 by lia]

/-- The stack below a call made with the three words pushed. -/
theorem stk32 {dd : Nat} {r r' : BitVec 64} (h : StackAt dd r) (h32 : 32 ≤ dd) (hd : dd < 2 ^ 64)
    (hr : r' = r - 32#64) : StackAt (dd - 32) r' := by
  subst hr
  have e : ((r - 32#64 - BitVec.ofNat 64 (dd - 32)) - (r - BitVec.ofNat 64 dd)).toNat = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

/-! ## The two ends -/

theorem e_end {dd : Nat} {x : LiftEArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : (liftGoEC dd).Outcome dd x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

/-- **A return**: the node itself in `rax`, the area of the stage reached. -/
theorem e_ret {dd : Nat} {x : LiftEArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {ws : List (BitVec 64)}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hax : st.regs.rax.toBitVec = t.regs.rdi.toBitVec) (hself : Self x t) (hw : WOK x ws)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (Cells x t ws ∗ R)) :
    (liftGoEC dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right ws (SepProp.pure_intro ⟨hax, hself, hw.len, hw.memo, hw.stamps, hw.live⟩)

/-! ## A child's range and the call on it -/

omit [XHost] in
/-- A child whose range is known stays. -/
theorem edge_of_ne {x : LiftEArgs} (hok : StoreImgOK2 x.st x.img) {c : Nat} (hd : (x.st.decodeE c).isSome)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD c 0#32 >>> 16)) == 65535#32) = false) : Edge x c := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hr := range_half hok hv
  refine lwE_cut ?_
  have h1 : x.st.lbr c ≠ 65535 := by
    intro he
    have h2 : BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD c 0#32 >>> 16)) = 65535#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hr] at he
      simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth] at he
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      have e0 : (0 : BitVec 32) = 0#32 := rfl
      rw [e0] at he
      have := (x.img.us.getD c 0#32).isLt
      lia
    rw [h2] at h; exact absurd h (by decide)
  have h3 : x.st.lbr c < 65536 := by
    rw [← hr]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  have h4 : x.st.lbr c < satLbr := by simp only [satLbr]; lia
  have h5 : x.st.lbr c ≤ satLbr := Nat.le_of_lt h4
  simp [lbrCut, h4, h5]

/-- The ghost values of a visit of a child at a stage. -/
def _root_.ConLecheX86.F2.Prove.Walk.LiftEArgs.kid (x : LiftEArgs) (ws : List (BitVec 64)) : LiftEArgs := { x with ws := ws }

omit [XHost] in
theorem sat_open1 {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- **The call of `lift_go_e` on the child in `rdi`**, the three words pushed: after it the child is known to stay, the area is at
the next stage, and the registers the frame speaks of are as before (`afterCall s s'`). -/
theorem ask_kid {dd : Nat} (ih : Below dd) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    {x : LiftEArgs} {t : MachineData} {R : SepProp} {ra : Int64} {ws : List (BitVec 64)} {c : Nat}
    (hx : Ctx dd x t) (h3 : In3 x t s) (hw : WOK x ws) (hdi : s.regs.rdi.toBitVec.toNat = c)
    (hdec : (x.st.decodeE c).isSome)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "lift_go_e").toBitVec)
    (hmem : P ⊢ Mem3 dd x R ra t ws)
    (hend : ∀ (a' : Int64) (s' : MachineData), GiveUpAt t a' s' → (s'.dmem ⊨ anyHeap ∗ R) → Ex a' s')
    (hret : ∀ (s' : MachineData) (ws' : List (BitVec 64)), Edge x c → WOK x ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (Mem3 dd x R ra t ws'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  have hroom := hx.room h3.lim
  have hlim := hx.lim
  have hge := h3.lim
  have hal := hx.al
  have hd := hx.d64
  have h32 : 32 ≤ dd := by lia
  have hc32 : c < 2 ^ 32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hdec).2.2
  have hsp : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 := by rw [h3.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine wpS_callR' (x := x.kid ws) (D := dd - 24)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyE t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ addrE x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ R)
    htgt (ih (dd - 32) (by lia)) (by lia) (by lia) ?_ ?_ h3.df ?_ ?_ ?_ ?_ ?_
  · refine entails_trans hmem ?_
    simp only [Mem3, Cells, liftGoEC, LiftEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h3.rsp, h3.r14, h3.r15]
    xent
  · rw [h3.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [liftGoEC, LiftEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hx.img, by rw [hdi]; exact hc32, by rw [hdi]; exact hdec, hw.len, hx.nw, hw.memo, hw.stamps, hx.lim, ?_⟩
    intro _
    rw [hsp]
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · intro s' _ m hm
    obtain ⟨ws', ⟨-, hst, hlen, hmemo, hstmp, hlive⟩, hm'⟩ := sat_open1 hm
    simp only [LiftEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hst hmemo hstmp hlive
    rw [hdi] at hst
    refine hret s' ws' (lwE_edge fun _ => hst)
      ⟨hlen, hmemo, hstmp, fun k hk hne => (hw.live k hk hne).trans (hlive k hk hne)⟩ m (Satisfies.mono ?_ hm')
    simp only [Mem3, Cells, liftGoEC, LiftEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h3.rsp, h3.r14, h3.r15]
    xent
  · intro ra' a' s' hends hm'
    exact hend a' s' (GiveUpAt.trans hends h3.r14 h3.r15 h3.kept)
      (by have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
  · simp only [liftGoEC, LiftEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h3.r14, h3.r15]
    exact ⟨hx.acc, hx.wr⟩
  · exact stk32 hx.stk h32 hd hsp

end ConLecheX86.F2.Prove.Walk.LiftGoE
