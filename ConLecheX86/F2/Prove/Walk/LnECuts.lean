import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftGoECuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln.E
export ConLecheX86.F2.Prove.Walk.LiftGoE (room3 stk32 sat_open1 any_absorb)
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.F2.Prove.Walk.LnCode

def keyE (x : LnEArgs) (t : MachineData) : BitVec 64 := Wn.keyP (ConLecheX86.Prove.Walk.LiftGo.hOf t) 65535 x.nst.num

def addrE (x : LnEArgs) (_t : MachineData) : BitVec 64 := x.pl.off

structure WOK (x : LnEArgs) (nst : Wn.NumSt) : Prop where
  memo : LnMemo x.amount x.st x.nst nst

/-- The walk at the depth `satLbr` leaves the child `c` as it is. -/
abbrev Edge (x : LnEArgs) (c : Nat) : Prop := lwE x.amount c satLbr x.st = some (c, x.st)

/-- The walk at the depth `satLbr` leaves the visited node as it is. -/
abbrev Self (x : LnEArgs) (t : MachineData) : Prop :=
  Stable x.amount x.st (ConLecheX86.Prove.Walk.LiftGo.hOf t) satLbr (ConLecheX86.Prove.Walk.LiftGo.hOf t)

variable [XHost]

/-- What holds of the entry `t` for the whole visit. -/
structure Ctx (dd : Nat) (x : LnEArgs) (t : MachineData) : Prop where
  img : StoreImgOK2 x.st x.img
  h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32
  dec : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  nw : Wn.IsPlace x.pl
  lim : 64 ≤ x.lim.toNat
  room : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 64 ≤ dd + x.lim.toNat
  dd32 : 32 ≤ dd
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  acc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  wr : Wn.NumAcc t.regs.r14.toBitVec
  stk : StackOK dd t
  d64 : dd < 2 ^ 64

/-- The registers with the three words pushed. -/
structure In3 (x : LnEArgs) (t s : MachineData) : Prop where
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
def Cells (x : LnEArgs) (t : MachineData) (nst : Wn.NumSt) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ LnCells t.regs.r14.toBitVec x.lim nst

/-- The memory before the pushes. -/
def Mem0 (dd : Nat) (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (Cells x t x.nst ∗ R)

/-- The memory with the three words pushed. -/
def Mem3 (dd : Nat) (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData) (nst : Wn.NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyE x t) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ addrE x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ (Cells x t nst ∗ R)

/-- The cuts: the visited node's view, the last child, the memo's area. -/
inductive Cut
  | bvar (i : Nat)
  | miss
  | app (f a : Nat)
  | appA (f a : Nat) (nst : Wn.NumSt)
  | bin (ty : Nat)
  | lett (ty v b : Nat)
  | letV (ty v b : Nat) (nst : Wn.NumSt)
  | proj (sn i e : Nat)
  | last (c : Nat) (nst : Wn.NumSt)
  | out (nst : Wn.NumSt)

/-- The registers before the pushes. -/
def Pre0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi

def cuts (dd : Nat) (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .bvar .. => "lift_gn_e__bvar" | .miss => "lift_gn_e__miss"
    | .app .. => "lift_gn_e__app" | .appA .. => "lift_gn_e__app_a" | .bin .. => "lift_gn_e__bin"
    | .lett .. => "lift_gn_e__let" | .letV .. => "lift_gn_e__let_v" | .proj .. => "lift_gn_e__proj"
    | .last .. => "lift_gn_e__last" | .out .. => "lift_gn_e__out"
  pre
    | .bvar i => fun s => Pre0 t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.bvar i)
    | .miss => fun s => Pre0 t s ∧ s.regs.rdx.toBitVec = keyE x t ∧ s.regs.rcx.toBitVec = addrE x t ∧
        ∀ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) ≠ some (.bvar i)
    | .app f a => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.app f a)
    | .appA f a nst => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.app f a) ∧
        Edge x f ∧ WOK x nst
    | .bin ty => fun s => In3 x t s ∧ ∃ b, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.lam ty b) ∨
        x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.forallE ty b)
    | .lett ty v b => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b)
    | .letV ty v b nst => fun s => In3 x t s ∧
        x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.letE ty v b) ∧ Edge x ty ∧ WOK x nst
    | .proj sn i e => fun s => In3 x t s ∧ x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) = some (.proj sn i e)
    | .last c nst => fun s => In3 x t s ∧ s.regs.rdi.toBitVec.toNat = c ∧ (x.st.decodeE c).isSome ∧
        (Edge x c → Self x t) ∧ WOK x nst
    | .out nst => fun s => In3 x t s ∧ Self x t ∧ WOK x nst
  mem
    | .bvar _ | .miss => fun _ => SepProp.Satisfies (Mem0 dd x R ra t)
    | .app .. | .bin .. | .lett .. | .proj .. => fun _ => SepProp.Satisfies (Mem3 dd x R ra t x.nst)
    | .appA _ _ nst | .letV _ _ _ nst | .last _ nst | .out nst => fun _ => SepProp.Satisfies (Mem3 dd x R ra t nst)
  meas
    | .bvar _ => fun _ => 29 | .miss => fun _ => 28
    | .app .. => fun _ => 20 | .bin .. => fun _ => 20 | .lett .. => fun _ => 20 | .proj .. => fun _ => 20
    | .appA .. => fun _ => 15 | .letV .. => fun _ => 15 | .last .. => fun _ => 10 | .out .. => fun _ => 1

/-- The walk at every reservation below `dd` (the induction hypothesis). -/
def Below (dd : Nat) : Prop := ∀ d, d < dd → Whole.MeetsW (lnGoEC d) (LnEWay d) d (Kraken.Labels.label! "lift_gn_e")

/-! ## The memory of the frame -/

theorem e_end {dd : Nat} {x : LnEArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : LnEPost dd x R ra t ⟨st, a⟩ :=
  Or.inl <| Or.inr ⟨h, hm⟩

/-- **A return**: the node itself in `rax`, the area of the stage reached. -/
theorem e_ret {dd : Nat} {x : LnEArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {nst : Wn.NumSt}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hax : st.regs.rax.toBitVec = t.regs.rdi.toBitVec) (hself : Self x t) (hw : WOK x nst)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (Cells x t nst ∗ R)) :
    LnEPost dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl <| Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right nst (SepProp.pure_intro ⟨hax, hself, hw.memo⟩)

/-! ## A child's range and the call on it -/

omit [XHost] in
/-- A child whose range is known stays. -/
theorem edge_of_ne {x : LnEArgs} (hok : StoreImgOK2 x.st x.img) {c : Nat} (hd : (x.st.decodeE c).isSome)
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
def _root_.ConLecheX86.F2.Prove.Walk.LnEArgs.kid (x : LnEArgs) (nst : Wn.NumSt) : LnEArgs := { x with nst := nst }

omit [XHost] in
theorem area32 {r ra ra' a b c : BitVec 64} {dd n : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) (hn : n = 0) {q : BitVec 64} {C R : SepProp} :
    ((r - 32#64) ↦₆₄ ra') ∗ (memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ (C ∗ (memRegion q n ∗ ((r ↦₆₄ ra) ∗ (((r - 8#64) ↦₆₄ a) ∗ (((r - 16#64) ↦₆₄ b) ∗ (((r - 24#64) ↦₆₄ c) ∗ R)))))))
      ⊢ (r ↦₆₄ ra) ∗ (memRegion (r - BitVec.ofNat 64 dd) dd ∗ (C ∗ R)) := by
  subst hn
  have hr := r.isLt
  have top : ∀ (q : BitVec 64) (n : Nat), 8 ≤ n → n < 2 ^ 64 → memRegion (q - BitVec.ofNat 64 n) n = memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (n - 8)) (n - 8) := fun q n h1 h2 => by
    rw [memRegion_split_top (n := 8) h1 h2]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e : ∀ a b c : Nat, a + b = c → r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := fun a b c hc => by rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat, hc]
  have e0 : memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32)))) := by
    rw [top r dd (by omega) hd, top _ (dd - 8) (by omega) (by omega), top _ (dd - 8 - 8) (by omega) (by omega), top _ (dd - 8 - 8 - 8) (by omega) (by omega)]
    simp only [e 8 8 16 rfl, e 16 8 24 rfl, e 24 8 32 rfl]
    rw [show dd - 8 - 8 - 8 - 8 = dd - 32 by omega]
  rw [e0, memRegion_zero, emp_sepConj]
  generalize memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) = G
  have w : ∀ q v : BitVec 64, (q ↦₆₄ v) ⊢ memRegion q 8 := pointsTo64_memRegion
  refine entails_trans (sepConj_mono (w _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (w _ _) (sepConj_mono (w _ _) (sepConj_mono_left (w _ _)))))))) (Entails.of_eq ?_)
  ac_rfl

theorem ask_kid {dd : Nat} (ih : Below dd) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    {x : LnEArgs} {t : MachineData} {R : SepProp} {ra : Int64} {nst : Wn.NumSt} {c : Nat}
    (hx : Ctx dd x t) (h3 : In3 x t s) (hw : WOK x nst) (hdi : s.regs.rdi.toBitVec.toNat = c)
    (hdec : (x.st.decodeE c).isSome)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "lift_gn_e").toBitVec)
    (hmem : P ⊢ Mem3 dd x R ra t nst)
    (hend : ∀ (a' : Int64) (s' : MachineData), GiveUpAt t a' s' → (s'.dmem ⊨ anyHeap ∗ R) → Ex a' s')
    (hway : ∀ st : MachineState, LnEWay dd x R ra t st → Ex st.pc st.data)
    (hret : ∀ (s' : MachineData) (nst' : Wn.NumSt), Edge x c → WOK x nst' →
      wpS rest Q Ex (afterCall s s') (Satisfies (Mem3 dd x R ra t nst'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  have hroom := hx.room h3.lim
  have hlim := hx.lim
  have hge := h3.lim
  have hal := hx.al
  have hd := hx.d64
  have h32 : 32 ≤ dd := by lia
  have hc32 : c < 2 ^ 32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hdec).2.2
  have hsp : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 := by rw [h3.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine Whole.wpS_callW (x := x.kid nst) (D := dd - 24)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyE x t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ addrE x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ R)
    htgt (ih (dd - 32) (by lia)) (by lia) (by lia) ?_ ?_ h3.df ?_ ?_ ?_ ?_ ?_ ?_
  · refine entails_trans hmem ?_
    simp only [Mem3, Cells, lnGoEC, LnEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h3.rsp, h3.r14, h3.r15]
    xent
  · rw [h3.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [lnGoEC, LnEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hx.img, by rw [hdi]; exact hc32, by rw [hdi]; exact hdec, hx.nw, hw.memo.self, hx.lim, ?_, by lia⟩
    intro _
    rw [hsp]
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · intro s' _ m hm
    obtain ⟨nst', ⟨-, hst, hmemo⟩, hm'⟩ := sat_open1 hm
    simp only [LnEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hst hmemo
    rw [hdi] at hst
    refine hret s' nst' (lwE_edge fun _ => hst)
      ⟨hw.memo.trans hmemo⟩ m (Satisfies.mono ?_ hm')
    simp only [Mem3, Cells, lnGoEC, LnEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h3.rsp, h3.r14, h3.r15]
    xent
  · intro ra' a' s' hends hm'
    exact hend a' s' (GiveUpAt.trans hends h3.r14 h3.r15 h3.kept)
      (by have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
  · intro m ra' st hX
    obtain ⟨h1, h2, h3', h4, nst', hmemo, hm⟩ := hX
    have e14 : (callEntry { s with dmem := m } ra').regs.r14 = t.regs.r14 := h3.r14
    have e15 : (callEntry { s with dmem := m } ra').regs.r15 = t.regs.r15 := h3.r15
    have ersp : (callEntry { s with dmem := m } ra').regs.rsp.toBitVec = t.regs.rsp.toBitVec - 32#64 := by rw [callEntry_rsp]; exact hsp
    rw [e14] at h2 hm
    rw [e15] at h3' hm
    rw [ersp] at hm
    exact hway st ⟨h1, h2, h3', h4, nst', hw.memo.trans hmemo, Satisfies.mono (area32 h32 hd (by omega)) hm⟩
  · simp only [lnGoEC, LnEArgs.kid, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h3.r14, h3.r15]
    exact ⟨hx.acc, hx.wr⟩
  · exact stk32 hx.stk h32 hd hsp

end ConLecheX86.F2.Prove.Walk.Ln.E
