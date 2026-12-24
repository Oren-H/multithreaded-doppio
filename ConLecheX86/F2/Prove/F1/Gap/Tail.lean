import ConLecheX86.F2.Prove.F1.Gap.Law
import ConLecheX86.F2.Prove.F1.Gap.MaskLive
import ConLecheX86.F2.Prove.F1.IdTail
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc MapImg MaskScr NamAcc)
open ConLecheX86.F2.Prove.F1.Masks (NTab MasksOK Covers NamesOf covers_leaf)
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F1.Apply ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.F2.Prove.F1.Gap
open ConLecheX86.F2.Prove.F1.IdTail

/-- The parse state with the store `st` and one more value of the kind. -/
def push : Kind → PState → Store → Handle → PState
  | .name, p, st, h => { p with st := st, names := p.names.push h }
  | .level, p, st, h => { p with st := st, levels := p.levels.push h }
  | .expr, p, st, h => { p with st := st, exprs := p.exprs.push h }

/-- The renumbering with the kind's id `i` bound. -/
def ren : Kind → RenMap → Nat → RenMap
  | .name, m, i => { m with names := m.names.bind i }
  | .level, m, i => { m with levels := m.levels.bind i }
  | .expr, m, i => { m with exprs := m.exprs.bind i }

/-- **The mark behind the common end**: a line whose renumbering binds the kind's id `i` leaves it unset when `i` is due. -/
theorem markOK_of {κ : Kind} {m : RenMap} {i : Nat} {L L' : ConLeche.Frontend.LineRec} (h : renLine m L = some (L', ren κ m i)) (ids : IdImg) (g : Bool) :
    MarkOK ids g (g || decide (i ≠ κ.cnt ids)) L := by
  have key : ∀ {a : IdRen} {i' : Nat}, a.free i' = true → a.bind i' = a.bind i → i = i' := fun {a i'} hf he => by
    have h1 : (if i' = i' then some a.next else a.get i') = (if i' = i then some a.next else a.get i') := congrFun (congrArg IdRen.get he) i'
    rw [ite_eq_left rfl] at h1
    by_cases e : i' = i
    · exact e.symm
    · rw [ite_eq_right e, (ConLecheX86.Link.Renum.free_iff.mp hf).1] at h1; cases h1
  have no : ∀ {a : IdRen} {i' : Nat}, a.bind i' ≠ a := fun {a i'} he => by
    have := congrArg IdRen.next he
    exact absurd (show a.next + 1 = a.next from this) (by lia)
  refine ⟨fun e => by rw [e]; rfl, fun e hd => ?_⟩
  rw [e, Bool.false_or, decide_eq_false_iff_not, Classical.not_not]
  cases L with
  | name i' r =>
    simp only [renLine] at h
    split at h
    · rename_i hf
      have h2 := congrArg Prod.snd (Option.some.inj h)
      cases κ with
      | name => exact (key hf (congrArg RenMap.names h2)).trans hd
      | level => exact absurd (congrArg RenMap.names h2) no
      | expr => exact absurd (congrArg RenMap.names h2) no
    · cases h
  | level i' r =>
    simp only [renLine] at h
    split at h
    · rename_i hf
      have h2 := congrArg Prod.snd (Option.some.inj h)
      cases κ with
      | name => exact absurd (congrArg RenMap.levels h2) no
      | level => exact (key hf (congrArg RenMap.levels h2)).trans hd
      | expr => exact absurd (congrArg RenMap.levels h2) no
    · cases h
  | expr i' r =>
    simp only [renLine] at h
    split at h
    · rename_i hf
      have h2 := congrArg Prod.snd (Option.some.inj h)
      cases κ with
      | name => exact absurd (congrArg RenMap.exprs h2) no
      | level => exact absurd (congrArg RenMap.exprs h2) no
      | expr => exact (key hf (congrArg RenMap.exprs h2)).trans hd
    · cases h
  | decl d =>
    have h2 := (congrArg Prod.snd (Option.some.inj h)).symm
    cases κ with
    | name => exact absurd (congrArg RenMap.names h2) no
    | level => exact absurd (congrArg RenMap.levels h2) no
    | expr => exact absurd (congrArg RenMap.exprs h2) no
  | header =>
    have h2 := (congrArg Prod.snd (Option.some.inj h)).symm
    cases κ with
    | name => exact absurd (congrArg RenMap.names h2) no
    | level => exact absurd (congrArg RenMap.levels h2) no
    | expr => exact absurd (congrArg RenMap.exprs h2) no

/-- A handle of the kind decodes. -/
def decs : Kind → Store → Handle → Bool
  | .name, st, h => (st.decodeN h).isSome
  | .level, st, h => (st.decodeL h).isSome
  | .expr, st, h => (st.decodeE h).isSome

/-- The counter behind the binding. -/
def up (i n : Nat) : Nat := if i = n then n + 1 else n

/-! ## The words of a line's masks -/

theorem pointsTo32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- A region of 4 bytes holds some word. -/
theorem region_word32 (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  have hl : bs.length = 4 := hb.1
  have hv : bytesW .W32 (BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec))) = bs := by
    have hb' := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
    simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
    rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb']
    simp [List.map_map, Function.comp_def]
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  show (a ↦₃₂ _).holds h
  rw [show (a ↦₃₂ BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec))) = (a ↦ₛ bytesW .W32 _) from ptsW_eq .W32 a _, hv]
  exact hb.2

theorem GCells.showK {S : BitVec 64} {ids : IdImg} {g : Bool} {A F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ GCells S ids g ∗ F) : ∃ k, m ⊨ A ∗ GCellsK S ids g k ∗ F := by
  have h1 : m ⊨ ∃∗ k : BitVec 32, A ∗ GCellsK S ids g k ∗ F := by
    refine Satisfies.mono ?_ h
    unfold GCells GCellsK MaskScr
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (region_word32 _)))))) ?_
    simp only [sepExists_sepConj, sepConj_sepExists]
    exact fun _ h => h
  obtain ⟨h, hh, hk⟩ := h1
  obtain ⟨k, hh⟩ := hh
  exact ⟨k, h, hh, hk⟩

variable [XHost]

/-- **The law behind a binding**; `hk`: the mask that the id gets covers the level names of its node (`covers_name`: a name has none); it is asked only
for an id that has a mask (`Kind.mlim`). -/
theorem GapOK.bindK {p : PState} {m : RenMap} {img : StoreImg2} {ids : IdImg} {g : Bool} (h : GapOK p m img ids g) (κ : Kind) {st' : Store} {img' : StoreImg2} (hx : Store.Ext p.st st')
    (hok : StoreImgOK2 st' img') {v : BitVec 32} (hd : decs κ st' v.toNat = true) (hv : v ≠ 0#32) {i : Nat} (hi : i < ids.cap) (h0 : (κ.map ids).cells.getD i 0#32 = 0#32) {k : BitVec 32}
    (hk : i < κ.mlim → Covers ids.tab k (NamesOf st' v.toNat)) :
    GapOK (push κ p st' v.toNat) (ren κ m i) img' (κ.bind ids i v (up i (κ.cnt ids)) k) (g || decide (i ≠ κ.cnt ids)) := by
  have hg : g = true → (g || decide (i ≠ κ.cnt ids)) = true := fun e => by rw [e]; rfl
  have eN := ConLecheX86.Prove.F1.Apply.AllDec.extN hx h.nmDec
  have eL := ConLecheX86.Prove.F1.Apply.AllDec.extL hx h.lvDec
  have eE := ConLecheX86.Prove.F1.Apply.AllDec.extE hx h.exDec
  have hm : MasksOK ids.tab st' ids.ex.cells ids.lv.cells ids.exm ids.lvm ids.xl := h.masks.grow h.masks.tab (.refl _) h.st.wf hx h.live_ex h.live_lv
  cases κ with
  | name => exact ⟨hok, (h.nm.bind h.cap hi h0 hv).2.2, h.lv.mark _ hg, h.ex.mark _ hg, h.room.setN _ _ _, ConLecheX86.Prove.F1.Apply.AllDec.push eN hd, eL, eE, hm⟩
  | level => exact ⟨hok, h.nm.mark _ hg, (h.lv.bind h.cap hi h0 hv).2.2, h.ex.mark _ hg, h.room.setL _ _ _ _, eN, ConLecheX86.Prove.F1.Apply.AllDec.push eL hd, eE, hm.level v k hk⟩
  | expr => exact ⟨hok, h.nm.mark _ hg, h.lv.mark _ hg, (h.ex.bind h.cap hi h0 hv).2.2, h.room.setE _ _ _ _, eN, eL, ConLecheX86.Prove.F1.Apply.AllDec.push eE hd, hm.expr v k (fun h => hk (Nat.lt_of_lt_of_le h hm.lim))⟩

/-- A name's node has no level name below it. -/
theorem covers_name {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) (T : NTab) (k : BitVec 32) : Covers T k (NamesOf st h) := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeN hd
  exact covers_leaf hw (by intro n e; cases e) rfl T k

/-- **The common end over the law's cells**: every id comes back bound, the counter and the mark as `KindOK.bind` says them. -/
theorem tail_bind {κ : Kind} {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Q mask) {T : MachineState → Prop}
    {s : MachineData} {ids : IdImg} {g : Bool} {k : BitVec 32} {i : Nat} {ra : Int64} {F : SepProp} (hcx : s.regs.rcx.toBitVec.toNat = i) (hi : i < ids.cap)
    (hlen : ids.cap ≤ (κ.map ids).cells.length) (hcap : ids.cap ≤ 2 ^ 32) (hn : κ.cnt ids ≤ ids.cap) (hx : ids.exm.length = ids.xl ∧ ids.xl ≤ 2 ^ 28) (hl : ids.lvm.length = 2 ^ 17)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hia : IdAcc ids) (hna : NamAcc s.regs.r14.toBitVec) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hstk : StackAt 0 s.regs.rsp.toBitVec)
    (hok : ∀ st, Back s st → st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗
      GCells s.regs.r14.toBitVec (κ.bind ids i (BitVec.setWidth 32 s.regs.rax.toBitVec) (up i (κ.cnt ids)) (mask ids i k)) (g || decide (i ≠ κ.cnt ids)) ∗ F → T ⟨st, ra⟩) :
    wpS P (Q T) (fun a s' => Runs a s' T) s (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCellsK s.regs.r14.toBitVec ids g k ∗ F)) := by
  have h2 : ids.cap < 2 ^ 64 := Nat.lt_of_le_of_lt hcap (by decide)
  have h32 : ∀ (S : BitVec 64), ((S + 4032#64) ↦₃₂ k) ⊢ memRegion (S + 4032#64) 4 := fun S => pointsTo32_region _ _
  unfold GCellsK
  refine wpS_conseq (M' := Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ IdCells s.regs.r14.toBitVec ids ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord g) ∗
    ((s.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ (memRegion (s.regs.r14.toBitVec + 4040#64) 8 ∗ F))) (fun m hm => Satisfies.mono (by xent) hm)
    (hend hcx hi hlen hcap (Nat.lt_of_le_of_lt hn h2) hx hl hS hia hna hal hdf hstk (fun e st hb hm => hok st hb ?_) (fun e st hb hm => hok st hb ?_))
  · unfold GCells up MaskScr
    rw [ite_eq_left e, show (g || decide (i ≠ κ.cnt ids)) = g by simp [e]]
    refine Satisfies.mono (sepConj_mono_right ?_) hm
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (h32 _)))) ?_
    xent
  · unfold GCells up MaskScr
    rw [ite_eq_right e, show (g || decide (i ≠ κ.cnt ids)) = true by simp [e]]
    refine Satisfies.mono (sepConj_mono_right ?_) hm
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (h32 _)))) ?_
    show _ ⊢ (IdCells _ _ ∗ ((_ + 3696#64) ↦₃₂ 1#32) ∗ _) ∗ F
    xent

/-! ## The store's part of an applier -/

omit [XHost] in
/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
/-- The applier's grant of `dg + 16` bytes below its entry `rsp` `r`: the pad word, the call's return slot, the
callee's grant. -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

/-- The pushed id's slot. -/
theorem StackAt.pad {dg : Nat} {r : BitVec 64} (h : StackAt (dg + 16) r) (hdg : dg + 16 < 2 ^ 64) : WrOK (r - 8#64) 8 := by
  refine h.2.within ?_
  have e : r - 8#64 - (r - BitVec.ofNat 64 (dg + 16)) = BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

omit [XHost] in
theorem ult_cap {a : BitVec 64} {c : Nat} (hc : c ≤ 2 ^ 32) (h : a.ult (BitVec.ofNat 64 c) = true) : a.toNat < c := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  rwa [Nat.mod_eq_of_lt (by lia)] at h

omit [XHost] in
theorem idx_of_cap {a : BitVec 64} {c : Nat} (hc : c ≤ 2 ^ 32) (h : a.toNat < c) : (a * 4#64).toNat / 4 = a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem zext_word (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

omit [XHost] in
theorem away4 {A B C D R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ (B ∗ (C ∗ (D ∗ R)))) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc A B] at hm; exact ConLecheX86.Prove.F1.Apply.drop3 hm

/-- The kind's values. -/
def vals : Kind → PState → Array Handle
  | .name, p => p.names
  | .level, p => p.levels
  | .expr, p => p.exprs

/-- The kind's renumbering. -/
def rens : Kind → RenMap → IdRen
  | .name, m => m.names
  | .level, m => m.levels
  | .expr, m => m.exprs

omit [XHost] in
theorem node_pos {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node} (hv : st.node? h = some v) : h ≠ 0 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  exact fun h0 => absurd (h0 ▸ (hok.wf.span h ent hent).1) (by decide)

omit [XHost] in
/-- A handle that decodes is a word, and not 0. -/
theorem decs_word (κ : Kind) {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : BitVec 64} (hd : decs κ st h.toNat = true) :
    (BitVec.setWidth 32 h).toNat = h.toNat ∧ BitVec.setWidth 32 h ≠ 0#32 := by
  have ⟨v, hv⟩ : ∃ v, st.node? h.toNat = some v := by
    cases κ with
    | name => exact let ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeN hd; ⟨_, hv⟩
    | level => exact let ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeL hd; ⟨_, hv⟩
    | expr => exact let ⟨_, hv⟩ := live_of_decodeE hd; ⟨_, hv⟩
  have h32 := ConLecheX86.F2.Prove.F1.Apply.lt32_of_node hok hv
  have e : (BitVec.setWidth 32 h).toNat = h.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
  exact ⟨e, fun h0 => node_pos hok hv (by rw [← e, h0]; rfl)⟩

theorem tail_endK {κ : Kind} {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Q mask) {V : Tables2} {R : Type} {mk : Nat → R → ConLeche.Frontend.LineRec} {entry : PState → Nat → R → Except Exit PState}
    {regs : R → MachineData → Prop} {d : Nat} (hd : d < 2 ^ 64) {x : GArgs V R} {F : SepProp} {ra : Int64} {t s : MachineData} {M : Mem 64 → Prop} {tb : NTab} {K : BitVec 32 → Prop} {T : MachineState → Prop}
    (hT : ∀ st, (applyG V mk entry regs).Outcome d x F ra t st → T st)
    (hG : GapOK x.p x.m x.img { x.ids with tab := tb } x.g) (hle : x.ids.tab.Le tb) (hcx : s.regs.rcx.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : (κ.map x.ids).cells.getD x.i 0#32 = 0#32)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec) (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt d t.regs.rsp.toBitVec)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hX : Store.Ext x.p.st st') (hok' : StoreImgOK2 st' img') (hdec : decs κ st' s.regs.rax.toBitVec.toNat = true)
    (hk : ∀ k, K k → x.i < κ.mlim → Covers tb (mask { x.ids with tab := tb } x.i k) (NamesOf st' s.regs.rax.toBitVec.toNat)) (hvok' : V.ok st' img' vi')
    (hva' : V.acc t.regs.r14.toBitVec vi') (hgr : Grow2 x.img img')
    (hstep : (rens κ x.m).free x.i = true → nextId (vals κ x.p) (rens κ x.m).next = .ok () →
      ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', ren κ x.m x.i) ∧ entry x.p j r' = .ok (push κ x.p st' s.regs.rax.toBitVec.toNat))
    (hP : ∀ m, M m → ∃ k, K k ∧ m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCellsK t.regs.r14.toBitVec { x.ids with tab := tb } x.g k ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi') ∗ F)) :
    wpS P (Q T) (fun a s' => Runs a s' T) s M := by
  intro m hm
  obtain ⟨k, hKk, hm⟩ := hP m hm
  replace hk := hk k hKk
  have hmap : κ.map { x.ids with tab := tb } = κ.map x.ids := by cases κ <;> rfl
  have hcnt : κ.cnt { x.ids with tab := tb } = κ.cnt x.ids := by cases κ <;> rfl
  rw [← hmap] at h0
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hw, hne⟩ := decs_word κ hok' hdec
  have hlen : x.ids.cap ≤ (κ.map { x.ids with tab := tb }).cells.length := by cases κ <;> first | exact hG.nm.len | exact hG.lv.len | exact hG.ex.len
  have hn : κ.cnt { x.ids with tab := tb } ≤ x.ids.cap := by cases κ <;> first | exact hG.nm.le | exact hG.lv.le | exact hG.ex.le
  have hfr : (rens κ x.m).free x.i = true ∧ nextId (vals κ x.p) (rens κ x.m).next = .ok () := by
    cases κ with
    | name => exact let h := hG.nm.bind hG.cap hi h0 hne; ⟨h.1, h.2.1⟩
    | level => exact let h := hG.lv.bind hG.cap hi h0 hne; ⟨h.1, h.2.1⟩
    | expr => exact let h := hG.ex.bind hG.cap hi h0 hne; ⟨h.1, h.2.1⟩
  have hG' := hG.bindK κ hX hok' (v := BitVec.setWidth 32 s.regs.rax.toBitVec) (by rw [hw]; exact hdec) hne hi h0 (by rw [hw]; exact hk)
  rw [hw] at hG'
  have hia' : IdAcc (κ.bind { x.ids with tab := tb } x.i (BitVec.setWidth 32 s.regs.rax.toBitVec) (up x.i (κ.cnt { x.ids with tab := tb })) (mask { x.ids with tab := tb } x.i k)) := by
    cases κ <;> exact hia
  have hik : ConLecheX86.Prove.Twin.IdKeep x.ids (κ.bind { x.ids with tab := tb } x.i (BitVec.setWidth 32 s.regs.rax.toBitVec) (up x.i (κ.cnt { x.ids with tab := tb }))
      (mask { x.ids with tab := tb } x.i k)) := by cases κ <;> exact ⟨rfl, rfl, rfl, rfl, hle, rfl⟩
  have hvp : V.ok (push κ x.p st' s.regs.rax.toBitVec.toNat).st img' vi' := by cases κ <;> exact hvok'
  rw [← hsp, ← h14] at hm
  refine tail_bind hend (ids := { x.ids with tab := tb }) hcx hi hlen hG.cap hn ⟨hG.masks.xlen, hG.masks.lim⟩ hG.masks.llen (by rw [h14]; exact hsa.state) (by exact hia) (by rw [h14]; exact hna) (by rw [hsp]; exact hal) hdf
    (by
      rw [hsp]
      have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) = BitVec.ofNat 64 d := by
        generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      exact ⟨hstk.1.within (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]; lia), hstk.2.within (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]; lia)⟩) (fun st hb hm' => ?_) m hm
  · refine hT _ (Or.inl ⟨rfl, ⟨hb.rsp.trans (by rw [hsp]; rfl), hb.df, ?_, ?_⟩, ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hb.kept, trivial⟩)
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb.saved
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · apply sysv_ret_mem (Nat.le_of_lt hd)
      rw [hsp, h14] at hm'
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) (show _ ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗
          GCells t.regs.r14.toBitVec (κ.bind { x.ids with tab := tb } x.i (BitVec.setWidth 32 s.regs.rax.toBitVec) (up x.i (κ.cnt { x.ids with tab := tb }))
            (mask { x.ids with tab := tb } x.i k)) (x.g || decide (x.i ≠ κ.cnt { x.ids with tab := tb })))) ∗ F) by xsep hm')
      exact Entails.sepExists_right _ (Entails.sepExists_right _ (Entails.sepExists_right _ (Entails.sepExists_right _ (Entails.sepExists_right _ (Entails.sepExists_right _
        (SepProp.pure_intro ⟨hstep hfr.1 hfr.2, hG', hvp, hgr, StoreAcc2.of_grow hsa hgr, hva', hia', hik, (hstep hfr.1 hfr.2).elim fun _ h => h.elim fun _ h => hcnt ▸ markOK_of h.1 x.ids x.g⟩))))))

theorem tail_end {κ : Kind} {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Q mask) {V : Tables2} {R : Type} {mk : Nat → R → ConLeche.Frontend.LineRec} {entry : PState → Nat → R → Except Exit PState}
    {regs : R → MachineData → Prop} {d : Nat} (hd : d < 2 ^ 64) {x : GArgs V R} {F : SepProp} {ra : Int64} {t s : MachineData} {M : Mem 64 → Prop} {T : MachineState → Prop}
    (hT : ∀ st, (applyG V mk entry regs).Outcome d x F ra t st → T st)
    (hG : GapOK x.p x.m x.img x.ids x.g) (hcx : s.regs.rcx.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : (κ.map x.ids).cells.getD x.i 0#32 = 0#32)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec) (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt d t.regs.rsp.toBitVec) (k : BitVec 32)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hX : Store.Ext x.p.st st') (hok' : StoreImgOK2 st' img') (hdec : decs κ st' s.regs.rax.toBitVec.toNat = true)
    (hk : x.i < κ.mlim → Covers x.ids.tab (mask x.ids x.i k) (NamesOf st' s.regs.rax.toBitVec.toNat))
    (hvok' : V.ok st' img' vi')
    (hva' : V.acc t.regs.r14.toBitVec vi') (hgr : Grow2 x.img img')
    (hstep : (rens κ x.m).free x.i = true → nextId (vals κ x.p) (rens κ x.m).next = .ok () →
      ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', ren κ x.m x.i) ∧ entry x.p j r' = .ok (push κ x.p st' s.regs.rax.toBitVec.toNat))
    (hP : ∀ m, M m → m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCellsK t.regs.r14.toBitVec x.ids x.g k ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi') ∗ F)) :
    wpS P (Q T) (fun a s' => Runs a s' T) s M :=
  tail_endK hend hd (tb := x.ids.tab) (K := (· = k)) hT hG (.refl _) hcx hi h0 hsa hia hna hsp hsaved hdf hkept hal hstk hX hok' hdec (fun _ e => e ▸ hk) hvok' hva' hgr hstep fun m hm => ⟨k, rfl, hP m hm⟩

theorem tail_endA {κ : Kind} {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Q mask) {V : Tables2} {R : Type} {mk : Nat → R → ConLeche.Frontend.LineRec} {entry : PState → Nat → R → Except Exit PState}
    {regs : R → MachineData → Prop} {d : Nat} (hd : d < 2 ^ 64) {x : GArgs V R} {F : SepProp} {ra : Int64} {t s : MachineData} {M : Mem 64 → Prop} {T : MachineState → Prop}
    (hT : ∀ st, (applyG V mk entry regs).Outcome d x F ra t st → T st)
    (hG : GapOK x.p x.m x.img x.ids x.g) (hcx : s.regs.rcx.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : (κ.map x.ids).cells.getD x.i 0#32 = 0#32)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec) (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt d t.regs.rsp.toBitVec)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hX : Store.Ext x.p.st st') (hok' : StoreImgOK2 st' img') (hdec : decs κ st' s.regs.rax.toBitVec.toNat = true)
    (hk : ∀ k, Covers x.ids.tab k (NamesOf st' s.regs.rax.toBitVec.toNat))
    (hvok' : V.ok st' img' vi')
    (hva' : V.acc t.regs.r14.toBitVec vi') (hgr : Grow2 x.img img')
    (hstep : (rens κ x.m).free x.i = true → nextId (vals κ x.p) (rens κ x.m).next = .ok () →
      ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', ren κ x.m x.i) ∧ entry x.p j r' = .ok (push κ x.p st' s.regs.rax.toBitVec.toNat))
    (hP : ∀ m, M m → m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCells t.regs.r14.toBitVec x.ids x.g ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi') ∗ F)) :
    wpS P (Q T) (fun a s' => Runs a s' T) s M :=
  tail_endK hend hd (tb := x.ids.tab) (K := fun _ => True) hT hG (.refl _) hcx hi h0 hsa hia hna hsp hsaved hdf hkept hal hstk hX hok' hdec (fun _ _ _ => hk _) hvok' hva' hgr hstep
    fun m hm => let ⟨k, h⟩ := GCells.showK (hP m hm); ⟨k, trivial, h⟩

/-- The memory shows a word of which something is known. -/
theorem wpS_known {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : Mem 64 → Prop} {K : BitVec 32 → Prop} {B : BitVec 32 → SepProp}
    (hM : ∀ m, M m → ∃ k, K k ∧ m ⊨ B k) (h : ∀ k, K k → wpS p Q E s (Satisfies (B k))) : wpS p Q E s M := fun m hm => let ⟨k, hk, h'⟩ := hM m hm; h k hk m h'

/-- **An applier behind its maker's return**: the general form (`tb`, `K` as in `tail_endK`), for a maker's contract without cells of its own (`mkVC2` over `emp`), called at `s0` with the id pushed: `popq %rcx` and the common end. `hmk`: what the
maker's step gives. `hF`: what lay beside the call. -/
theorem maker_backK {κ : Kind} {P : Program} {Qf : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Qf mask) {V : Tables2} {R : Type} {mk : Nat → R → ConLeche.Frontend.LineRec} {entry : PState → Nat → R → Except Exit PState}
    {regs : R → MachineData → Prop} {dg : Nat} (hdg : dg + 16 < 2 ^ 64) {x : GArgs V R} {F F' : SepProp} {ra : Int64} {t s0 s' : MachineData} {tb : NTab} {K : BitVec 32 → Prop} {T : MachineState → Prop}
    (hT : ∀ st, (applyG V mk entry regs).Outcome (dg + 16) x F ra t st → T st) {need : Store → StoreImg2 → MachineData → Prop} {f : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    (hG : GapOK x.p x.m x.img { x.ids with tab := tb } x.g) (hle : x.ids.tab.Le tb) (hdi : t.regs.rdi.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : (κ.map x.ids).cells.getD x.i 0#32 = 0#32)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt (dg + 16) t.regs.rsp.toBitVec)
    (hsp : s0.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hkept : Kept t (afterCall s0 s'))
    (hmk : ∀ h st', f x.p.st (callEntry s0 0).noMem = some (h, st') → Store.Ext x.p.st st' ∧ decs κ st' h = true ∧
      (∀ k, K k → x.i < κ.mlim → Covers tb (mask { x.ids with tab := tb } x.i k) (NamesOf st' h)) ∧ ((rens κ x.m).free x.i = true → nextId (vals κ x.p) (rens κ x.m).next = .ok () →
      ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', ren κ x.m x.i) ∧ entry x.p j r' = .ok (push κ x.p st' h)))
    (hF : ∀ (m : Mem 64) (A : SepProp), m ⊨ A ∗ F' → ∃ k, K k ∧ m ⊨ A ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      GCellsK t.regs.r14.toBitVec { x.ids with tab := tb } x.g k ∗ F)) :
    wpS (⸨prog| popq %rcx⸩ ++ P) (Qf T) (fun a s' => Runs a s' T) (afterCall s0 s')
      (Satisfies (memRegion (s0.regs.get64 .rsp - 8) 8 ∗ memRegion (s0.regs.get64 .rsp - 8 - BitVec.ofNat 64 dg) dg ∗
        (mkVC2 V need f fw).post ⟨x.p.st, x.img, x.vi⟩ (callEntry s0 0).noMem (afterCall s0 s').noMem ∗ F')) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hrP : RdOK (t.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr (StackAt.pad hstk hdg)
  refine wpS_open3 (fun st' img' vi' hφ => ?_)
  obtain ⟨hm1, hok', hvok', hva', hgr, -⟩ := hφ
  obtain ⟨hX, hdec, hcov, hstep⟩ := hmk _ _ hm1
  have hsp' : s0.regs.rsp = ⟨t.regs.rsp.toBitVec - 8#64⟩ := by rw [← hsp]
  simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, hsp', h14, h15] at hva' hdec hcov hstep ⊢
  refine wpS_known (K := K) (B := fun k => (memRegion (t.regs.rsp.toBitVec - 8#64 - 8) 8 ∗ memRegion (t.regs.rsp.toBitVec - 8#64 - 8 - BitVec.ofNat 64 dg) dg ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ emp)) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
        (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCellsK t.regs.r14.toBitVec { x.ids with tab := tb } x.g k ∗ F))
    (fun m hm => hF m _ (Satisfies.mono (by simp only [sepConj_assoc]; exact fun _ h => h) hm)) (fun k hKk => ?_)
  show wpS (_ :: P) _ _ _ _
  xstep 1
  refine tail_endK hend hdg (tb := tb) (K := K) hT hG hle (by exact hdi) hi h0 hsa hia hna ?_ (by exact ⟨hbx, hbp, h12, h13, rfl, rfl⟩) (by rfl) (by exact hkept) hal hstk hX hok' (by exact hdec)
    (by exact hcov) hvok' hva' hgr (by exact hstep) (fun m hm => ⟨k, hKk, ?_⟩)
  · rfl
  · rw [grant_pad_call _ _ hdg]
    replace hm := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
    xsep hm

theorem maker_backT {κ : Kind} {P : Program} {Qf : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Qf mask) {V : Tables2} {R : Type} {mk : Nat → R → ConLeche.Frontend.LineRec} {entry : PState → Nat → R → Except Exit PState}
    {regs : R → MachineData → Prop} {dg : Nat} {k : BitVec 32} (hdg : dg + 16 < 2 ^ 64) {x : GArgs V R} {F F' : SepProp} {ra : Int64} {t s0 s' : MachineData} {tb : NTab} {T : MachineState → Prop}
    (hT : ∀ st, (applyG V mk entry regs).Outcome (dg + 16) x F ra t st → T st) {need : Store → StoreImg2 → MachineData → Prop} {f : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    (hG : GapOK x.p x.m x.img { x.ids with tab := tb } x.g) (hle : x.ids.tab.Le tb) (hdi : t.regs.rdi.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : (κ.map x.ids).cells.getD x.i 0#32 = 0#32)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt (dg + 16) t.regs.rsp.toBitVec)
    (hsp : s0.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hkept : Kept t (afterCall s0 s'))
    (hmk : ∀ h st', f x.p.st (callEntry s0 0).noMem = some (h, st') → Store.Ext x.p.st st' ∧ decs κ st' h = true ∧
      (x.i < κ.mlim → Covers tb (mask { x.ids with tab := tb } x.i k) (NamesOf st' h)) ∧ ((rens κ x.m).free x.i = true → nextId (vals κ x.p) (rens κ x.m).next = .ok () →
      ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', ren κ x.m x.i) ∧ entry x.p j r' = .ok (push κ x.p st' h)))
    (hF : Entails F' (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCellsK t.regs.r14.toBitVec { x.ids with tab := tb } x.g k ∗ F)) :
    wpS (⸨prog| popq %rcx⸩ ++ P) (Qf T) (fun a s' => Runs a s' T) (afterCall s0 s')
      (Satisfies (memRegion (s0.regs.get64 .rsp - 8) 8 ∗ memRegion (s0.regs.get64 .rsp - 8 - BitVec.ofNat 64 dg) dg ∗
        (mkVC2 V need f fw).post ⟨x.p.st, x.img, x.vi⟩ (callEntry s0 0).noMem (afterCall s0 s').noMem ∗ F')) :=
  maker_backK hend hdg (tb := tb) (K := (· = k)) hT hG hle hdi hi h0 hsa hia hna hal hstk hsp hsaved hkept
    (fun h st' e => let ⟨a, b, c, d⟩ := hmk h st' e; ⟨a, b, fun _ e => e ▸ c, d⟩) fun _ _ hm => ⟨k, rfl, Satisfies.mono (sepConj_mono_right hF) hm⟩

theorem maker_back {κ : Kind} {P : Program} {Qf : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Qf mask) {V : Tables2} {R : Type} {mk : Nat → R → ConLeche.Frontend.LineRec} {entry : PState → Nat → R → Except Exit PState}
    {regs : R → MachineData → Prop} {dg : Nat} {k : BitVec 32} (hdg : dg + 16 < 2 ^ 64) {x : GArgs V R} {F F' : SepProp} {ra : Int64} {t s0 s' : MachineData} {T : MachineState → Prop}
    (hT : ∀ st, (applyG V mk entry regs).Outcome (dg + 16) x F ra t st → T st) {need : Store → StoreImg2 → MachineData → Prop} {f : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    (hG : GapOK x.p x.m x.img x.ids x.g) (hdi : t.regs.rdi.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : (κ.map x.ids).cells.getD x.i 0#32 = 0#32)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt (dg + 16) t.regs.rsp.toBitVec)
    (hsp : s0.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hkept : Kept t (afterCall s0 s'))
    (hmk : ∀ h st', f x.p.st (callEntry s0 0).noMem = some (h, st') → Store.Ext x.p.st st' ∧ decs κ st' h = true ∧
      (x.i < κ.mlim → Covers x.ids.tab (mask x.ids x.i k) (NamesOf st' h)) ∧ ((rens κ x.m).free x.i = true → nextId (vals κ x.p) (rens κ x.m).next = .ok () →
      ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', ren κ x.m x.i) ∧ entry x.p j r' = .ok (push κ x.p st' h)))
    (hF : Entails F' (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCellsK t.regs.r14.toBitVec x.ids x.g k ∗ F)) :
    wpS (⸨prog| popq %rcx⸩ ++ P) (Qf T) (fun a s' => Runs a s' T) (afterCall s0 s')
      (Satisfies (memRegion (s0.regs.get64 .rsp - 8) 8 ∗ memRegion (s0.regs.get64 .rsp - 8 - BitVec.ofNat 64 dg) dg ∗
        (mkVC2 V need f fw).post ⟨x.p.st, x.img, x.vi⟩ (callEntry s0 0).noMem (afterCall s0 s').noMem ∗ F')) :=
  maker_backT hend hdg (tb := x.ids.tab) hT hG (.refl _) hdi hi h0 hsa hia hna hal hstk hsp hsaved hkept hmk hF

theorem maker_backA {κ : Kind} {P : Program} {Qf : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK κ P Qf mask) {V : Tables2} {R : Type} {mk : Nat → R → ConLeche.Frontend.LineRec} {entry : PState → Nat → R → Except Exit PState}
    {regs : R → MachineData → Prop} {dg : Nat} (hdg : dg + 16 < 2 ^ 64) {x : GArgs V R} {F F' : SepProp} {ra : Int64} {t s0 s' : MachineData} {T : MachineState → Prop}
    (hT : ∀ st, (applyG V mk entry regs).Outcome (dg + 16) x F ra t st → T st) {need : Store → StoreImg2 → MachineData → Prop} {f : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    (hG : GapOK x.p x.m x.img x.ids x.g) (hdi : t.regs.rdi.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : (κ.map x.ids).cells.getD x.i 0#32 = 0#32)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt (dg + 16) t.regs.rsp.toBitVec)
    (hsp : s0.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hkept : Kept t (afterCall s0 s'))
    (hmk : ∀ h st', f x.p.st (callEntry s0 0).noMem = some (h, st') → Store.Ext x.p.st st' ∧ decs κ st' h = true ∧
      (∀ k, Covers x.ids.tab k (NamesOf st' h)) ∧ ((rens κ x.m).free x.i = true → nextId (vals κ x.p) (rens κ x.m).next = .ok () →
      ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', ren κ x.m x.i) ∧ entry x.p j r' = .ok (push κ x.p st' h)))
    (hF : Entails F' (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCells t.regs.r14.toBitVec x.ids x.g ∗ F)) :
    wpS (⸨prog| popq %rcx⸩ ++ P) (Qf T) (fun a s' => Runs a s' T) (afterCall s0 s')
      (Satisfies (memRegion (s0.regs.get64 .rsp - 8) 8 ∗ memRegion (s0.regs.get64 .rsp - 8 - BitVec.ofNat 64 dg) dg ∗
        (mkVC2 V need f fw).post ⟨x.p.st, x.img, x.vi⟩ (callEntry s0 0).noMem (afterCall s0 s').noMem ∗ F')) :=
  maker_backK hend hdg (tb := x.ids.tab) (K := fun _ => True) hT hG (.refl _) hdi hi h0 hsa hia hna hal hstk hsp hsaved hkept
    (fun h st' e => let ⟨a, b, c, d⟩ := hmk h st' e; ⟨a, b, fun _ _ _ => c _, d⟩) fun m A hm => by
      have hm := Satisfies.mono (sepConj_mono_right hF) hm
      obtain ⟨k, h⟩ := GCells.showK (A := A ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) (Satisfies.mono (by xent) hm)
      exact ⟨k, trivial, Satisfies.mono (by xent) h⟩

end ConLecheX86.F2.Prove.F1.Gap
