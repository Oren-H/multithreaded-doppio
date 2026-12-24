import ConLecheX86.F2.Prove.F7.Mask.WalkCuts
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.Binders

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

/-! ## The area -/

/-- **The address `e` is byte `c` of the area's word `j`.** -/
structure AtW (A e : BitVec 64) (j c : Nat) : Prop where
  eq : e = A + BitVec.ofNat 64 (8 * j + c)
  lt : j < 2048
  c8 : c < 8

section
variable {P F : SepProp} {A ea e : BitVec 64} {ws : List (BitVec 64)} {j c n : Nat}

theorem AtW.split (h : AtW A e j c) : e = A + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 c := by
  rw [h.eq, BitVec.add_assoc, BitVec.ofNat_add]

theorem rdA (hk : ea = e) (ha : AtW A e j 0) (h : P ⊢ (A ↦₆₄* ws) ∗ F) (hb : j < ws.length) : X86WP.MemRd (Satisfies P) ea .W64 (ws.getD j 0#64) := by
  have := MemRd.of_words64_word (o := 0) (w := .W64) h (by decide) hb
  rw [hk, ha.split]
  simpa using this

theorem rdAhi (hk : ea = e) (ha : AtW A e j 4) (h : P ⊢ (A ↦₆₄* ws) ∗ F) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD j 0#64 >>> 32)) := by
  rw [hk, ha.split]
  exact MemRd.of_words64_word (o := 4) (w := .W32) h (by decide) hb

theorem rdAlo (hk : ea = e) (ha : AtW A e j 0) (h : P ⊢ (A ↦₆₄* ws) ∗ F) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD j 0#64)) := by
  have := MemRd.of_words64_word (o := 0) (w := .W32) h (by decide) hb
  rw [hk, ha.split]
  simpa using this

theorem wrA {v : BitVec 64} (hk : ea = e) (ha : AtW A e j 0) (h : P ⊢ (A ↦₆₄* ws) ∗ F) (hb : j < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies ((A ↦₆₄* ws.set j v) ∗ F)) := by
  have := MemWr.of_words64_word64 (v := v) h hb
  rw [hk, ha.split]
  simpa using this

theorem AtW.within (h : AtW A e j c) (hn : c + n ≤ 8) : (e - A).toNat + n ≤ 16384 := by
  have h1 := h.lt
  have h2 : e - A = BitVec.ofNat 64 (8 * j + c) := by rw [h.eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [h2, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * j + c) (2 ^ 64)
  lia

variable [XHost]

/-- A load in the area is allowed. -/
theorem AtW.rd (h : AtW A e j c) (hw : RdOK A 16384) (hn : c + n ≤ 8) : RdOK e n := hw.within (h.within hn)

/-- A store in the area is allowed. -/
theorem AtW.wr (h : AtW A e j c) (hw : WrOK A 16384) (hn : c + n ≤ 8) : WrOK e n := hw.within (h.within hn)

end

theorem getD_set_ne {ws : List (BitVec 64)} {i j : Nat} (v : BitVec 64) (h : i ≠ j) : (ws.set i v).getD j 0#64 = ws.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

theorem getD_set_self {ws : List (BitVec 64)} {i : Nat} (v : BitVec 64) (h : i < ws.length) : (ws.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

/-! ## The halves of a value's word -/

/-- The numbers below 16, one by one. -/
theorem lt16 {P : Nat → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10 ∧ P 11 ∧ P 12 ∧ P 13 ∧ P 14 ∧ P 15) (j : Nat) (hj : j < 16) : P j := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  rcases (by lia : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem holeW_lo (j : Nat) (hj : j < 16) : BitVec.setWidth 32 (holeW j) = 0#32 := by
  refine lt16 (P := fun j => BitVec.setWidth 32 (holeW j) = 0#32) ?_ j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem holeW_bit (j : Nat) (hj : j < 16) : (holeW j).getLsbD 63 = true := by
  refine lt16 (P := fun j => (holeW j).getLsbD 63 = true) ?_ j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The mark of an open value, as a number: at bit 63 of the word, at bit 31 of its high half. -/
theorem mark (o : Bool) : (o = false ∧ (if o then 2 ^ 63 else 0 : Nat) = 0 ∧ (if o then 2 ^ 31 else 0 : Nat) = 0) ∨
    (o = true ∧ (if o then 2 ^ 63 else 0 : Nat) = 2 ^ 63 ∧ (if o then 2 ^ 31 else 0 : Nat) = 2 ^ 31) := by
  cases o
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

theorem cloW_toNat {t top : Nat} {o : Bool} (ht : t < 2 ^ 32) (hp : top < 2048) : (cloW t top o).toNat = t + 8 * top * 2 ^ 32 + if o then 2 ^ 63 else 0 := by
  rw [cloW, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  rcases mark o with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> omega

theorem cloW_lo {t top : Nat} {o : Bool} (ht : t < 2 ^ 32) (hp : top < 2048) : (BitVec.setWidth 32 (cloW t top o)).toNat = t := by
  rw [BitVec.toNat_setWidth, cloW_toNat ht hp]
  rcases mark o with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> lia

theorem cloW_hi {t top : Nat} {o : Bool} (ht : t < 2 ^ 32) (hp : top < 2048) : (cloW t top o >>> 32).toNat = 8 * top + if o then 2 ^ 31 else 0 := by
  rw [BitVec.toNat_ushiftRight, cloW_toNat ht hp, Nat.shiftRight_eq_div_pow]
  rcases mark o with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h, h'] <;> lia

theorem cloW_bit {t top : Nat} {o : Bool} (ht : t < 2 ^ 32) (hp : top < 2048) : (cloW t top o).getLsbD 63 = o := by
  rw [BitVec.getLsbD, cloW_toNat ht hp, Nat.testBit_eq_decide_div_mod_eq]
  rcases mark o with ⟨e, h, -⟩ | ⟨e, h, -⟩ <;> rw [h, e]
  · exact decide_eq_false (by lia)
  · exact decide_eq_true (by lia)

/-- `shrq $32; andl $2147483647`: the end of the environment that a value names, from the area. -/
theorem cloW_env {t top : Nat} {o : Bool} (ht : t < 2 ^ 32) (hp : top < 2048) :
    (BitVec.setWidth 32 (cloW t top o >>> 32) &&& 2147483647#32).toNat = 8 * top := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, cloW_hi ht hp, show (2147483647#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rcases mark o with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> lia

section
variable {M : Nat} {st st' : Store} {ws : List (BitVec 64)} {p : Nat} {x : BitVec 64} {v : MV}

/-- The open bit of a value's word. -/
theorem VRep.bit (h : VRep M st ws p x v) (hM : M ≤ 16) (hp : p < 2048) (hwf : ∀ t, LiveE st t → t < 2 ^ 32) : x.getLsbD 63 = v.isOpen := by
  cases h with
  | hole hj => exact holeW_bit _ (by lia)
  | node hl hr => exact cloW_bit (hwf _ hl) (by lia)
  | clo hl hr h5 hq hV => exact cloW_bit (hwf _ hl) (by lia)

/-- The low half of a value's word: 0 for an open argument, else the node. -/
def loOf : MV → Nat
  | .hole _ => 0
  | .clo t _ _ => t

theorem VRep.lo (h : VRep M st ws p x v) (hM : M ≤ 16) (hp : p < 2048) (hwf : ∀ t, LiveE st t → t < 2 ^ 32) : (BitVec.setWidth 32 x).toNat = loOf v := by
  cases h with
  | hole hj => rw [holeW_lo _ (by lia)]; rfl
  | node hl hr => exact cloW_lo (hwf _ hl) (by lia)
  | clo hl hr h5 hq hV => exact cloW_lo (hwf _ hl) (by lia)

/-- **A value that is a node**: what stands in its word, and its environment. -/
theorem VRep.clo_inv {t : Handle} {V : List MV} {o : Bool} (h : VRep M st ws p x (.clo t V o)) :
    LiveE st t ∧ st.lbr t ≤ V.length ∧ ∃ top, x = cloW t top o ∧ top ≤ p ∧ ((V = [] ∧ top = 0 ∧ o = false) ∨ ERep M st ws top V) := by
  cases h with
  | node hl hr => exact ⟨hl, by lia, 0, rfl, Nat.zero_le _, .inl ⟨rfl, rfl, rfl⟩⟩
  | clo hl hr h5 hq hV => exact ⟨hl, hr, _, rfl, hq, .inr ⟨h5, hV⟩⟩

theorem VRep.hole_inv {j : Nat} (h : VRep M st ws p x (.hole j)) : j < M ∧ x = holeW j := by
  cases h with
  | hole hj => exact ⟨hj, rfl⟩

/-- **The environment's value `i`** at the address below its end: the word `top - 1 - i`. -/
theorem EnvR.get {A a : BitVec 64} {nx : Nat} {E : List MV} (h : EnvR M st ws A a nx E) {i : Nat} (hi : i < E.length) (hn : nx ≤ maskEnvCap) :
    ∃ top, a = A + BitVec.ofNat 64 (8 * top) ∧ top ≤ 5 + nx ∧ 5 + E.length ≤ top ∧ top ≤ 1792 ∧ VRep M st ws (top - 1 - i) (ws.getD (top - 1 - i) 0#64) E[i] := by
  rcases h with rfl | ⟨top, ha, ht, h5, hV⟩
  · exact absurd hi (Nat.not_lt_zero _)
  · refine ⟨top, ha, ht, h5, ?_, hV i hi⟩
    have : maskEnvCap = 1787 := rfl
    lia

/-- The address of the environment's value `i`, `8 * i + 8` bytes below its end. -/
theorem env_at {A a : BitVec 64} {top i : Nat} (ha : a = A + BitVec.ofNat 64 (8 * top)) (hi : i < top) (ht : top ≤ 1792) :
    AtW A (a - BitVec.ofNat 64 (8 * i + 8)) (top - 1 - i) 0 ∧ AtW A (a - BitVec.ofNat 64 (8 * i + 4)) (top - 1 - i) 4 := by
  subst ha
  refine ⟨⟨?_, by lia, by decide⟩, ⟨?_, by lia, by decide⟩⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

end

/-- The open bit of one value more. -/
theorem anyOpen_take_succ {E : List MV} {j : Nat} (h : j < E.length) : anyOpen (E.take (j + 1)) = (anyOpen (E.take j) || E[j].isOpen) := by
  unfold anyOpen
  rw [List.take_succ_eq_append_getElem h, List.any_append]
  simp

/-- `orl` of a value's high half: the open bit of the register. -/
theorem openBit_or (r w : BitVec 64) : openBit (BitVec.setWidth 64 (BitVec.setWidth 32 r ||| BitVec.setWidth 32 (w >>> 32))) = (openBit r || w.getLsbD 63) := by
  unfold openBit
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]

/-- `testl %eax, %eax; jns`: the open bit. -/
theorem openBit_msb (r : BitVec 64) : (BitVec.setWidth 32 r).msb = openBit r := by
  unfold openBit
  rw [BitVec.msb_eq_getLsbD_last]
  simp [BitVec.getLsbD_setWidth]

/-! ## A store that has grown -/

theorem LKeep.of_ext {st st' : Store} (h : st.Ext st') : LKeep st st' := by
  intro t hl
  refine ⟨hl.ext h, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨ent, he, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hv)
  exact ConLecheX86.F2.Prove.Walk.lbr_ext h he

section
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w : MW} {h : Handle} {E L : List MV} {p : MF}

theorem WalkS.keep (H : WalkS x lv g w) {σ' : RState} {xi' : KImg V} {φ' : Nat} : WalkS x lv { g with σ := σ', xi := xi', φ := φ' } w := ⟨H.area, H.nx, H.kept⟩

theorem ArgS.regs {s s' : MachineData} (H : ArgS x lv g w L p s) (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : ArgS x lv g w L p s' :=
  ⟨H.toWalkS, by rw [h13]; exact H.r13, H.args, H.place⟩

theorem ArgS.keep {s s' : MachineData} (H : ArgS x lv g w L p s) {σ' : RState} {xi' : KImg V} {φ' : Nat} (hX : g.σ.store.Ext σ'.store)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : ArgS x lv { g with σ := σ', xi := xi', φ := φ' } w L p s' :=
  ⟨H.toWalkS.keep, by rw [h13]; exact H.r13, ⟨H.args.1, fun i hi => (H.args.2 i hi).keep (LKeep.of_ext hX) fun _ _ _ => rfl⟩, H.place⟩

theorem HeadS.regs {s s' : MachineData} (H : HeadS x lv g w h E L p s) (hb : s'.regs.rbx = s.regs.rbx := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : HeadS x lv g w h E L p s' :=
  ⟨H.toArgS.regs h13, by rw [hb]; exact H.rbx, H.live, H.lbr, by rw [h12]; exact H.env⟩

theorem HeadS.keep {s s' : MachineData} (H : HeadS x lv g w h E L p s) {σ' : RState} {xi' : KImg V} {φ' : Nat} (hX : g.σ.store.Ext σ'.store)
    (hb : s'.regs.rbx = s.regs.rbx := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl) (h13 : s'.regs.r13 = s.regs.r13 := by rfl) :
    HeadS x lv { g with σ := σ', xi := xi', φ := φ' } w h E L p s' :=
  ⟨H.toArgS.keep hX h13, by rw [hb]; exact H.rbx, H.live.ext hX, by rw [((LKeep.of_ext hX) _ H.live).2]; exact H.lbr,
    by rw [h12]; exact H.env.keep (LKeep.of_ext hX) (Nat.le_refl _) fun _ _ _ => rfl⟩

theorem BareS.regs {s s' : MachineData} (H : BareS x lv g w h L p s) (hb : s'.regs.rbx = s.regs.rbx := by rfl) (h13 : s'.regs.r13 = s.regs.r13 := by rfl) :
    BareS x lv g w h L p s' := ⟨H.toArgS.regs h13, by rw [hb]; exact H.rbx, H.live⟩

theorem BareS.keep {s s' : MachineData} (H : BareS x lv g w h L p s) {σ' : RState} {xi' : KImg V} {φ' : Nat} (hX : g.σ.store.Ext σ'.store)
    (hb : s'.regs.rbx = s.regs.rbx := by rfl) (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : BareS x lv { g with σ := σ', xi := xi', φ := φ' } w h L p s' :=
  ⟨H.toArgS.keep hX h13, by rw [hb]; exact H.rbx, H.live.ext hX⟩

theorem HeadS.bare {s : MachineData} (H : HeadS x lv g w h E L p s) : BareS x lv g w h L p s := ⟨H.toArgS, H.rbx, H.live⟩

/-- **The address of the argument that stands `i` words up in the frame.** -/
theorem frame_at (A : BitVec 64) {lv i : Nat} (hl : lv ≤ maskLevels) (hi : i < 32) : AtW A (frameP A lv + BitVec.ofNat 64 (8 * i)) (frameAt lv + i) 0 := by
  have : maskLevels = 7 := rfl
  refine ⟨?_, by unfold frameAt; lia, by decide⟩
  unfold frameP
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; lia

/-- What the frame's word at 32 of the area says. -/
theorem WalkS.frame (H : WalkS x lv g w) : g.ws.getD 4 0#64 = frameP x.a.A lv := H.area.frame

end

/-! ## The frame -/

section
variable [XHost] {V : KView} {np lv : Nat} {x : KArgs V WA} {t s : MachineData} {g : St V}

/-- **The frame over a change of other registers.** -/
theorem PreF.same (H : PreF V np lv x t g s) {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (hdf : s'.df = s.df := by rfl)
    (hbp : s'.regs.rbp = s.regs.rbp := by rfl) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl) : PreF V np lv x t g s' :=
  { H with
    rsp := by rw [hrsp]; exact H.rsp
    df := hdf.trans H.df
    kept := H.kept
    bp := hbp.trans H.bp
    e14 := h14.trans H.e14
    e15 := h15.trans H.e15
    r14 := by rw [h14]; exact H.r14
    r15 := by rw [h15]; exact H.r15
    rbp := by rw [hbp]; exact H.rbp
    al := by rw [hrsp]; exact H.al
    area := by rw [hrsp]; exact H.area
    frd := by rw [hrsp]; exact H.frd
    fwr := by rw [hrsp]; exact H.fwr
    need := by rw [hrsp]; exact H.need }

/-- **The frame over a store of the area.** -/
theorem PreF.store (H : PreF V np lv x t g s) {ws' : List (BitVec 64)} (hl : ws'.length = g.ws.length) : PreF V np lv x t { g with ws := ws' } s :=
  { H with len := hl.trans H.len }

/-- **The frame over a call.** -/
theorem PreF.step (H : PreF V np lv x t g s) {σ' : RState} {xi' : KImg V} {φ' : Nat} (hrep : KRep V x.fe xi' σ') (hG : KGeom V g.xi xi')
    (hX : g.σ.store.Ext σ'.store) (hφ : φ' ≤ g.φ) (hpk : KPadsKept g.σ.store σ'.store g.xi.img xi'.img) {s' : MachineData}
    (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (hdf : s'.df = s.df := by first | rfl | exact (PreF.df ‹_›).symm) (hbp : s'.regs.rbp = s.regs.rbp := by rfl) (h14 : s'.regs.r14 = s.regs.r14 := by rfl)
    (h15 : s'.regs.r15 = s.regs.r15 := by rfl) : PreF V np lv x t { g with σ := σ', xi := xi', φ := φ' } s' :=
  { H.same hrsp hdf hbp h14 h15 with
    fuel := Nat.le_trans hφ H.fuel
    fuelx := Nat.le_trans hφ H.fuelx
    rep := hrep
    geom := H.geom.trans hG
    ext := H.ext.trans hX
    pads := KPadsKept.trans H.ext hX H.pads hpk }

/-- The access facts at the frame's image. -/
theorem PreF.kacc (H : PreF V np lv x t g s) : KAcc V x.S x.B g.xi := H.acc.of_geom H.geom

/-- The arena is readable at `r15`. -/
theorem PreF.units (H : PreF V np lv x t g s) : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by
  rw [H.r15]; exact H.kacc.1.2.1

theorem PreF.lt32 (H : PreF V np lv x t g s) : ∀ h, LiveE g.σ.store h → h < 2 ^ 32 := fun _ hl => hl.lt32 H.rep.1.wf

/-- **The frame's memory with the arena's units in front**, for the loads of nodes. -/
theorem memF_split (R : SepProp) (ra : Int64) (b : BitVec 64) : MemF V x R ra t g b =
    ((((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (b ↦₆₄ t.regs.r13.toBitVec)) ∗
      (((X86WP.Heap.pointsToWords32 x.B g.xi.img.us ∗ ConLecheX86.F2.Prove.F7.Binders.KRest V x.S x.B g.xi) ∗ KnotWords x.S x.lim g.φ x.e ∗ (x.a.A ↦₆₄* g.ws) ∗
        memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)) := by
  rw [MemF, ConLecheX86.F2.Prove.F7.Binders.kc_split]

/-- **A callee's give-up is the walk's.** -/
theorem out_end {mdl : WM} {F : SepProp} {ra : Int64} {t' st : MachineData} {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) : (walkC V mdl np lv).Outcome 0 x F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- **The stack is enough for a callee off the walk** that takes `nc` bytes at most. -/
theorem PreF.callee (H : PreF V np lv x t g s) {nc : Nat} (hn : nc ≤ np) : x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat := by
  have h1 := H.need
  unfold walkNeed at h1
  lia

/-- **The stack is enough for the walk one head deeper.** -/
theorem PreF.deeper (H : PreF V np (lv + 1) x t g s) : x.lo.toNat + walkNeed np lv + 8 ≤ s.regs.rsp.toBitVec.toNat := by
  have h1 := H.need
  unfold walkNeed at h1 ⊢
  lia

end

end ConLecheX86.F2.Prove.F7.Mask
