import ConLecheX86.F2.Prove.Walk.LrDoorC
import ConLecheX86.F2.Prove.Walk.LrTopPin
import ConLecheX86.F2.Prove.Walk.LrDecl

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Lx (keyW)
open ConLecheX86.Hand.Kept.LrTab (IsKey Means valsOf findH_keep)

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (TopArgs TopPre TopMem topC topF PinP PinOK PinFix SideOK lvSide go LrArgs LSt LPre LAcc LPost LOK lrCellsW lrWC lrDC LPostD topF_stays Stays go_decl)
open ConLecheX86.F2.Prove.Walk.LrTopWays
open ConLecheX86.F2.Prove.Walk.LrTopKey (keyOf slotWords)
open ConLecheX86.F2.Prove.Walk.GoN (MemN)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells OldOK keyN oWn wnWords numW)

variable {fe : EnvV}

/-! ## The slot written -/

/-- The table after the eight stores into slot `q`. -/
def put8 (ws : List (BitVec 64)) (q : Nat) (kw c0 c1 c2 c3 c4 c5 r : BitVec 64) : List (BitVec 64) :=
  (((((((ws.set (8 * q + 0) kw).set (8 * q + 1) c5).set (8 * q + 2) c4).set (8 * q + 3) c3).set (8 * q + 5) c2).set (8 * q + 6) c1).set (8 * q + 7) c0).set
    (8 * q + 4) r

theorem put8_length (ws : List (BitVec 64)) (q : Nat) (kw c0 c1 c2 c3 c4 c5 r : BitVec 64) : (put8 ws q kw c0 c1 c2 c3 c4 c5 r).length = ws.length := by
  simp only [put8, List.length_set]

theorem getD_set_eq {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < l.length) : (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem getD_set_ne {l : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) : (l.set i v).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, List.getD_eq_getElem?_getD]

theorem put8_spec {ws : List (BitVec 64)} {q : Nat} (kw c0 c1 c2 c3 c4 c5 r : BitVec 64) (h : 8 * q + 8 ≤ ws.length) :
    slotWords (put8 ws q kw c0 c1 c2 c3 c4 c5 r) q = keyOf kw [c0, c1, c2, c3, c4, c5] ∧ (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q) 0 = kw ∧
      (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 4) 0 = r ∧
      ∀ n, (n < 8 * q ∨ 8 * q + 8 ≤ n) → (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD n 0 = ws.getD n 0 := by
  have g : ∀ j, j < 8 → (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + j) 0 = [kw, c5, c4, c3, r, c2, c1, c0].getD j 0 := by
    intro j hj
    unfold put8
    match j, hj with
    | 0, _ => iterate 7 rw [getD_set_ne (by lia)]
              rw [getD_set_eq (by lia)]; rfl
    | 1, _ => iterate 6 rw [getD_set_ne (by lia)]
              rw [getD_set_eq (by simp only [List.length_set]; lia)]; rfl
    | 2, _ => iterate 5 rw [getD_set_ne (by lia)]
              rw [getD_set_eq (by simp only [List.length_set]; lia)]; rfl
    | 3, _ => iterate 4 rw [getD_set_ne (by lia)]
              rw [getD_set_eq (by simp only [List.length_set]; lia)]; rfl
    | 4, _ => rw [getD_set_eq (by simp only [List.length_set]; lia)]; rfl
    | 5, _ => iterate 3 rw [getD_set_ne (by lia)]
              rw [getD_set_eq (by simp only [List.length_set]; lia)]; rfl
    | 6, _ => iterate 2 rw [getD_set_ne (by lia)]
              rw [getD_set_eq (by simp only [List.length_set]; lia)]; rfl
    | 7, _ => rw [getD_set_ne (by lia), getD_set_eq (by simp only [List.length_set]; lia)]; rfl
  refine ⟨?_, g 0 (by decide), g 4 (by decide), fun n hn => ?_⟩
  · show [(put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 0) 0, (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 1) 0,
      (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 2) 0, (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 3) 0,
      (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 5) 0, (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 6) 0,
      (put8 ws q kw c0 c1 c2 c3 c4 c5 r).getD (8 * q + 7) 0] = _
    rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide)]
    rfl
  · unfold put8
    iterate 8 rw [getD_set_ne (by lia)]

/-- The key word has the entry's bit. -/
theorem kw_bit {kw : BitVec 64} {k e : Nat} (h : kw.toNat = (k + 2 ^ 23) * 2 ^ 32 + e) (hk : k ≤ 11) (he : e < 2 ^ 32) :
    ConLecheX86.F2.Prove.Kept.MemoTable.lrBit kw = true := by
  unfold ConLecheX86.F2.Prove.Kept.MemoTable.lrBit
  rw [h]
  apply decide_eq_true
  lia

/-- A store of one word of a list of words. -/
theorem wr64 {F : SepProp} {B ea v : BitVec 64} {ws : List (BitVec 64)} {i : Nat} (he : (ea - B).toNat = 8 * i) (hi : i < ws.length) :
    MemWr (Satisfies ((B ↦₆₄* ws) ∗ F)) ea .W64 v (Satisfies ((B ↦₆₄* ws.set i v) ∗ F)) := by
  have := X86WP.Heap.MemWr.of_words64_in (P := (B ↦₆₄* ws) ∗ F) (F := F) (off := 8 * i) (v := v) (entails_refl _) he (by lia) (by lia)
  rwa [Nat.mul_div_cancel_left _ (by decide)] at this

/-! ## The frame given back -/

theorem words_region : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length < 2 ^ 64 → (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | w :: ws, a, h => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia,
      memRegion_split a 8 (8 * ws.length) (by simp only [List.length_cons] at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words_region ws _ (by simp only [List.length_cons] at h; lia))

variable [XHost] {V V0 : Tables2}

/-- The frame's part for the kept answer, as a region. -/
theorem Kp.region (K : KeepSide V fe) (sp : BitVec 64) (kp : Kp) (h : ∀ q kw W, kp = .some q kw W → W.length = 6) :
    kp.mem K sp ⊢ memRegion (sp + 64#64) 72 := by
  rw [memRegion_split (sp + 64#64) 8 64 (by decide), BitVec.add_assoc]
  cases kp with
  | none => exact sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)
  | some q kw W =>
    have hl := h q kw W rfl
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    show _ ⊢ memRegion (sp + 72#64) 64
    rw [memRegion_split (sp + 72#64) 8 56 (by decide), memRegion_split (sp + 72#64 + BitVec.ofNat 64 8) 48 8 (by decide),
      BitVec.add_assoc, BitVec.add_assoc]
    refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono ?_ (entails_refl _))
    have := words_region W (sp + 80#64) (by lia)
    rwa [hl] at this

/-- The whole frame, given back. -/
theorem frame_back (K : KeepSide V fe) (t : MachineData) {dd : Nat} (h1 : 232 ≤ dd) (hdd : dd < 2 ^ 64) (kp : Kp)
    (h : ∀ q kw W, kp = .some q kw W → W.length = 6) (ps : List (BitVec 64)) (hps : ps.length = 4) :
    kp.mem K (fp t) ∗ (args4 t (fp t) ∗ ((fp t ↦₆₄* ps) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168))) ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) := by
  refine entails_trans ?_ (frame_join t h1 hdd)
  have e1 : fp t + 64#64 = t.regs.rsp.toBitVec - 104#64 := by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ha : args4 t (fp t) = argsMem t := by
    unfold args4 argsMem
    rw [show fp t + 32#64 = t.regs.rsp.toBitVec - 136#64 by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fp t + 40#64 = t.regs.rsp.toBitVec - 128#64 by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show fp t + 48#64 = t.regs.rsp.toBitVec - 120#64 by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fp t + 56#64 = t.regs.rsp.toBitVec - 112#64 by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    ac_rfl
  have h2 := kp.region K (fp t) h
  rw [e1] at h2
  have h3 := words_region ps (fp t) (by lia)
  rw [hps] at h3
  rw [ha]
  exact sepConj_mono h2 (sepConj_mono_right (sepConj_mono_left h3))

/-! ## The walk's ghost values -/

/-- The memo at the walk's call: the older table as it stands, the counter's state. -/
def memoAt (x : TopArgs V) (c : NumSt) : MemN := ⟨x.gen, x.ws, x.c0, c⟩

/-- The ghost values of the walk's call: the number in the place of the generation; the walk runs over every value. -/
def walkArgs (N : NumSide V V0) (x : TopArgs V) (t : MachineData) (Λ : Lr.LvSide) (li : Λ.Img) (c : NumSt) : LrArgs V0 Λ :=
  { st := x.st, img := x.img, vi := N.down x.vi, As := x.As, vs := x.vs, top := t.regs.rsi.toBitVec, k := x.vs.length, E := x.E, ws := memoAt x c, wbase := x.wbase,
    gen := BitVec.ofNat 32 c.num, lim := x.lim, mi := true, q := x.vs.length, b := x.vs.length, r := Lr.lrRest Λ.ks Λ.us x.args x.vs.length, li := li }

/-- The walk's memory is the routine's with the pins. -/
theorem mem_walk (N : NumSide V V0) (x : TopArgs V) (t : MachineData) (p : PinP) (hp : p.lxb = x.lxb ∧ p.e = x.e ∧ p.pin = fp t) (B S : BitVec 64)
    (c0 : NumSt) (li0 : List (BitVec 64)) (c : LSt V0 (lvSide p)) :
    lrCellsW (walkArgs N x t (lvSide p) li0 c0) B S c =
      TopMemN V0 x B S t.regs.rsi.toBitVec c.img c.vi t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) c.ws c.li ∗ (fp t ↦₆₄* p.words B) := by
  obtain ⟨h1, h2, h3⟩ := hp
  unfold lrCellsW TopMemN Range.Cells
  show StoreCells2 B S c.img ∗ (V0.cells S c.vi ∗ ((GoN.StateCells S _ _ _ ∗ GoN.OldPart S _ c.ws ∗ ConLecheX86.Prove.Store.pointsToWords32 _ _) ∗ (ConLecheX86.Hand.Lx.LxCells S p.lxb c.li ∗
    ((p.pin ↦₆₄* p.words B) ∗ ConLecheX86.Prove.Env.EnvCells S p.e)))) = _
  rw [h1, h2, h3]
  unfold GoN.StateCells GoN.OldPart walkArgs
  simp only
  ac_rfl

/-- **What the walk leaves, over the routine's view**: a stage with the counter's state put back. -/
structure TSt (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  gen : BitVec 32
  ws : List (BitVec 64)
  c48 : BitVec 64
  li : List (BitVec 64)

/-- The walk's last stage over the routine's view. -/
def TSt.of (N : NumSide V V0) {p : PinP} (c : LSt V0 (lvSide p)) (h : NumOK c.ws.nst) : TSt V :=
  ⟨c.st, c.img, N.up c.vi c.ws.nst h, c.ws.gen, c.ws.ws, c.ws.c48, c.li⟩

theorem wpS_shift {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B C F : SepProp}
    (h : wpS p Q E s (Satisfies (A ∗ (B ∗ (C ∗ F))))) : wpS p Q E s (Satisfies (A ∗ ((B ∗ C) ∗ F))) := by
  rwa [sepConj_assoc]

/-! ## The region -/

def GoCal (V : Tables2) (dm : Nat) : Prop :=
  ∀ (p : PinP) (dd : Nat), (lrDC V (lvSide p) 0#32 dm dd).Meets dd (Kraken.Labels.label! "wk_walk_l")

/-- The memory behind the walk's call: the room, the routine's cells at the walk's last stage, the pins, the rest of the frame. -/
def genOut (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (t : MachineData) (kp : Kp) (pooled : Bool) (pa : Nat) (A A4 : SepProp)
    (c : TSt V) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗ ((TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec c.img c.vi
    t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) c.gen c.ws c.c48 c.li ∗ (fp t ↦₆₄* (pinP x t pooled pa).words t.regs.r15.toBitVec)) ∗
      ((A ∗ (kp.mem K (fp t) ∗ A4)) ∗ R))

/-- **From there to the way out.** -/
theorem to_out (K : KeepSide V fe) {dd : Nat} (h1 : 232 ≤ dd) (hdd : dd < 2 ^ 64) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (kp : Kp)
    (h : ∀ q kw W, kp = .some q kw W → W.length = 6) (pooled : Bool) (pa : Nat) (c : TSt V) :
    genOut K dd x R t kp pooled pa (savedMem ra t) (args4 t (fp t)) c ⊢
      outMem dd x R ra t c.img c.vi t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) c.gen c.ws c.c48 c.li := by
  have hf := frame_back K t h1 hdd kp h ((pinP x t pooled pa).words t.regs.r15.toBitVec) rfl
  unfold outMem genOut
  generalize TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec c.img c.vi t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) c.gen c.ws
    c.c48 c.li = T
  have e : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗ ((T ∗ (fp t ↦₆₄* (pinP x t pooled pa).words t.regs.r15.toBitVec)) ∗
      ((savedMem ra t ∗ (kp.mem K (fp t) ∗ args4 t (fp t))) ∗ R)) =
      savedMem ra t ∗ ((kp.mem K (fp t) ∗ (args4 t (fp t) ∗ ((fp t ↦₆₄* (pinP x t pooled pa).words t.regs.r15.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168)))) ∗ (T ∗ R)) := by ac_rfl
  rw [e]
  exact sepConj_mono_right (sepConj_mono_left hf)

/-- Without a slot: the place's word apart. -/
theorem out_none (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (t : MachineData) (pooled : Bool) (pa : Nat) (A A4 : SepProp)
    (c : TSt V) : genOut K dd x R t .none pooled pa A A4 c =
      ((fp t + 64#64) ↦₆₄ 0#64) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
        ((TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec c.img c.vi
          t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) c.gen c.ws c.c48 c.li ∗ (fp t ↦₆₄* (pinP x t pooled pa).words t.regs.r15.toBitVec)) ∗
          ((A ∗ (memRegion (fp t + 72#64) 64 ∗ A4)) ∗ R))) := by
  simp only [genOut, Kp.mem]
  generalize memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) = M1
  generalize memRegion (fp t + 72#64) 64 = M2
  generalize ((fp t + 64#64) ↦₆₄ 0#64) = M3
  generalize (fp t ↦₆₄* (pinP x t pooled pa).words t.regs.r15.toBitVec) = M4
  ac_rfl

/-- With a slot: what lies beside the table's words and the key's words. -/
def someZ (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (t : MachineData) (pooled : Bool) (pa : Nat) (A A4 : SepProp)
    (c : TSt V) : SepProp :=
  memRegion (fp t + 128#64) 8 ∗ (((t.regs.r14.toBitVec + 3600#64) ↦₆₄ K.mask) ∗ (((t.regs.r14.toBitVec + 3608#64) ↦₆₄ K.base) ∗
    (K.other t.regs.r14.toBitVec c.vi ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec c.img ∗
      (Range.Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x.toArgs t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) c.gen c.ws c.c48 ∗
        ((ConLecheX86.Hand.Lx.LxCells t.regs.r14.toBitVec x.lxb c.li ∗ ConLecheX86.Prove.Env.EnvCells t.regs.r14.toBitVec x.e) ∗
          (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗ ((fp t ↦₆₄* (pinP x t pooled pa).words t.regs.r15.toBitVec) ∗ ((A ∗ A4) ∗ R)))))))))

/-- With a slot: what lies beside the table's words. -/
def someF (sp pl kw c0 c1 c2 c3 c4 c5 : BitVec 64) (Z : SepProp) : SepProp :=
  ((sp + 64#64) ↦₆₄ pl) ∗ (((sp + 72#64) ↦₆₄ kw) ∗ (((sp + 80#64) ↦₆₄ c0) ∗ (((sp + 88#64) ↦₆₄ c1) ∗ (((sp + 96#64) ↦₆₄ c2) ∗ (((sp + 104#64) ↦₆₄ c3) ∗
    (((sp + 112#64) ↦₆₄ c4) ∗ (((sp + 120#64) ↦₆₄ c5) ∗ Z)))))))

theorem out_some (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (t : MachineData) (pooled : Bool) (pa : Nat) (A A4 : SepProp)
    (c : TSt V) (q : Nat) (kw c0 c1 c2 c3 c4 c5 : BitVec 64) (hok : V.ok c.st c.img c.vi) :
    genOut K dd x R t (.some q kw [c0, c1, c2, c3, c4, c5]) pooled pa A A4 c = (K.base ↦₆₄* K.ws c.vi) ∗
      someF (fp t) (K.base + BitVec.ofNat 64 (64 * q)) kw c0 c1 c2 c3 c4 c5 (someZ K dd x R t pooled pa A A4 c) := by
  unfold genOut TopMem
  rw [K.cells _ hok]
  unfold Kp.mem someF someZ tabCells
  simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
  ac_rfl

theorem out_put (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (t : MachineData) (pooled : Bool) (pa : Nat) (A A4 : SepProp)
    (c : TSt V) (q : Nat) (kw c0 c1 c2 c3 c4 c5 : BitVec 64) (ws' : List (BitVec 64)) (hok : V.ok c.st c.img c.vi) :
    genOut K dd x R t (.some q kw [c0, c1, c2, c3, c4, c5]) pooled pa A A4 { c with vi := K.put c.vi ws' } = (K.base ↦₆₄* ws') ∗
      someF (fp t) (K.base + BitVec.ofNat 64 (64 * q)) kw c0 c1 c2 c3 c4 c5 (someZ K dd x R t pooled pa A A4 c) := by
  unfold genOut TopMem
  simp only
  rw [K.cells_put _ ws' hok]
  unfold Kp.mem someF someZ tabCells
  simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
  ac_rfl

section regions

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (K : KeepSide V fe) (N : NumSide V V0) {dm dd : Nat} (go_ : GoCal V0 dm) (x : TopArgs V) (R : SepProp)
  (ra : Int64) (t : MachineData) (G : TopG V dm dd x t) (hw : WalkCase fe x t)
include hk go_ G hw

omit hk go_ in
/-- What the walk asks of the level side. -/
theorem side_ok {pooled : Bool} {pa : Nat} (hpin : PinOK (pinP x t pooled pa) x.lxws) : SideOK (pinP x t pooled pa) x.st x.img x.lxws := by
  have hP := G.args.1
  refine ⟨⟨hP.rec_, hP.et, hP.eb, hw.ovl, hP.o0, hP.len, ?_, hP.us0, hP.lxb, hP.name hw.ovl⟩, hP.lv, hP.view, hP.link, hP.lvls, hP.lx, hpin, ?_, hP.na⟩
  · exact List.length_pos_iff.mpr hw.names
  · rw [lpIdPairs_idle]; exact hw.nid

set_option maxHeartbeats 8000000 in
/-- **The call of the walk, and its answer kept.** -/
theorem r_gen (hl : x.lim.toNat ≤ (fp t).toNat) (kp : Kp) (pooled : Bool) (pa : Nat) (cn : NumSt) :
    (pcuts K N dd x R ra t).Region (pinPost dm dd x R ra t) (.gen kp pooled pa cn) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hdi, hbp, h12, hbx, hpin, hkp, hnok, hn1, hold, hmemo⟩ := hpre
  obtain ⟨hP, hrcx, hrdx, htop, hrdi, hE, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  obtain ⟨hva0, hnacc⟩ := N.acc hva
  have hnum : (BitVec.ofNat 32 cn.num).toNat = cn.num := by rw [BitVec.toNat_ofNat]; have := hnok.num; lia
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hfr : WrOK s.regs.rsp.toBitVec 168 := by
    have := StackOK.wr G.stk hdd (j := 168) (n := 168) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rsp.toBitVec from hsp.symm] at this
  have hfrd := RdOK.of_wr hfr
  have hsav : fp t = s.regs.rsp.toBitVec := hsp.symm
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have esn : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 176 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hst0 : StackAt (dd - 176) (s.regs.rsp.toBitVec - 8) := ConLecheX86.F2.Prove.Walk.GoM.stack_kid G.stk (j := 176) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hbp0 : s.regs.rbp.toBitVec.toNat = 0 := by rw [hbp]; rfl
  simp only [genMem]
  generalize hA : savedMem ra t = A
  generalize hAr : args4 t (fp t) = A4
  obtain ⟨A3, hA4⟩ : ∃ A3, A4 = ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ A3 := ⟨_, by rw [← hAr, hdi, hsp]; rfl⟩
  have h40 : s.regs.rsp.toBitVec - 8 + 40#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : s.regs.rsp.toBitVec - 8 + 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [TopMemN, Range.Cells, NumCells]
  rw [← h14, ← h15]
  generalize hN0 : numW cn.num = n0
  generalize hO0 : numW cn.old = o0
  xstep 3
  have hside := side_ok (dm := dm) (dd := dd) x t G hw hpin
  refine wpS_callR' (x := walkArgs N x t (lvSide (pinP x t pooled pa)) x.lxws cn) (D := dd - 168) (d := dd - 176)
    (F := (A ∗ (kp.mem K (fp t) ∗ A3)) ∗ R) (by xtgt) (go_ (pinP x t pooled pa) (dd - 176)) (by lia) (by lia) ?_ hal0 hdf ?_ ?_ ?_ ?_ hst0
  · show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168)) (dd - 168) ∗
      ((lrCellsW (walkArgs N x t (lvSide (pinP x t pooled pa)) x.lxws cn) s.regs.r15.toBitVec s.regs.r14.toBitVec
        (LSt.init (walkArgs N x t (lvSide (pinP x t pooled pa)) x.lxws cn)) ∗ ((s.regs.rsp.toBitVec - 8 + 40#64) ↦₆₄ s.regs.rdi.toBitVec)) ∗ _)
    rw [mem_walk N x t _ ⟨rfl, rfl, rfl⟩, h40, hA4]
    have esd : s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168) = t.regs.rsp.toBitVec - BitVec.ofNat 64 dd := by
      rw [hsp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [esd]
    exact Entails.of_eq (by unfold TopMemN Range.Cells; simp only [LSt.init, walkArgs, memoAt, NumCells, hN0, hO0]; ac_rfl)
  · have hk0 := hw.kpos
    have hlp := hw.lp
    have hopn := hw.opn
    refine ⟨⟨⟨hP.ok, N.ok hP.vok, hP.args, hP.closed, rfl, ⟨hk0, Nat.le_refl _, Or.inr rfl⟩, htop, hP.wlen, hP.wbase,
      ⟨hnok, hnum.symm, (show 1 ≤ (BitVec.ofNat 32 cn.num).toNat by rw [hnum]; exact hn1),
        (show ConLecheX86.F2.Prove.Walk.Wn.NInvQ _ x.args x.vs.length x.vs.length x.st (BitVec.ofNat 32 cn.num).toNat cn.wn by rw [hnum]; exact (hmemo _ _).1),
         ConLecheX86.F2.Prove.Walk.Wn.OldOK.start hold,
        (show ConLecheX86.F2.Prove.Walk.Wn.WkInv _ x.args x.vs.length x.vs.length x.st (BitVec.ofNat 32 cn.num).toNat cn.wk by rw [hnum]; exact (hmemo _ _).2)⟩, hP.stamps, hside, ?_, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_⟩
    · show s.regs.r12.toBitVec = fp t
      exact h12
    · show x.E.looseBVarsBounded (s.regs.rbp.toBitVec.toNat + x.vs.length) = true
      rw [hbp0]
      show x.E.looseBVarsBounded (0 + x.vs.length) = true
      rw [Nat.zero_add]
      exact ConLecheX86.F2.Prove.Walk.Lr.cut_bounded hP.ok.wf hE hw.rng
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact hrdi
    · show x.st.decodeE s.regs.rdi.toBitVec.toNat = some x.E
      rw [hdi]; exact hE
    · show x.st.hasLP s.regs.rdi.toBitVec.toNat = true
      rw [hdi]; exact hlp
    · show s.regs.rbp.toBitVec.toNat < satLbr
      rw [hbp0]; decide
    · show lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
      rw [hdi, hbp0]; exact hopn
    · show (BitVec.setWidth 64 n0) <<< 32 = keyN 0 s.regs.rbp.toBitVec.toNat (BitVec.ofNat 32 cn.num).toNat
      rw [hbp0, hnum, ← hN0]
      have h := ConLecheX86.F2.Prove.Walk.Wn.keyN_again (d := 0) (by decide) hn1 hnok.num (rbp := 0#64) rfl
      rw [← show numW cn.num = BitVec.ofNat 32 (cn.num * 65536) by unfold numW; rfl] at h
      rwa [BitVec.zero_mul, BitVec.sub_zero, BitVec.sub_zero] at h
    · show 48 + dm ≤ x.lim.toNat
      lia
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat + 48 ∧ (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 176 + x.lim.toNat
      have hfp : (fp t).toNat = t.regs.rsp.toBitVec.toNat - 168 := by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [esn]; lia
    · have hfp : (fp t).toNat = t.regs.rsp.toBitVec.toNat - 168 := by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have h3 : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat + 32 ∧ dm + 16 ≤ dd - 176 ∧ dm + 16 ≤ (s.regs.rsp.toBitVec - 8).toNat := by rw [esn]; lia
      refine ⟨h3.1, h3.2.1, h3.2.2, hbp, ?_, fun li => ?_, by show ConLecheX86.F2.Prove.Walk.Wn.NumGeom s.regs.r14.toBitVec; rw [h14]; exact hnacc.2.1⟩
      · show s.regs.r12.toBitVec = s.regs.rsp.toBitVec - 8 + 8#64
        rw [h8]; exact h12.trans hsp.symm
      ·
        show ∃ G : SepProp, ConLecheX86.Hand.Lx.LxCells _ _ li ∗ ((fp t ↦₆₄* (pinP x t pooled pa).words _) ∗ ConLecheX86.Prove.Env.EnvCells _ _) = (s.regs.r12.toBitVec ↦₆₄ s.regs.rbx.toBitVec) ∗ G
        rw [h12, hbx]
        unfold PinP.words
        rw [pointsToWords64_cons]
        exact ⟨_, by rw [sepConj_assoc, sepConj_left_comm]⟩
  · intro s1 _
    refine wpS_shift (wpS_ex fun c => wpS_pu fun hφ => ?_)
    obtain ⟨⟨hrun, hfix, hdec, hok⟩, -⟩ := hφ
    change go x.ks x.us x.args x.vs.length x.vs.length s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat x.st =
      some (s1.regs.rax.toBitVec.toNat, c.st) at hrun
    rw [hdi, hbp0] at hrun
    obtain ⟨cc, hcc⟩ : ∃ cc, cc = TSt.of N c hok.memo.1 := ⟨_, rfl⟩
    have hrc : go x.ks x.us x.args x.vs.length x.vs.length t.regs.rdi.toBitVec.toNat 0 x.st = some (s1.regs.rax.toBitVec.toNat, cc.st) := by rw [hcc]; exact hrun
    have hdc : (cc.st.decodeE s1.regs.rax.toBitVec.toNat).isSome := by rw [hcc]; exact hdec
    have hvok : V.ok cc.st cc.img cc.vi := by rw [hcc]; exact N.ok_up _ _ hok.vok
    have hvacc : V.acc t.regs.r14.toBitVec cc.vi := by rw [hcc]; exact N.acc_up _ _ (by rw [← h14]; exact hok.vacc) hnacc
    have hD : Done x t s1.regs.rax.toBitVec.toNat cc.st cc.img cc.vi cc.gen cc.ws cc.li := by
      rw [hcc]
      exact ⟨hw.topF.trans hrun, hok.ok, N.ok_up _ _ hok.vok, N.acc_up _ _ (by rw [← h14]; exact hok.vacc) hnacc, hok.grow, hok.ext, hok.wlen, hok.stamps, hok.lok.lx, hok.lok.na⟩
    have hps : ((pinP x t pooled pa).words t.regs.r15.toBitVec).length = 4 := rfl
    have h6 : ∀ q kw W, kp = .some q kw W → W.length = 6 := by
      intro q kw W h; subst h; exact hkp.2.2.1
    refine wpS_conseq (M' := Satisfies (genOut K dd x R t kp pooled pa A A4 cc)) (fun m1 hm1 => Satisfies.mono ?_ hm1) ?_
    · show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168)) (dd - 168) ∗
        (lrCellsW (walkArgs N x t (lvSide (pinP x t pooled pa)) x.lxws cn) s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗
          (((s.regs.rsp.toBitVec - 8 + 40#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((A ∗ (kp.mem K (fp t) ∗ A3)) ∗ R))) ⊢ _
      have eF : ((s.regs.rsp.toBitVec - 8 + 40#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((A ∗ (kp.mem K (fp t) ∗ A3)) ∗ R) = (A ∗ (kp.mem K (fp t) ∗ A4)) ∗ R := by
        rw [h40, hA4]; ac_rfl
      have esd : s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 168) = t.regs.rsp.toBitVec - BitVec.ofNat 64 dd := by
        rw [hsp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      have hup := topMem_up N x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec c.img c.vi t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) c.ws hok.memo.1 c.li
      rw [eF, mem_walk N x t _ ⟨rfl, rfl, rfl⟩, esd, h14, h15, ← hup, hcc]
      exact entails_refl _
    have hInF : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → InF t s' :=
      fun s' a b c d => ⟨by rw [a]; exact hsp, b.trans h14, c.trans h15, d⟩
    have hokc : StoreImgOK2 cc.st cc.img := hD.2.1
    have hextc : Ext x.st cc.st := hD.2.2.2.2.2.1
    clear hcc hrun hfix hdec hok
    cases kp with
    | none =>
      rw [out_none, hsav]
      generalize hZ : (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗ _) = Z
      xrun hk stops ["inst_lr__out"]
      xend
      refine Or.inr ⟨rfl, hInF _ rfl rfl rfl rfl, cc.st, cc.img, cc.vi, t.regs.rsi.toBitVec, BitVec.ofNat 64 x.vs.length, cc.gen, cc.ws,
        cc.c48, cc.li, hD, ?_⟩
      refine Satisfies.mono ?_ hm
      rw [← hZ, ← hsav, ← out_none, ← hA, ← hAr]
      exact to_out K n1 hdd x R ra t .none h6 pooled pa cc
    | some q kw W =>
      obtain ⟨hk11, hqr, hW6, hkey⟩ := hkp
      obtain ⟨c0, c1, c2, c3, c4, c5, rfl⟩ : ∃ c0 c1 c2 c3 c4 c5, W = [c0, c1, c2, c3, c4, c5] := by
        match W, hW6 with
        | [c0, c1, c2, c3, c4, c5], _ => exact ⟨c0, c1, c2, c3, c4, c5, rfl⟩
      have hlen := K.length hvok
      have htab := K.acc hvok hvacc
      have hwrap := K.wrap
      have hwk : ∀ j, j < 8 → WrOK (K.base + BitVec.ofNat 64 (64 * q) + BitVec.ofNat 64 (8 * j)) 8 := fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact htab.sub _ 8 (by lia)
      have hea' : ∀ j, j < 8 → (K.base + BitVec.ofNat 64 (64 * q) + BitVec.ofNat 64 (8 * j) - K.base).toNat = 8 * (8 * q + j) := fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ConLecheX86.Hand.Lx.PoolIntern.off_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := K.base.isLt; lia)]
        lia
      rw [out_some K dd x R t pooled pa A A4 cc q kw c0 c1 c2 c3 c4 c5 hvok, hsav]
      generalize hpl : K.base + BitVec.ofNat 64 (64 * q) = pl at hwk hea' ⊢
      generalize hZ : someZ K dd x R t pooled pa A A4 cc = Z
      have k0 := hwk 0 (by decide); have k1 := hwk 1 (by decide); have k2 := hwk 2 (by decide); have k3 := hwk 3 (by decide)
      have k4 := hwk 4 (by decide); have k5 := hwk 5 (by decide); have k6 := hwk 6 (by decide); have k7 := hwk 7 (by decide)
      have e0 := hea' 0 (by decide); have e1 := hea' 1 (by decide); have e2 := hea' 2 (by decide); have e3 := hea' 3 (by decide)
      have e4 := hea' 4 (by decide); have e5 := hea' 5 (by decide); have e6 := hea' 6 (by decide); have e7 := hea' 7 (by decide)
      clear hwk hea'
      simp only [Nat.mul_zero, BitVec.add_zero, Nat.reduceMul] at k0 k1 k2 k3 k4 k5 k6 k7 e0 e1 e2 e3 e4 e5 e6 e7
      generalize hF : someF s.regs.rsp.toBitVec pl kw c0 c1 c2 c3 c4 c5 Z = F0
      have w0 := wr64 (F := F0) (ws := K.ws cc.vi) (v := kw) e0 (by lia)
      have w1 := wr64 (F := F0) (ws := (K.ws cc.vi).set (8 * q + 0) kw) (v := c5) e1 (by simp only [List.length_set]; lia)
      have w2 := wr64 (F := F0) (ws := ((K.ws cc.vi).set (8 * q + 0) kw).set (8 * q + 1) c5) (v := c4) e2 (by simp only [List.length_set]; lia)
      have w3 := wr64 (F := F0) (ws := (((K.ws cc.vi).set (8 * q + 0) kw).set (8 * q + 1) c5).set (8 * q + 2) c4) (v := c3) e3 (by simp only [List.length_set]; lia)
      have w5 := wr64 (F := F0) (ws := ((((K.ws cc.vi).set (8 * q + 0) kw).set (8 * q + 1) c5).set (8 * q + 2) c4).set (8 * q + 3) c3) (v := c2) e5
        (by simp only [List.length_set]; lia)
      have w6 := wr64 (F := F0) (ws := (((((K.ws cc.vi).set (8 * q + 0) kw).set (8 * q + 1) c5).set (8 * q + 2) c4).set (8 * q + 3) c3).set (8 * q + 5) c2) (v := c1) e6
        (by simp only [List.length_set]; lia)
      have w7 := wr64 (F := F0) (ws := ((((((K.ws cc.vi).set (8 * q + 0) kw).set (8 * q + 1) c5).set (8 * q + 2) c4).set (8 * q + 3) c3).set (8 * q + 5) c2).set (8 * q + 6) c1)
        (v := c0) e7 (by simp only [List.length_set]; lia)
      have w4 := wr64 (F := F0) (ws := (((((((K.ws cc.vi).set (8 * q + 0) kw).set (8 * q + 1) c5).set (8 * q + 2) c4).set (8 * q + 3) c3).set (8 * q + 5) c2).set (8 * q + 6) c1).set
        (8 * q + 7) c0) (v := BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)) e4 (by simp only [List.length_set]; lia)
      rw [← hF] at w0 w1 w2 w3 w4 w5 w6 w7 ⊢
      simp only [someF] at w0 w1 w2 w3 w4 w5 w6 w7 ⊢
      xnorm_at w4
      xrun hk stops ["inst_lr__out"]
      ·
        xend
        refine Or.inr ⟨rfl, hInF _ rfl rfl rfl rfl, cc.st, cc.img, cc.vi, t.regs.rsi.toBitVec, BitVec.ofNat 64 x.vs.length, cc.gen, cc.ws,
          cc.c48, cc.li, hD, ?_⟩
        refine Satisfies.mono ?_ hm
        rw [← hA, ← hAr] at hZ
        refine entails_trans (Entails.of_eq ?_) (to_out K n1 hdd x R ra t (.some q kw [c0, c1, c2, c3, c4, c5]) h6 pooled pa cc)
        rw [out_some K dd x R t pooled pa _ _ cc q kw c0 c1 c2 c3 c4 c5 hvok, hZ, hpl, hsav]
        rfl
      ·
        xend
        have hr32 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := ConLecheX86.F2.Prove.Walk.Lr.handle_lt32' hokc hdc
        have hrx : BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec) = s1.regs.rax.toBitVec := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
        obtain ⟨p1, p2, p3, p4⟩ := put8_spec (ws := K.ws cc.vi) (q := q) kw c0 c1 c2 c3 c4 c5 s1.regs.rax.toBitVec (by lia)
        have hkw : ConLecheX86.F2.Prove.Kept.MemoTable.lrBit kw = true := by
          obtain ⟨w0', w1', w2', w3', w5', w6', w7', he, h0, -⟩ := hkey
          have : kw = w0' := (List.cons.inj he).1
          rw [this]; exact kw_bit h0 hk11 hrdi
        have hstay : Stays (topF false x.ks x.us x.args t.regs.rdi.toBitVec.toNat) cc.st s1.regs.rax.toBitVec.toNat :=
          topF_stays (As := x.As) hP.ok.wf2 hP.args hP.lv (by rw [show x.st.decodeE _ = _ from hE]; rfl) hw.lp hw.opn
            (by rw [size_args]; exact hw.k16) (by rw [size_args]; exact hw.rng) hw.names hw.nid (by rw [size_args]; exact hrc)
        have hdl : cc.st.decl = x.st.decl := go_decl _ _ _ _ _ hrc
        have hM : Means fe cc.st (keyOf kw [c0, c1, c2, c3, c4, c5]) s1.regs.rax.toBitVec :=
          ⟨t.regs.rdi.toBitVec.toNat, x.vs, x.L, x.cn, x.usn, x.c, x.us, hkey, hrdi, hk11, hextc.viewE? hP.view,
            findH_keep hw.find (fun i hi => by rw [← hi]; unfold Store.declOf; rw [hdl]) fun _ h => h, hextc.viewLs? hP.lvls, hstay⟩
        have hvok' := K.write hvok ((put8_length _ _ _ _ _ _ _ _ _ _).trans hlen) p1 (by rw [p2]; exact hkw) p3 hM p4
        have hvacc' := K.acc_put hvok hvacc ((put8_length (K.ws cc.vi) q kw c0 c1 c2 c3 c4 c5 s1.regs.rax.toBitVec).trans hlen)
        have hD' : Done x t (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat cc.st cc.img
            (K.put cc.vi (put8 (K.ws cc.vi) q kw c0 c1 c2 c3 c4 c5 s1.regs.rax.toBitVec)) cc.gen cc.ws cc.li := by
          rw [hrx]
          exact ⟨hD.1, hokc, hvok', hvacc', hD.2.2.2.2⟩
        refine Or.inr ⟨rfl, hInF _ rfl rfl rfl rfl, cc.st, cc.img, _, t.regs.rsi.toBitVec, BitVec.ofNat 64 x.vs.length, cc.gen, cc.ws,
          cc.c48, cc.li, hD', ?_⟩
        refine Satisfies.mono ?_ hm
        rw [← hA, ← hAr] at hZ
        refine entails_trans (Entails.of_eq ?_) (to_out K n1 hdd x R ra t (.some q kw [c0, c1, c2, c3, c4, c5]) h6 pooled pa
          { cc with vi := K.put cc.vi (put8 (K.ws cc.vi) q kw c0 c1 c2 c3 c4 c5 s1.regs.rax.toBitVec) })
        rw [out_put K dd x R t pooled pa _ _ cc q kw c0 c1 c2 c3 c4 c5 _ hvok, hZ, hpl, hsav, hrx]
        rfl
  · intro ra' a s1 he hm1
    obtain ⟨h1, h2, h3, h4, -⟩ := he
    refine Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2.trans h14, h3.trans h15, h4, Kept.intro⟩, Satisfies.mono ?_ hm1⟩)))
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)
  · refine ⟨⟨?_, ?_, hwa, hra, ⟨?_, ?_⟩, ?_, ?_, hea⟩, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [h14, h15]; exact hsa
    · show V0.acc s.regs.r14.toBitVec (N.down x.vi)
      rw [h14]; exact hva0
    · show WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords)
      rw [h14]; exact hnacc.1
    · show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec
      rw [h14]; exact hnacc.2.2
    · show ConLecheX86.Hand.Lx.LxAcc s.regs.r14.toBitVec x.lxb
      rw [h14]; exact hlx
    · show RdOK (fp t) 32
      rw [hsav]; exact fun j hj => hfrd j (by lia)
    · show RdOK (s.regs.rsp.toBitVec - 8 + 8#64) 8
      rw [h8]; exact fun j hj => hfrd j (by lia)
    · show RdOK (s.regs.rsp.toBitVec - 8 + 40#64) 8
      rw [h40]; exact hfrd.sub 32 8 (by lia)

end regions

end ConLecheX86.F2.Prove.Walk.LrTop
