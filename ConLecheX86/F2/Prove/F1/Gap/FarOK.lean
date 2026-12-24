import ConLecheX86.F2.Prove.F1.Gap.Law
import ConLecheX86.F2.Prove.F1.FarDigits
import ConLecheX86.Hand.Prove.F1.FarCells
import ConLecheX86.F2.Prove.F1.Gap.FarList
import ConLecheX86.Prove.F1.PsNat

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Prove.F1.Apply (IdImg IdAcc xmB offIds offIds_zero)
open ConLecheX86.F2.Prove.F1.FarDigits (Canon valFrom canon_inj)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots)

namespace ConLecheX86.F2.Prove.F1.Gap

/-! ## One kind of three -/

/-- The kind's near bound and far numbers. -/
def farAt (fs : Fars) (κ : Nat) : Far := if κ = 1 then fs.names else if κ = 2 then fs.levels else if κ = 3 then fs.exprs else ⟨0, []⟩

/-- The kind's renumbering. -/
def renAt (m : RenMap) (κ : Nat) : IdRen := if κ = 1 then m.names else if κ = 2 then m.levels else m.exprs

/-- The kind's counter. -/
def cntAt (ids : IdImg) (κ : Nat) : Nat := if κ = 1 then ids.nn else if κ = 2 then ids.nl else ids.ne

theorem placedAt {fs : Fars} {m r : RenMap} (h : PlacedMap fs m r) {κ : Nat} (h1 : 1 ≤ κ) (h3 : κ ≤ 3) :
    Placed (farAt fs κ).bound (farAt fs κ).seen (renAt m κ) (renAt r κ) := by
  have : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact h.names
  · exact h.levels
  · exact h.exprs

/-! ## The digits in the input -/

/-- The read-only pieces of the input. -/
abbrev Chunks := List (BitVec 64 × List (BitVec 8))

/-- Their cells. -/
def chunkCells : Chunks → SepProp
  | [] => emp
  | c :: r => (c.1 ↦ᵣ c.2) ∗ chunkCells r

/-- The `n` bytes at `a`, in the first piece that has them. -/
def readAt : Chunks → BitVec 64 → Nat → Option (List (BitVec 8))
  | [], _, _ => none
  | c :: r, a, n => if (a - c.1).toNat + n ≤ c.2.length then some ((c.2.drop (a - c.1).toNat).take n) else readAt r a n

theorem readAt_length : ∀ {cs : Chunks} {a : BitVec 64} {n : Nat} {ds : List (BitVec 8)}, readAt cs a n = some ds → ds.length = n
  | [], _, _, _, h => by cases h
  | c :: r, a, n, ds, h => by
    unfold readAt at h
    split at h
    · cases h; rw [List.length_take, List.length_drop]; omega
    · exact readAt_length h

/-! ## What a slot says -/

/-- The value of the digits that a long entry points to. -/
def farVal (cs : Chunks) (a : BitVec 64) (n : Nat) : Nat :=
  match readAt cs a n with
  | some ds => valFrom (bytesU ds) 0
  | none => 0

/-- **A slot's two words**: nothing, or a key (kind and number) and a place. -/
def dec (cs : Chunks) (a b : BitVec 64) : Option ((Nat × Nat) × Nat) :=
  if b = 0#64 then none
  else if b.toNat % 2 ^ 32 < 4 then some ((b.toNat % 2 ^ 32, a.toNat), b.toNat / 2 ^ 32)
  else some ((b.toNat % 2 ^ 32 % 4, farVal cs a (b.toNat % 2 ^ 32 / 8)), b.toNat / 2 ^ 32)

/-- An entry is of one of the two sorts. -/
def EntOK (cs : Chunks) (a b : BitVec 64) : Prop :=
  b ≠ 0#64 → (1 ≤ b.toNat % 2 ^ 32 ∧ b.toNat % 2 ^ 32 < 4 ∧ a.toNat < 10 ^ 19) ∨
    (4 ≤ b.toNat % 2 ^ 32 % 8 ∧ 1 ≤ b.toNat % 2 ^ 32 % 4 ∧ ∃ ds, readAt cs a (b.toNat % 2 ^ 32 / 8) = some ds ∧ Canon (bytesU ds) ∧ 20 ≤ ds.length)

/-- The factor of the homes. -/
def farMul : Nat := 11400714819323198485

/-- The home of a number of at most 19 digits: the key folded, then the product. -/
def homeV (κ i : Nat) : Nat := ((i + κ) % 2 ^ 64 ^^^ (i + κ) % 2 ^ 64 / 2 ^ 32) * farMul % 2 ^ 64 / 2 ^ 32

/-- The home of a longer one, over its digits. -/
def homeD (κ : Nat) (ds : List (BitVec 8)) : Nat :=
  ds.foldl (fun h b => (h * 1821285621 + b.toNat) % 2 ^ 64) (κ + 4 + 8 * ds.length) * farMul % 2 ^ 64 / 2 ^ 32

open Classical in
/-- The digits of a number, as JSON writes it. -/
noncomputable def digs (i : Nat) : List (BitVec 8) := if h : ∃ ds, Canon (bytesU ds) ∧ valFrom (bytesU ds) 0 = i then h.choose else []

/-- **The home of a key.** -/
noncomputable def hm (k : Nat × Nat) : Nat := if k.2 < 10 ^ 19 then homeV k.1 k.2 else homeD k.1 (digs k.2)

theorem bytesU_inj {a b : List (BitVec 8)} (h : bytesU a = bytesU b) : a = b :=
  List.map_inj_right (fun x y e => by have := congrArg UInt8.toBitVec e; exact this) |>.mp h

theorem digs_eq {ds : List (BitVec 8)} (h : Canon (bytesU ds)) : digs (valFrom (bytesU ds) 0) = ds := by
  have hx : ∃ ds', Canon (bytesU ds') ∧ valFrom (bytesU ds') 0 = valFrom (bytesU ds) 0 := ⟨ds, h, rfl⟩
  unfold digs
  rw [dite_eq_left hx]
  exact bytesU_inj (canon_inj hx.choose_spec.1 h hx.choose_spec.2)

/-- Twenty digits and more are a value of `10 ^ 19` and more. -/
theorem long_ge {ds : List (BitVec 8)} (h : Canon (bytesU ds)) (hl : 20 ≤ ds.length) : 10 ^ 19 ≤ valFrom (bytesU ds) 0 := by
  have hb : (bytesU ds).length = ds.length := List.length_map _
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 19 ≤ (bytesU ds).length - 1 by omega)) (ConLecheX86.F2.Prove.F1.FarDigits.canon_ge h (by omega))

/-! ### A look at one slot -/

section Look
variable {cs : Chunks} {a b : BitVec 64} {κ i : Nat} {ds : List (BitVec 8)}

theorem dec_none : dec cs a b = none ↔ b = 0#64 := by
  unfold dec
  constructor
  · intro h; split at h
    · assumption
    · split at h <;> cases h
  · intro h; rw [ite_eq_left h]

/-- The short key is met. -/
theorem dec_short (h0 : b ≠ 0#64) (ht : b.toNat % 2 ^ 32 = κ) (hκ : κ < 4) (ha : a.toNat = i) : dec cs a b = some ((κ, i), b.toNat / 2 ^ 32) := by
  unfold dec
  rw [ite_eq_right h0, ite_eq_left (by omega), ht, ha]

/-- The long key is met: the same length and kind, the same bytes. -/
theorem dec_long (h0 : b ≠ 0#64) (hκ : κ < 4) (ht : b.toNat % 2 ^ 32 = κ + 4 + 8 * ds.length) (hr : readAt cs a ds.length = some ds) :
    dec cs a b = some ((κ, valFrom (bytesU ds) 0), b.toNat / 2 ^ 32) := by
  unfold dec farVal
  rw [ite_eq_right h0, ite_eq_right (by omega), ht, show (κ + 4 + 8 * ds.length) / 8 = ds.length by omega, hr, show (κ + 4 + 8 * ds.length) % 4 = κ by omega]

/-- Another entry than the short key's. -/
theorem dec_short_ne (he : EntOK cs a b) (hi : i < 10 ^ 19) (hne : b.toNat % 2 ^ 32 = κ → a.toNat ≠ i) {x : (Nat × Nat) × Nat} (hx : dec cs a b = some x) : x.1 ≠ (κ, i) := by
  have h0 : b ≠ 0#64 := fun e => by rw [dec_none.mpr e] at hx; cases hx
  unfold dec at hx
  rw [ite_eq_right h0] at hx
  rcases he h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, ds, hr, hc, hl⟩
  · rw [ite_eq_left h2] at hx; cases hx
    intro e; cases e; exact hne rfl rfl
  · rw [ite_eq_right (by omega)] at hx; cases hx
    intro e
    have e2 : farVal cs a (b.toNat % 2 ^ 32 / 8) = i := congrArg Prod.snd e
    unfold farVal at e2
    rw [hr] at e2
    have := long_ge hc hl
    dsimp only at e2
    omega

/-- Another entry than the long key's. -/
theorem dec_long_ne (he : EntOK cs a b) (hκ : κ < 4) (hc : Canon (bytesU ds)) (hl : 20 ≤ ds.length)
    (hne : b.toNat % 2 ^ 32 = κ + 4 + 8 * ds.length → readAt cs a ds.length ≠ some ds) {x : (Nat × Nat) × Nat} (hx : dec cs a b = some x) :
    x.1 ≠ (κ, valFrom (bytesU ds) 0) := by
  have h0 : b ≠ 0#64 := fun e => by rw [dec_none.mpr e] at hx; cases hx
  unfold dec at hx
  rw [ite_eq_right h0] at hx
  have hg := long_ge hc hl
  rcases he h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, ds', hr, hc', hl'⟩
  · rw [ite_eq_left h2] at hx; cases hx
    intro e; have e2 : a.toNat = valFrom (bytesU ds) 0 := congrArg Prod.snd e; omega
  · rw [ite_eq_right (by omega)] at hx; cases hx
    intro e
    have e1 : b.toNat % 2 ^ 32 % 4 = κ := congrArg Prod.fst e
    have e2 : farVal cs a (b.toNat % 2 ^ 32 / 8) = valFrom (bytesU ds) 0 := congrArg Prod.snd e
    unfold farVal at e2
    rw [hr] at e2
    have e3 : ds' = ds := bytesU_inj (canon_inj hc' hc e2)
    subst e3
    have e4 := readAt_length hr
    exact hne (by omega) (by rw [e4]; exact hr)

end Look

/-! ## The law -/

def turnFars (ids : IdImg) : Fars := ⟨⟨ids.nn + 1, []⟩, ⟨ids.nl + 1, []⟩, ⟨ids.ne + 1, []⟩⟩

/-- **THE LIST IN THE READER'S STATE**: `r` is the renumbering `m` of the stream's numbers, asked by places. -/
structure FarOK (m r : RenMap) (ids : IdImg) (g : Bool) (cs : Chunks) (F : FarImg) (fs : Fars) : Prop where
  placed : PlacedMap fs m r
  off : g = false → m = r ∧ (∀ κ, 1 ≤ κ → κ ≤ 3 → ∀ i, cntAt ids κ ≤ i → (renAt m κ).get i = none) ∧ fs = turnFars ids
  on : g = true → ∀ κ, 1 ≤ κ → κ ≤ 3 → F.bound κ = BitVec.ofNat 64 (farAt fs κ).bound ∧ (farAt fs κ).bound + (farAt fs κ).seen.length ≤ ids.cap
  count : ∀ κ, 1 ≤ κ → κ ≤ 3 → F.count κ = BitVec.ofNat 64 (farAt fs κ).seen.length
  le : ∀ κ, 1 ≤ κ → κ ≤ 3 → cntAt ids κ ≤ ids.cap
  cap : ids.cap ≤ 2 ^ 32
  size : ∃ e n, e ≤ 28 ∧ F.ws.length = 2 * 2 ^ e ∧ F.mask = BitVec.ofNat 64 (2 ^ e - 1) ∧ ListOK hm (2 ^ e) (slots (dec cs) F.ws) (farAt fs) n ∧
    (F.room.toNat + n < 2 ^ e ∨ (e = 0 ∧ n = 0 ∧ (g = true → ∀ κ, 1 ≤ κ → κ ≤ 3 → (farAt fs κ).bound = ids.cap)))
  ent : ∀ s, 2 * s + 1 < F.ws.length → EntOK cs (F.ws.getD (2 * s) 0#64) (F.ws.getD (2 * s + 1) 0#64)

/-! ## The contract -/

/-- Two switches are one. -/
theorem offIds_idem (i : IdImg) : offIds (offIds i) = offIds i := offIds_zero rfl rfl

variable [XHost]

/-- The accesses behind the switch: the levels' map has its last places back. -/
theorem idAcc_offIds {i : IdImg} (h : IdAcc i) : IdAcc (offIds i) := by
  rcases Nat.eq_zero_or_pos i.xl with h0 | h0
  · have e : 4 * (offIds i).cap = 4 * i.cap := by show 4 * (i.cap + i.xl) = _; rw [h0]; rfl
    exact ⟨by rw [e]; exact h.nm, by rw [e]; exact h.lv, by rw [e]; exact h.ex, WrOK.zero _, fun h => absurd rfl h⟩
  · obtain ⟨-, h1, h2, h3⟩ := h.off (by omega)
    exact ⟨h1, h2, h3, WrOK.zero _, fun h => absurd rfl h⟩

/-- The ghost values of a call: the cursor and the bytes from it on, the kind, the line's own number or an operand, and the reader's state. -/
structure IdA where
  a : LineArgs
  κ : Nat
  own : Bool
  m : RenMap
  r : RenMap
  ids : IdImg
  g : Bool
  cs : Chunks
  F : FarImg
  fs : Fars

/-- The number at the line's start. -/
def numOf (L : List (BitVec 8)) : Nat :=
  match ConLeche.Json.parseNumber (line L) with
  | some (v, _) => v.toNat
  | none => 0

/-- What is read: a number of any size, and the bytes behind it. -/
def IdRead (a : LineArgs) (rdx : BitVec 64) : Prop :=
  ∃ n, rdx = a.p + BitVec.ofNat 64 n ∧ n ≤ a.L.length ∧ 0x0A#8 ∉ a.L.take n ∧ ConLeche.Json.parseNumber (line a.L) = some ((numOf a.L : Int), (line a.L).drop n)

/-- **What the switch asks of the maps' image**: as many masks as the word says; where there are some, they stand right behind the levels' places, and the two together are all the places there are. -/
structure OffOK (ids : IdImg) : Prop where
  two : ids.xl = 0 ∨ ids.xl = 134217200
  xlen : ids.exm.length = ids.xl
  room : ids.cap + ids.xl ≤ 2 ^ 32
  lv : ids.xl ≠ 0 → ids.lv.cells.length = ids.cap
  at_ : ids.xl ≠ 0 → xmB ids.ex.base = ids.lv.base + BitVec.ofNat 64 (4 * ids.cap)

/-- **The maps' image behind a call**: the one before it, or, at the first gap, read at a line's own number, the one without the expressions' masks (`offIds`). -/
def Turned (own g g' : Bool) (ids ids' : IdImg) : Prop := ids' = ids ∨ (own = true ∧ g = false ∧ g' = true ∧ ids' = offIds ids)

/-- **The contract of `ps_id`** (`rdi` = the number's first byte, `esi` = the kind, 256 more for the line's own number): back comes the number's place. An operand changes nothing, and its place
looks up to what the number looks up to. The line's own number gets a place of its own, or one at or above the maps' length; at the first gap of a stream without the list the expressions' masks are
given up (`Turned`). -/
def psIdC : Contract IdA where
  pre x t := (x.a.p ↦ᵣ x.a.L) ∗ chunkCells x.cs ∗ GCells t.regs.r14.toBitVec x.ids x.g ∗ FarCells t.regs.r14.toBitVec x.F
  args x t := t.regs.rdi.toBitVec = x.a.p ∧ LineInv x.a.L ∧ 1 ≤ x.κ ∧ x.κ ≤ 3 ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 (x.κ + if x.own then 256 else 0) ∧
    FarOK x.m x.r x.ids x.g x.cs x.F x.fs ∧ (x.own = true → OffOK x.ids) ∧ (∀ n, n ≤ x.a.L.length → readAt x.cs x.a.p n = some (x.a.L.take n))
  post x t s := ∃∗ ids' : IdImg, ∃∗ g' : Bool, ∃∗ F' : FarImg, ∃∗ fs' : Fars,
    ⌜Turned x.own x.g g' x.ids ids' ∧ FarOK x.m x.r ids' g' x.cs F' fs' ∧ F'.base = x.F.base ∧ F'.ws.length = x.F.ws.length ∧ (x.g = true → g' = true) ∧
      Stands (renAt x.m x.κ) (renAt x.r x.κ) (numOf x.a.L) s.regs.rax.toBitVec.toNat ∧
      (x.own = false → g' = x.g ∧ F' = x.F ∧ fs' = x.fs) ∧
      (x.own = true → Own (farAt fs' x.κ) (numOf x.a.L) s.regs.rax.toBitVec.toNat ∨ ids'.cap ≤ s.regs.rax.toBitVec.toNat)⌝ ∗
    ((x.a.p ↦ᵣ x.a.L) ∗ chunkCells x.cs ∗ GCells t.regs.r14.toBitVec ids' g' ∗ FarCells t.regs.r14.toBitVec F')
  res x t s := IdRead x.a s.regs.rdx.toBitVec ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.a.p x.a.L.length ∧ (∀ c ∈ x.cs, RdOK c.1 c.2.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧ x.F.acc ∧
    (x.own = true → WrOK (xmB x.ids.ex.base) (4 * x.ids.xl))

/-- **`ps_id` at an operand**: it needs 40 bytes less of stack than the line's own number. -/
def psIdOprC : Contract IdA := { psIdC with args := fun x t => psIdC.args x t ∧ x.own = false }

end ConLecheX86.F2.Prove.F1.Gap
