import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Store.Acc

open Kraken.X64

open ConLecheX86.Model X86WP

namespace ConLecheX86.Prove.Store

variable [XHost]

/-- What may be written in the header of an expression that stands already: the byte with the marks, bits 8 to 15. -/
def HdrWr (B : BitVec 64) (h : Nat) : Prop := WrOK (B + BitVec.ofNat 64 (4 * h + 1)) 1

/-- **What may be written in a node that stands already**, by its kind: the marks in an expression's header (`HdrWr`), the kept half of an expression that is longer than 12 bytes (16 to 23) and
of a constant (16 to 31), the kept word of a level (16 to 19) and the word of a name's declaration (16 to 19). Every other byte of a node is a key: its kind, its children, its content. -/
def NodeWr (B : BitVec 64) (h : Nat) : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) => HdrWr B h
  | .e (.const ..) => HdrWr B h ∧ WrOK (B + BitVec.ofNat 64 (4 * h + 16)) 16
  | .e _ => HdrWr B h ∧ WrOK (B + BitVec.ofNat 64 (4 * h + 16)) 8
  | .l _ => WrOK (B + BitVec.ofNat 64 (4 * h + 16)) 4
  | .n _ => WrOK (B + BitVec.ofNat 64 (4 * h + 16)) 4
  | _ => True

/-- What may be written in the nodes of the store `old`. -/
def KeptWr (B : BitVec 64) (old : Store) : Prop := ∀ (h : Handle) (v : Node), old.node? h = some v → NodeWr B h v

def ArenaWr (B : BitVec 64) (img : StoreImg2) : Prop :=
  WrOK (B + BitVec.ofNat 64 (4 * img.fl)) (4 * (img.us.length - img.fl)) ∧ KeptWr B img.old

/-- The bytes every store function may access, second form: the arena may be read whole; what may be written of it stands last. -/
def StoreAcc2 (B S : BitVec 64) (img : StoreImg2) : Prop :=
  WrOK S 4096 ∧ RdOK B (4 * img.us.length) ∧ WrOK img.tapp.base (4 * img.tapp.n) ∧
    WrOK img.tlam.base (4 * img.tlam.n) ∧ WrOK img.tpi.base (4 * img.tpi.n) ∧ ArenaWr B img

/-- The bytes of a side table (T1M or T2M): `8 * n` at its base. -/
def SideAcc (t : SideImg) : Prop := WrOK t.base (8 * t.n)

/-- The bytes of T1M at the arena base `B`: its slots, and its bits, which lie right below the arena. -/
def T1Acc (B : BitVec 64) (t : SideImg) : Prop :=
  WrOK t.base (8 * t.n) ∧ t.bbase = B - 268435456#64 ∧ WrOK t.bbase (4 * bitWords)

omit [XHost] in
/-- The bits' cells hold no read-only cell. -/
theorem bitCells_noRO (a : BitVec 64) (vs : List (BitVec 32)) : X86WP.Heap.SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact X86WP.Heap.SepProp.NoRO.emp
  | cons v vs ih => exact X86WP.Heap.SepProp.NoRO.sepConj (X86WP.Heap.SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- T1M's bytes as the contracts name them (by the slots' number), to be written. -/
def T1Wr (B : BitVec 64) (t : SideImg) : Prop :=
  WrOK t.base (8 * t.slots.length) ∧ t.bbase = B - 268435456#64 ∧ WrOK t.bbase (4 * bitWords)

/-- T1M's bytes as the contracts name them, to be read. -/
def T1Rd (B : BitVec 64) (t : SideImg) : Prop :=
  RdOK t.base (8 * t.slots.length) ∧ t.bbase = B - 268435456#64 ∧ RdOK t.bbase (4 * bitWords)

theorem T1Wr.rd {B : BitVec 64} {t : SideImg} (h : T1Wr B t) : T1Rd B t := ⟨RdOK.of_wr h.1, h.2.1, RdOK.of_wr h.2.2⟩

theorem T1Acc.wr {B : BitVec 64} {t : SideImg} (h : T1Acc B t) (hok : SideOK t) : T1Wr B t :=
  ⟨by rw [hok.len]; exact h.1, h.2⟩

/-- The facts carry over to an image with the same arena length and the same table geometry. -/
theorem StoreAcc2.of_geom {B S : BitVec 64} {img img' : StoreImg2} (h : StoreAcc2 B S img)
    (hlen : img'.us.length = img.us.length)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg)
    (hkeep : img'.fl = img.fl ∧ img'.old = img.old := by exact ⟨rfl, rfl⟩) :
    StoreAcc2 B S img' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := htabs
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact h2
  · simp only [HotImg.n, a1, a2]; exact h3
  · simp only [HotImg.n, b1, b2]; exact h4
  · simp only [HotImg.n, c1, c2]; exact h5
  · unfold ArenaWr; rw [hlen, hkeep.1, hkeep.2]; exact h6

/-- The facts of the image with other arena units (same length, same tables). -/
theorem StoreAcc2.of_us {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) (us : List (BitVec 32))
    (top : Nat) (hlen : us.length = img.us.length) : StoreAcc2 B S { img with us := us, top := top } :=
  h.of_geom hlen ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `Grow2` keeps the facts. -/
theorem StoreAcc2.of_grow {B S : BitVec 64} {img img' : StoreImg2} (h : StoreAcc2 B S img) (hg : Grow2 img img') :
    StoreAcc2 B S img' := h.of_geom hg.len hg.tabs hg.keep

/-- The pieces of `StoreAcc2`, in the form the stepper looks for (a fact of the context per region). -/
theorem StoreAcc2.state {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) : WrOK S 4096 := h.1
theorem StoreAcc2.arena {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) :
    RdOK B (4 * img.us.length) := h.2.1
theorem StoreAcc2.tapp {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) :
    WrOK img.tapp.base (4 * img.tapp.n) := h.2.2.1
theorem StoreAcc2.wr {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) : ArenaWr B img := h.2.2.2.2.2

/-! ## A store into the arena -/

/-- **At or above the floor**: `n` bytes from unit `j` on. -/
theorem ArenaWr.at {B : BitVec 64} {img : StoreImg2} (h : ArenaWr B img) {j o n : Nat} (hj : 4 * img.fl ≤ 4 * j + o) (hn : 4 * j + o + n ≤ 4 * img.us.length)
    (hc : img.us.length ≤ 2 ^ 32) : WrOK (B + BitVec.ofNat 64 (4 * j + o)) n := by
  refine h.1.within ?_
  have e : B + BitVec.ofNat 64 (4 * j + o) - (B + BitVec.ofNat 64 (4 * img.fl)) = BitVec.ofNat 64 (4 * j + o - 4 * img.fl) := by
    apply BitVec.eq_of_toNat_eq
    have := B.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

theorem StoreAcc2.at {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) {j o n : Nat} (hj : 4 * img.fl ≤ 4 * j + o) (hn : 4 * j + o + n ≤ 4 * img.us.length)
    (hc : img.us.length ≤ 2 ^ 32) : WrOK (B + BitVec.ofNat 64 (4 * j + o)) n := h.wr.at hj hn hc

/-- The same for a place known by its distance from the arena's base. -/
theorem ArenaWr.off {B ea : BitVec 64} {img : StoreImg2} (h : ArenaWr B img) {n : Nat} (hj : 4 * img.fl ≤ (ea - B).toNat) (hn : (ea - B).toNat + n ≤ 4 * img.us.length)
    (hc : img.us.length ≤ 2 ^ 32) : WrOK ea n := by
  have := h.at (j := 0) (o := (ea - B).toNat) (n := n) (by omega) (by omega) hc
  rwa [Nat.mul_zero, Nat.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- An expression's node that is no application, lambda or arrow has at least 6 units, a constant 8. -/
theorem units_long : ∀ (v : Node), (match v with
    | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) => 3 ≤ v.units
    | .e (.const ..) => 8 ≤ v.units
    | .e _ | .n _ => 6 ≤ v.units
    | .l _ => 5 ≤ v.units
    | _ => True) := by
  intro v
  cases v with
  | e x => cases x <;> simp [Node.units, Node.words, Node.small] <;> (try split) <;> omega
  | l x => cases x <;> simp [Node.units, Node.words, Node.small]
  | n x => cases x <;> simp [Node.units, Node.words, Node.small]
  | _ => trivial

theorem StoreAcc2.node {B S : BitVec 64} {st : Store} {img : StoreImg2} (h : StoreAcc2 B S img) (hok : StoreImgOK2 st img) {g : Nat} {v : Node} (hn : st.node? g = some v) : NodeWr B g v := by
  rcases Nat.lt_or_ge g img.fl with hl | hl
  · exact h.wr.2 g v (hok.tie g v hn hl)
  obtain ⟨ent, he, rfl⟩ := node?_eq_some hn
  have hs : g + ent.node.units ≤ st.top := (hok.wf2.span g ent he).2
  have hl' := hok.arena.len
  have ht := hok.wf2.top_le
  have hc := hok.wf2.cap_le
  have hu := units_long ent.node
  have w : ∀ o n, o + n ≤ 4 * ent.node.units → WrOK (B + BitVec.ofNat 64 (4 * g + o)) n := fun o n ho => h.at (by omega) (by omega) (by omega)
  generalize ent.node = v at hu w
  cases v with
  | e x => cases x <;> first | exact w 1 1 (by simp only at hu; omega) | exact ⟨w 1 1 (by simp only at hu; omega), w 16 _ (by simp only at hu; omega)⟩
  | l x => exact w 16 4 (by simp only at hu; omega)
  | n x => exact w 16 4 (by simp only at hu; omega)
  | _ => trivial

/-- The same for all of them: what a routine asks that knows the store and not the image's floor. -/
theorem StoreAcc2.nodes {B S : BitVec 64} {st : Store} {img : StoreImg2} (h : StoreAcc2 B S img) (hok : StoreImgOK2 st img) : KeptWr B st := fun _ _ hn => h.node hok hn

/-! ### The places as the code addresses them: `o(%r15,h,4)` -/

section
variable {B i : BitVec 64} {st : Store} {g : Nat}

omit [XHost] in
theorem unit_adr (hi : i.toNat = g) (o : Nat) : B + i * 4#64 + BitVec.ofNat 64 o = B + BitVec.ofNat 64 (4 * g + o) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem unit_adr0 (hi : i.toNat = g) : B + i * 4#64 = B + BitVec.ofNat 64 (4 * g) := by
  have := unit_adr (B := B) hi 0
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this

theorem wr_part {a : BitVec 64} {N : Nat} (h : WrOK a N) (hN : N < 2 ^ 63) (o n : Nat) (ho : o + n ≤ N) : WrOK (a + BitVec.ofNat 64 o) n :=
  h.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)

/-- **The free part of the arena** from unit `j` on, as the code addresses it: what a maker's stores at the top ask for. -/
theorem ArenaWr.unit {img : StoreImg2} (h : ArenaWr B img) (hi : i.toNat = g) (hf : img.fl ≤ g) (hl : g ≤ img.us.length) (hc : img.us.length ≤ 2 ^ 32) :
    WrOK (B + i * 4#64) (4 * (img.us.length - g)) := by
  have := h.at (j := g) (o := 0) (n := 4 * (img.us.length - g)) (by omega) (by omega) hc
  rwa [Nat.add_zero, ← unit_adr0 hi] at this

theorem KeptWr.mark (h : KeptWr B st) {v : NodeE} (hn : st.node? g = some (.e v)) (hi : i.toNat = g) : WrOK (B + i * 4#64 + 1#64) 1 := by
  have := h g _ hn
  rw [show (1#64) = BitVec.ofNat 64 1 from rfl, unit_adr hi]
  cases v <;> first | exact this | exact this.1

theorem wr_less {a : BitVec 64} {N n : Nat} (h : WrOK a N) (hn : n ≤ N) : WrOK a n := fun j hj => h j (Nat.lt_of_lt_of_le hj hn)

/-- The kept half of an expression that is longer than 12 bytes, bytes 16 to 23. -/
theorem KeptWr.half (h : KeptWr B st) {v : NodeE} (hn : st.node? g = some (.e v)) (hs : (Node.e v).small = false) : WrOK (B + BitVec.ofNat 64 (4 * g + 16)) 8 := by
  have := h g _ hn
  cases v with
  | app | lam | forallE => cases hs
  | const => exact wr_less this.2 (by decide)
  | _ => exact this.2

theorem KeptWr.t1 (h : KeptWr B st) {v : NodeE} (hn : st.node? g = some (.e v)) (hs : (Node.e v).small = false) (hi : i.toNat = g) : WrOK (B + i * 4#64 + 16#64) 4 := by
  rw [show (16#64) = BitVec.ofNat 64 16 from rfl, unit_adr hi]; exact wr_less (h.half hn hs) (by decide)

theorem KeptWr.t2 (h : KeptWr B st) {v : NodeE} (hn : st.node? g = some (.e v)) (hs : (Node.e v).small = false) (hi : i.toNat = g) : WrOK (B + i * 4#64 + 20#64) 4 := by
  have := wr_part (h.half hn hs) (by decide) 4 4 (by decide)
  rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * g + 16 + 4 = 4 * g + 20 by omega, ← unit_adr hi] at this

/-- A constant's two words more, as `24(%r15,h,4)` and `28(%r15,h,4)`. -/
theorem KeptWr.c3 (h : KeptWr B st) {n us : Handle} (hn : st.node? g = some (.e (.const n us))) (hi : i.toNat = g) : WrOK (B + i * 4#64 + 24#64) 4 ∧ WrOK (B + i * 4#64 + 28#64) 4 := by
  have h1 := wr_part (h g _ hn).2 (by decide) 8 4 (by decide)
  have h2 := wr_part (h g _ hn).2 (by decide) 12 4 (by decide)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at h1 h2
  rw [show 4 * g + 16 + 8 = 4 * g + 24 by omega, ← unit_adr hi] at h1
  rw [show 4 * g + 16 + 12 = 4 * g + 28 by omega, ← unit_adr hi] at h2
  exact ⟨h1, h2⟩

/-- A level's kept word, as `16(%r15,h,4)`. -/
theorem KeptWr.lvl (h : KeptWr B st) {v : NodeL} (hn : st.node? g = some (.l v)) (hi : i.toNat = g) : WrOK (B + i * 4#64 + 16#64) 4 := by
  rw [show (16#64) = BitVec.ofNat 64 16 from rfl, unit_adr hi]; exact h g _ hn

/-- A name's declaration word, as `16(%r15,h,4)`. The word behind it (the flag and the mark, set by the reading) is a key: the fold never writes it. -/
theorem KeptWr.nm (h : KeptWr B st) {v : NodeN} (hn : st.node? g = some (.n v)) (hi : i.toNat = g) : WrOK (B + i * 4#64 + 16#64) 4 := by
  rw [show (16#64) = BitVec.ofNat 64 16 from rfl, unit_adr hi]; exact h g _ hn

end

end ConLecheX86.Prove.Store
