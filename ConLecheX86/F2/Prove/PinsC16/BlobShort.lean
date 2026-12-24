import ConLecheX86.F2.Prove.PinsC16.Entry.Dispatch
import ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin
import ConLecheX86.Prove.F1.Swar
import ConLecheX86.F2.Prove.PinsC16.BlobLemmas
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.F1.PsNatVal

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.BlobShort
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16 ConLecheX86.F2.Prove.PinsC16.Entry
open ConLecheX86.Prove.F1.Swar (IsD val)

/-- The three lines. -/
inductive Kind | a | lam | fa
  deriving DecidableEq

/-- How the line begins: `["a",`, `["lam",`, `["fa",`. -/
def Kind.bytes : Kind → List (BitVec 8)
  | .a => [0x5B#8, 0x22#8, 0x61#8, 0x22#8, 0x2C#8]
  | .lam => [0x5B#8, 0x22#8, 0x6C#8, 0x61#8, 0x6D#8, 0x22#8, 0x2C#8]
  | .fa => [0x5B#8, 0x22#8, 0x66#8, 0x61#8, 0x22#8, 0x2C#8]

/-- The number of these bytes. -/
def Kind.len : Kind → Nat
  | .a => 5 | .lam => 7 | .fa => 6

/-- The line's first four bytes as a number. -/
def Kind.word : Kind → BitVec 32
  | .a => 576791131#32 | .lam => 1634476635#32 | .fa => 1634083419#32

def Kind.tag : Kind → String
  | .a => "a" | .lam => "lam" | .fa => "fa"

/-- The entry of the line with the two references. -/
def Kind.ent : Kind → PRef → PRef → PEnt
  | .a => .a | .lam => .lam | .fa => .fa

/-- The maker's model. -/
def Kind.mk (K : Kind) (st : Store) (h1 h2 : Handle) : Option (Handle × Store) :=
  match K with
  | .a => st.mkApp2 h1 h2
  | .lam => st.mkLam2 h1 h2
  | .fa => st.mkForallE2 h1 h2

theorem Kind.tagAt (K : Kind) {L : List (BitVec 8)} (h : L.take K.len = K.bytes) : ConLecheX86.F2.Prove.PinsC16.Entry.TagAt L K.tag K.len := by
  cases K
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.tagAt_of_take (c := Kind.bytes .a) (n := 5) rfl h (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.tagAt_of_take (c := Kind.bytes .lam) (n := 7) rfl h (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.tagAt_of_take (c := Kind.bytes .fa) (n := 6) rfl h (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)

/-- One to four digits, the first no 0, then a byte that is none; their value. -/
structure Num (D : List (BitVec 8)) (k v : Nat) : Prop where
  pos : 1 ≤ k
  le : k ≤ 4
  len : k < D.length
  dig : ∀ i (hi : i < k), IsD (D[i]'(by omega))
  lead : D[0]'(by omega) ≠ 0x30#8
  behind : ¬ IsD (D[k]'(by omega))
  val : v = val D k

/-- M6 reads the number as an entry's number. -/
theorem Num.ref {D : List (BitVec 8)} {k v : Nat} (h : Num D k v) :
    0x0A#8 ∉ D.take k ∧ rdRef (line D) = some (.idx v, line (D.drop k)) := by
  obtain ⟨h1, h2⟩ := ConLecheX86.Prove.F1.PsNat.parse_pos h.pos h.len h.dig h.behind (.inl h.lead)
  refine ⟨h1, ?_⟩
  rw [← h.val] at h2
  rw [ConLecheX86.F2.Prove.PinsC16.Blob.rdRef_of_rdNat (ConLecheX86.Prove.Pins.rdNat_of_parse h2), ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.line_drop_eq h1 (Nat.le_of_lt h.len)]

/-- An entry's number that is below the table and names an expression. -/
theorem getEH_idx {tab : Array HVal} {u : Nat} {h : Handle} (hu : u < tab.size) (ht : tab[u] = .e h) : getEH tab (.idx u) = some h := by
  simp only [getEH, Array.getElem?_eq_getElem hu, ht]

/-- The length of a short line's bytes. -/
def total (K : Kind) (k1 k2 : Nat) : Nat := K.len + k1 + 1 + k2 + 1

/-- **What M6 reads of a short line.** -/
theorem short_reads (K : Kind) {L : List (BitVec 8)} {k1 k2 u1 u2 : Nat} (hb : L.take K.len = K.bytes) (h1 : Num (L.drop K.len) k1 u1)
    (hc : L[K.len + k1]? = some 0x2C#8) (h2 : Num (L.drop (K.len + k1 + 1)) k2 u2) (hr : L[K.len + k1 + 1 + k2]? = some 0x5D#8) :
    total K k1 k2 ≤ L.length ∧ 0x0A#8 ∉ L.take (total K k1 k2) ∧
      rdEntry (line L) = some (K.ent (.idx u1) (.idx u2), (line L).drop (total K k1 k2)) := by
  have ht := K.tagAt hb
  obtain ⟨n1, r1⟩ := h1.ref
  obtain ⟨n2, r2⟩ := h2.ref
  have hcl : K.len + k1 < L.length := (List.getElem?_eq_some_iff.1 hc).1
  have hrl : K.len + k1 + 1 + k2 < L.length := (List.getElem?_eq_some_iff.1 hr).1
  have hce : L[K.len + k1] = 0x2C#8 := (List.getElem?_eq_some_iff.1 hc).2
  have hre : L[K.len + k1 + 1 + k2] = 0x5D#8 := (List.getElem?_eq_some_iff.1 hr).2
  have f1 : 0x0A#8 ∉ L.take (K.len + k1) := ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.noLF_add ht.2.1 n1
  have f2 : 0x0A#8 ∉ L.take (K.len + k1 + 1) := ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.noLF_succ f1 hcl (by rw [hce]; decide)
  have f3 : 0x0A#8 ∉ L.take (K.len + k1 + 1 + k2) := ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.noLF_add f2 n2
  have f4 : 0x0A#8 ∉ L.take (K.len + k1 + 1 + k2 + 1) := ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.noLF_succ f3 hrl (by rw [hre]; decide)
  refine ⟨hrl, f4, ?_⟩
  have s1 : strip (lit ",") (line (L.drop (K.len + k1))) = some (line (L.drop (K.len + k1 + 1))) :=
    ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.strip_byte (c := ",") (b := 44) ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.lit_comma hcl hce (by decide)
  have s2 : strip (lit "]") (line (L.drop (K.len + k1 + 1 + k2))) = some (line (L.drop (K.len + k1 + 1 + k2 + 1))) :=
    ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.strip_byte (c := "]") (b := 93) ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.lit_rbrack hrl hre (by decide)
  rw [ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.lit_comma] at s1
  rw [ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.lit_rbrack] at s2
  rw [List.drop_drop] at r1 r2
  unfold total
  rw [ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.line_drop_eq f4 hrl]
  cases K
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.rd_two ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.rdArgs_a ht (by decide) r1 s1 r2 s2
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.rd_two ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.rdArgs_lam ht (by decide) r1 s1 r2 s2
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.rd_two ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.rdArgs_fa ht (by decide) r1 s1 r2 s2

/-- **M6's step at a short line** is the maker's. -/
theorem short_step (K : Kind) {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {u1 u2 : Nat} {h1 h2 h : Handle} (hu1 : u1 < tab.size) (ht1 : tab[u1] = .e h1)
    (hu2 : u2 < tab.size) (ht2 : tab[u2] = .e h2) (hm : K.mk st h1 h2 = some (h, st')) :
    entHMkF2 anonH lzH tab (K.ent (.idx u1) (.idx u2)) st = some (.e h, st') := by
  cases K
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.entH_a (getEH_idx hu1 ht1) (getEH_idx hu2 ht2) hm
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.entH_lam (getEH_idx hu1 ht1) (getEH_idx hu2 ht2) hm
  · exact ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.entH_fa (getEH_idx hu1 ht1) (getEH_idx hu2 ht2) hm

/-! ## A slot of the table, read in halves -/

/-- A slot whose upper half is 3 is an expression's. -/
theorem slot_expr {v : HVal} (h32 : hdlOf v < 2 ^ 32) (h : BitVec.setWidth 32 (slotOf v >>> 32) = 3#32) : v = .e (hdlOf v) := by
  rw [slotOf, ConLecheX86.Prove.Pins.Ref.pack_shr h32 (by cases v <;> simp [ConLecheX86.Prove.Pins.sortOf])] at h
  cases v with
  | e x => rfl
  | n x => exact absurd (show BitVec.setWidth 32 (BitVec.ofNat 64 1) = 3#32 from h) (by decide)
  | l x => exact absurd (show BitVec.setWidth 32 (BitVec.ofNat 64 2) = 3#32 from h) (by decide)

/-- Its lower half is the handle. -/
theorem slot_low {v : HVal} (h32 : hdlOf v < 2 ^ 32) : BitVec.setWidth 32 (slotOf v) = BitVec.ofNat 32 (hdlOf v) := by
  have h := ConLecheX86.Prove.Pins.Ref.pack_low h32 (so := sortOf v) (by cases v <;> simp [ConLecheX86.Prove.Pins.sortOf])
  have h2 := congrArg (BitVec.setWidth 32) h
  rw [slotOf]
  apply BitVec.eq_of_toNat_eq
  have h3 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h3 ⊢
  omega

end ConLecheX86.F2.Prove.PinsC16.BlobShort
