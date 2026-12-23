import ConLecheX86.Prove.F11.RoomRegainRO

open Kraken.X64

namespace X86WP.Heap

open SepProp

/-! ## The two atoms in the pointer form -/

/-- A span from an address to itself holds no bytes. -/
theorem roomBytes_empty (a : BitVec 64) : RoomBytes a (a.toNat - a.toNat) = emp := by
  rw [Nat.sub_self, roomBytes_zero]

/-- The address at the end of a span: `a` advanced by `b.toNat - a.toNat` IS `b`, when `a` is at or below `b`.
The step every pointer-form tiling needs and the one `bv_omega` cannot do for you inside a rewrite. -/
theorem add_sub_toNat_self {a b : BitVec 64} (hab : a.toNat ≤ b.toNat) :
    a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  have h2 : b.toNat < 2 ^ 64 := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem roomBytes_seq {a b c : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) :
    RoomBytes a (b.toNat - a.toNat) ∗ RoomBytes b (c.toNat - b.toNat)
      ⊢ RoomBytes a (c.toNat - a.toNat) := by
  have hlt : c.toNat < 2 ^ 64 := c.isLt
  have hsum : (b.toNat - a.toNat) + (c.toNat - b.toNat) = c.toNat - a.toNat := by omega
  rw [← hsum, roomBytes_split a _ _ (by omega), add_sub_toNat_self hab]
  exact Entails.refl _

/-- Owned bytes between two addresses are a span. -/
theorem memRegion_span (a b : BitVec 64) :
    memRegion a (b.toNat - a.toNat) ⊢ RoomBytes a (b.toNat - a.toNat) :=
  memRegion_entails_roomBytes a _

/-- The waypoints are in order, and the last one is at or below the end. -/
def AddrChain : BitVec 64 → List (BitVec 64) → BitVec 64 → Prop
  | a, [], rt => a.toNat ≤ rt.toNat
  | a, b :: bs, rt => a.toNat ≤ b.toNat ∧ AddrChain b bs rt

/-- One span per step of the chain. -/
def RoomChain : BitVec 64 → List (BitVec 64) → BitVec 64 → SepProp
  | a, [], rt => RoomBytes a (rt.toNat - a.toNat)
  | a, b :: bs, rt => RoomBytes a (b.toNat - a.toNat) ∗ RoomChain b bs rt

@[simp] theorem roomChain_nil (a rt : BitVec 64) :
    RoomChain a [] rt = RoomBytes a (rt.toNat - a.toNat) := rfl

@[simp] theorem roomChain_cons (a b rt : BitVec 64) (bs : List (BitVec 64)) :
    RoomChain a (b :: bs) rt = RoomBytes a (b.toNat - a.toNat) ∗ RoomChain b bs rt := rfl

/-- The last waypoint of a chain is at or below its end. -/
theorem AddrChain.le : ∀ {a : BitVec 64} {bs : List (BitVec 64)} {rt : BitVec 64},
    AddrChain a bs rt → a.toNat ≤ rt.toNat
  | _, [], _, h => h
  | _, _ :: _, _, h => Nat.le_trans h.1 h.2.le

/-- **THE TILING**: an ordered chain of spans from `a` to `rt` is the span `[a, rt)`. -/
theorem roomChain_span : ∀ {a : BitVec 64} {bs : List (BitVec 64)} {rt : BitVec 64},
    AddrChain a bs rt → RoomChain a bs rt ⊢ RoomBytes a (rt.toNat - a.toNat)
  | _, [], _, _ => Entails.refl _
  | a, b :: bs, rt, h => by
    rw [roomChain_cons]
    exact entails_trans (sepConj_mono_right (roomChain_span h.2)) (roomBytes_seq h.1 h.2.le)

/-! ## The pieces a caller actually holds -/

/-- A read-only word record as the span its words cover: `[a, a + 8 * ws.length)` written between two
addresses, which is how the caller meets it. -/
theorem roomBytes_of_words64RO_span (a b : BitVec 64) (ws : List (BitVec 64))
    (hb : b.toNat - a.toNat = 8 * ws.length) (hw : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄ᵣ* ws) ⊢ RoomBytes a (b.toNat - a.toNat) := by
  rw [hb]; exact roomBytes_of_words64RO a ws hw

/-- **Three pieces in a row**, the shape of an exit that spent two records: written out so that a caller with
three pieces needs no `RoomChain` at all. -/
theorem roomBytes_seq3 {a b c d : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat)
    (hcd : c.toNat ≤ d.toNat) :
    RoomBytes a (b.toNat - a.toNat) ∗ RoomBytes b (c.toNat - b.toNat) ∗ RoomBytes c (d.toNat - c.toNat)
      ⊢ RoomBytes a (d.toNat - a.toNat) :=
  roomChain_span (bs := [b, c]) ⟨hab, hbc, hcd⟩

/-- **Six pieces in a row**, the shape of `ib_check_block`'s lower span: the bool tables, the two chunks of
the frozen shape record, `ib_reduce_members`' leftover, the frozen pass record, and the tables' leftover. -/
theorem roomBytes_seq6 {a b c d e f g : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat)
    (hcd : c.toNat ≤ d.toNat) (hde : d.toNat ≤ e.toNat) (hef : e.toNat ≤ f.toNat)
    (hfg : f.toNat ≤ g.toNat) :
    RoomBytes a (b.toNat - a.toNat) ∗ RoomBytes b (c.toNat - b.toNat) ∗
        RoomBytes c (d.toNat - c.toNat) ∗ RoomBytes d (e.toNat - d.toNat) ∗
        RoomBytes e (f.toNat - e.toNat) ∗ RoomBytes f (g.toNat - f.toNat)
      ⊢ RoomBytes a (g.toNat - a.toNat) :=
  roomChain_span (bs := [b, c, d, e, f]) ⟨hab, hbc, hcd, hde, hef, hfg⟩

/-- **Four pieces in a row.** -/
theorem roomBytes_seq4 {a b c d e : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat)
    (hcd : c.toNat ≤ d.toNat) (hde : d.toNat ≤ e.toNat) :
    RoomBytes a (b.toNat - a.toNat) ∗ RoomBytes b (c.toNat - b.toNat) ∗
        RoomBytes c (d.toNat - c.toNat) ∗ RoomBytes d (e.toNat - d.toNat)
      ⊢ RoomBytes a (e.toNat - a.toNat) :=
  roomChain_span (bs := [b, c, d]) ⟨hab, hbc, hcd, hde⟩

end X86WP.Heap
