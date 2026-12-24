import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (LpsAt)

namespace ConLecheX86.Prove.F11

/-! ## Liveness -/

/-- A live node of the store, of any kind (a name, a level, a list, an expression). -/
def LiveN (st : Store) (h : Handle) : Prop := (st.nodes[h]?).isSome

theorem LiveN.ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveN st h) : LiveN st' h := by
  unfold LiveN at hl ⊢
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.nodes h e he]
  rfl

/-- The common data of a constant is live: its name a node, its type an expression node. -/
def CVLive (st : Store) (cv : CValH) : Prop := LiveN st cv.name ∧ LiveE st cv.type

theorem CVLive.ext {st st' : Store} {cv : CValH} (hx : st.Ext st') (h : CVLive st cv) : CVLive st' cv :=
  ⟨h.1.ext hx, h.2.ext hx⟩

/-! ## The BLOCK words (read; handed over and back) -/

/-- The BLOCK area's words at `bb`. -/
structure Blk where
  bb : BitVec 64
  bw : List (BitVec 64)
  top : Nat

abbrev Blk.cells (b : Blk) : SepProp := b.bb ↦₆₄ᵣ* b.bw

/-- Its access fact: readable (it is read only). -/
abbrev Blk.acc [XHost] (b : Blk) : Prop := RdOK b.bb (8 * b.bw.length)

/-- A level-parameter list of BLOCK at the address `L`: `L = bb + 8 l`, `LpsAt bw top l lps`. -/
def Blk.LpsL (b : Blk) (L : BitVec 64) (lps : List Handle) : Prop :=
  ∃ l, L = b.bb + BitVec.ofNat 64 (8 * l) ∧ LpsAt b.bw b.top l lps

/-! ## `check_constant_val` -/

/-- The ghost arguments of `check_constant_val`: the common data, BLOCK, the list's address, the three flags. -/
structure CcvA where
  cv : CValH
  b : Blk
  L : BitVec 64
  aO : Bool
  aR : Bool
  aS : Bool

variable [XHost]

def ccvSig (nc : Nat) : ISig CcvA Unit where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.cv.name ∧ t.regs.rsi.toBitVec = x.L ∧
    t.regs.rdx.toBitVec.toNat = x.cv.type ∧
    t.regs.rcx.toBitVec.toNat = x.aO.toNat + 2 * x.aR.toNat + 4 * x.aS.toNat ∧
    x.b.LpsL x.L x.cv.lps ∧ CVLive σ.store x.cv ∧ x.b.top ≤ x.b.bw.length ∧
    (σ.store.decodeN x.cv.name).isSome ∧ ∀ n ∈ x.cv.lps, (σ.store.decodeN n).isSome
  res _ _ _ := True
  xcells x := x.b.cells
  xacc x := x.b.acc
  need := nc

variable (T : TierI)

/-! ## Small facts the F11 proofs share -/

/-- The room's access facts at a higher top. -/
theorem IbRoomAcc.mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

omit [XHost] in
/-- Two adjacent spans of the room's used part are one. -/
theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by lia
  rw [e, memRegion_split _ _ _ (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := b.isLt; lia

omit [XHost] in
/-- The stack area at a frame of three pushed words, from the loop's `rsp` `r` (the entry's `r + 24`). -/
theorem frame3s {lo r : BitVec 64} (h : lo.toNat + 24 ≤ (r + 24#64).toNat) :
    memRegion lo ((r + 24#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))) := by
  rw [frame3 h]
  have e1 : r + 24#64 - 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]

omit [XHost] in
theorem IGeom.refl (x : KImg T.V) : IGeom T x x :=
  ⟨Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

omit [XHost] in
theorem IGeom.trans {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

end ConLecheX86.Prove.F11
