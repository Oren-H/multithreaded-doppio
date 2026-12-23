import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.Iota.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

/-- **`inOut` owns no read-only chunk** (`wpS_callIX_lend`'s `hout` for `inSig FA nd`, whose `out` is `inOut`). -/
theorem inOut_noRO (x : InA) (cs : List CInfoH) (s : MachineData) (rt rt' : BitVec 64) :
    SepProp.NoRO (inOut x cs s rt rt') := by
  refine SepProp.NoRO.sepExists fun dws => SepProp.NoRO.sepExists fun rws =>
    SepProp.NoRO.sepExists fun W => ?_
  repeat (first
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact SepProp.NoRO.memRegion _ _
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.pure _) ?_
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) ?_
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) ?_)

/-- It is exactly the `hout` the lending call rule of `ibXC` asks for. -/
example [XHost] (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) :
    ∀ (a : InA) (v : List CInfoH) (s : MachineData) (rt rt' : BitVec 64),
      SepProp.NoRO ((inSig FA nd).out a v s rt rt') :=
  inOut_noRO

/-- **`ib_install_prefix`' `out` owns no read-only chunk** (`wpS_callIW_lend`'s `hout` for `ipSig nd`; the
contract is `installPrefixIC`). -/
theorem ipOut_noRO [XHost] (nd : Nat) (a : IpA) (v : EnvT) (s : MachineData) (rt rt' : BitVec 64) :
    SepProp.NoRO ((ipSig nd).out a v s rt rt') :=
  SepProp.NoRO.pure _

/-- An address and two offsets. -/
theorem wr_ofs_add (o : BitVec 64) (c d : Nat) :
    o + BitVec.ofNat 64 c + BitVec.ofNat 64 d = o + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The cells of an append are the two runs.** -/
theorem words64_append (a : BitVec 64) : ∀ (xs ys : List (BitVec 64)),
    (a ↦₆₄* (xs ++ ys)) = (a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys)
  | [], _ => by
    simp only [List.nil_append, pointsToWords64_nil, emp_sepConj, List.length_nil, Nat.mul_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  | x :: xs, ys => by
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons,
      words64_append (a + 8#64) xs ys, sepConj_assoc]
    have e : a + 8#64 + BitVec.ofNat 64 (8 * xs.length)
        = a + BitVec.ofNat 64 (8 * (x :: xs).length) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wr_ofs_add,
        show 8 + 8 * xs.length = 8 * (x :: xs).length from by simp only [List.length_cons]; omega]
    rw [e]

theorem wrLay_cells : ∀ (W : WR) (base : BitVec 64) (ws : List (BitVec 64)),
    WRLay base W ws → (base ↦₆₄* ws) = WRCells W
  | [], base, ws, h => by
    obtain rfl : ws = [] := h
    simp [WRCells]
  | (a, es) :: rest, base, ws, h => by
    obtain ⟨rfl, tl, rfl, hrest⟩ := h
    rw [words64_append, WRCells, wrLay_cells rest _ tl hrest]

end ConLecheX86.Prove.F11.Blk
