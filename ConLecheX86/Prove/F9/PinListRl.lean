import ConLecheX86.Prove.F9.PinListOk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreImg StoreImgOK HotCells ArenaOK StoreCells)
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F9.PinLinkOk (LAt HAt DispForm)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Exh (exh)

namespace ConLecheX86.Prove.F9.PinList

/-- Rule `j` of a `RulesAt` list: its rhs word. -/
theorem w48_rulesAt_get : ∀ {ws : List (BitVec 64)} {p : Nat} {rs : List RecRuleH}, RulesAt ws p rs →
    ∀ {j : Nat} (hj : j < rs.length), (ws.getD (p + 2 * j + 1) 0#64).toNat = rs[j].rhs
  | _, _, [], _, _, hj => by simp at hj
  | ws, p, ru :: rs, ⟨_, _, h3, _, h5⟩, j, hj => by
    cases j with
    | zero => simpa using h3
    | succ j =>
      have := w48_rulesAt_get h5 (j := j) (by simp at hj; omega)
      rw [List.getElem_cons_succ, show p + 2 * (j + 1) + 1 = p + 2 + 2 * j + 1 by omega]
      exact this

/-- The pinned rule `j` of a REC record: its rhs slot decodes. -/
theorem w48_prhs {st : Store} {hs : List (BitVec 32)} {b : Nat} {c : ConstantInfo} (hP : PinAt st hs b c)
    (h3 : sl hs b = 3) {j : Nat} (hj : j < sl hs (b + 9)) :
    ∃ e, st.decodeE (sl hs (b + 10 + 8 * j + 5)) = some e := by
  have hk := hP.kind
  have hf := hP.fields
  cases c with
  | recInfo cv mi rp isK rules =>
    obtain ⟨-, -, -, h9, hr⟩ := hf
    rw [h9] at hj
    exact ⟨_, (hr j hj).rhs⟩
  | _ => rw [h3] at hk; simp [kindCode] at hk

/-- `rbx + 16 j`: word `m + 2 j` of BLOCK (the base the code's displaced loads of rule `j` fold to). -/
theorem w48_lat_sh {b bb : BitVec 64} {m j : Nat} (hb : LAt b bb m) (hj : j < 2 ^ 32) :
    LAt (b + BitVec.ofNat 64 j <<< 4) bb (m + 2 * j) := by
  constructor
  rw [hb.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- `r12 + 32 j`: slot `p + 8 j` of H. -/
theorem w48_hat_mul {d a : BitVec 64} {p j : Nat} (hd : HAt d a p) (hj : j < 2 ^ 32) :
    HAt (d + BitVec.ofNat 64 j * 32#64) a (p + 8 * j) := by
  constructor
  rw [hd.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul]
  omega

theorem w48_lat_add {b a : BitVec 64} {o : Nat} (hb : LAt b a o) (c : Nat) :
    b + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (8 * o + c) := by
  rw [hb.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem w48_hat_add {b a : BitVec 64} {o : Nat} (hb : HAt b a o) (c : Nat) :
    b + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (4 * o + c) := by
  rw [hb.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem w48_u32_idx {ws : List (BitVec 64)} {o o' a b : Nat} (h : o + a / 2 = o' + b / 2) (h2 : a % 2 = b % 2) :
    u32At ws o a = u32At ws o' b := by
  simp only [u32At_def, h, h2]

theorem w48_hi_rule (ws : List (BitVec 64)) (m j : Nat) : hi32 ws (m + 4 + 2 * j) = u32At ws (m + 2 * j) 9 := by
  show u32At ws (m + 4 + 2 * j) 1 = _
  exact w48_u32_idx (by omega) (by omega)

theorem w48_lat_rule {b bb : BitVec 64} {m j : Nat} (hb : LAt b bb m) (hj : j < 2 ^ 32) :
    LAt (b + BitVec.ofNat 64 j <<< 4 + 32#64) bb (m + 4 + 2 * j) := by
  constructor
  rw [hb.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem w48_hat_rule {d a : BitVec 64} {p j : Nat} (hd : HAt d a p) (hj : j < 2 ^ 32) :
    HAt (d + BitVec.ofNat 64 j * 32#64 + 40#64) a (p + 10 + 8 * j) := by
  constructor
  rw [hd.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul]
  omega

theorem w48_lat_next {b bb : BitVec 64} {m v : Nat} (hb : LAt b bb m) (hv : v < 2 ^ 32) :
    LAt (BitVec.setWidth 64 (BitVec.ofNat 32 v) <<< 4 + b + 32#64) bb (m + 4 + 2 * v) := by
  constructor
  rw [hb.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth]
  omega

theorem w48_hat_next {d a : BitVec 64} {p : Nat} (hd : HAt d a p) : HAt (d + 128#64) a (p + 32) := by
  constructor
  rw [hd.eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem w48_succ64 (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable [XHost]

end ConLecheX86.Prove.F9.PinList
