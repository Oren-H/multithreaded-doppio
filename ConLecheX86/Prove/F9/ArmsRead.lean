import ConLecheX86.Prove.F9.ArmsBase
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells RecAt DeclAt CVAt LpsAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

namespace ConLecheX86.Prove.F9.Arms

/-- A u32 at byte `o` of DECL record `k`'s word `j` (`movl 8(%rbx)`: `j = 1, o = 0`; `movl 12(%rbx)`: `j = 1, o = 4`). -/
theorem rd_decl32 {Q F : SepProp} {db : BitVec 64} {dw : List (BitVec 64)} (h : Q ⊢ (db ↦₆₄* dw) ∗ F)
    (k j o : Nat) (hj : 4 * k + j < dw.length) (ho : o + 4 ≤ 8) {addr : BitVec 64}
    (haddr : addr = db + BitVec.ofNat 64 (8 * (4 * k + j)) + BitVec.ofNat 64 o) :
    MemRd (Satisfies Q) addr .W32 (((dw.getD (4 * k + j) 0#64) >>> (8 * o)).setWidth 32) :=
  haddr ▸ MemRd.of_words64_word (w := .W32) h ho hj

/-- A byte at byte `o` of DECL record `k`'s word `j` (`movzbl 1(%rax)`: `j = 0, o = 1`). -/
theorem rd_decl8 {Q F : SepProp} {db : BitVec 64} {dw : List (BitVec 64)} (h : Q ⊢ (db ↦₆₄* dw) ∗ F)
    (k j o : Nat) (hj : 4 * k + j < dw.length) (ho : o + 1 ≤ 8) {addr : BitVec 64}
    (haddr : addr = db + BitVec.ofNat 64 (8 * (4 * k + j)) + BitVec.ofNat 64 o) :
    MemRd (Satisfies Q) addr .W8 (((dw.getD (4 * k + j) 0#64) >>> (8 * o)).setWidth 8) :=
  haddr ▸ MemRd.of_words64_word (w := .W8) h ho hj

theorem lo32_toNat (w : BitVec 64) : ((w >>> (8 * 0)).setWidth 32).toNat = w.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]

theorem hi32_toNat (w : BitVec 64) : ((w >>> (8 * 4)).setWidth 32).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem byte1_toNat (w : BitVec 64) : ((w >>> (8 * 1)).setWidth 8).toNat = w.toNat / 256 % 256 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

section Fresh

variable [XHost]

/-- **`check_constant_val`'s first test, read back**: `checkConstantValAt` rejects on
`(V.findV st cv.name).isSome` before it does anything else, so an `.ok` says the name was NOT found at the view
it ran on. -/
theorem fresh_of_ccv {C : CoreI} {K : ColdI C} {V : EnvV} {cv : CValH} {aO aR aS : Bool}
    {σ σ' : DS C} {u : Unit} (h : liftC C (checkConstantValAt C K V cv aO aR aS) σ = .ok (u, σ')) :
    (V.findV (C.store σ.core) cv.name).isSome = false := by
  cases hf : (V.findV (C.store σ.core) cv.name).isSome with
  | false => rfl
  | true =>
    exfalso
    unfold liftC checkConstantValAt at h
    simp only [hf, if_true] at h
    exact absurd h (by simp)

/-- A miss at the view IS the table's `declared = false`: `findV` is the overlay first and then the base's
`findH`, and `declared` is that `findH`'s `isSome`. -/
theorem declared_of_findV {st : Store} {V : EnvV} {n : Handle}
    (h : (V.findV st n).isSome = false) : V.base.declared st n = false := by
  unfold EnvV.findV at h
  split at h
  · exact absurd h (by simp)
  · exact h

theorem declared_of_decl {st st' : Store} {E : EnvT} {n : Handle} (hd : st'.decl = st.decl) :
    E.declared st' n = E.declared st n := by
  unfold EnvT.declared EnvT.findH Store.declOf
  rw [hd]

theorem installFresh_of_ccv {A : ArmsI} {x : AArgs A RecK} {V : EnvV} {cv : CValH} {aO aR aS : Bool}
    {σ σ0 : DS A.C} {u : Unit}
    (hccv : liftC A.C (checkConstantValAt A.C A.K V cv aO aR aS) σ = .ok (u, σ0))
    (hbase : V.base = σ.env) (henv : x.σ.env = σ.env)
    (hdecl : (A.C.store x.σ.core).decl = (A.C.store σ.core).decl)
    (hname : ∀ c : CInfoH, installCI x.a.r = some c → c.cv.name = cv.name) :
    InstallFresh A x := by
  intro c hci
  have h0 : σ.env.declared (A.C.store σ.core) cv.name = false := by
    have := declared_of_findV (fresh_of_ccv hccv)
    rwa [hbase] at this
  rw [henv, hname c hci, declared_of_decl hdecl]
  exact h0

end Fresh

end ConLecheX86.Prove.F9.Arms
