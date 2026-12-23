import ConLecheX86.Prove.F10.FrMainREC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16 ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs biInitC BiCells HCells RoCells HRel NameW2 boolW)
open ConLecheX86.Prove.F10.ResetIds (frResetC IdsRoom)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderImg OrderCells OrderAcc ofOrder nflag KeyFlags)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMain (b0 b1 b1f b2 b3 code code_eq_text)

variable [XHost]

omit [XHost] in
/-- A record of kind byte 6 is an IND record, its block at `w3`. -/
theorem rk_ind {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {r : DeclH}
    (h : DeclAt ws top w0 w1 w2 w3 r) (h6 : w0.toNat % 256 = 6) :
    ∃ block nP, r = .indDecl block nP ∧ BlockAt ws top w3.toNat block := by
  have ht := h.tag
  cases r <;> simp only [declTag] at ht <;> first | omega | exact ⟨_, _, rfl, h.2.2.1⟩

omit [XHost] in
/-- A record whose kind byte is not 6 is `KeyOK`. -/
theorem rk_keyOK_ne {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {r : DeclH}
    (h : DeclAt ws top w0 w1 w2 w3 r) (hne : w0.toNat % 256 ≠ 6) : KeyOK r := by
  have ht := h.tag
  cases r <;> first | trivial | (simp only [declTag] at ht; omega)

omit [XHost] in
/-- An IND record whose block header has `nT ≠ 0` is `KeyOK`. -/
theorem rk_keyOK_ind {ws : List (BitVec 64)} {top o : Nat} {block : List CInfoH} {nP : Nat}
    (hb : BlockAt ws top o block) (hnt : (ws.getD o 0#64).toNat % 2 ^ 16 ≠ 0) :
    KeyOK (.indDecl block nP) := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hw, hkind, -, -⟩ := hb
  have hnT : nT ≠ 0 := by
    intro h0; apply hnt; rw [hw, h0]; omega
  have h0 : 0 < block.length := by omega
  have hk : ciKind block[0] = 1 := by
    rw [hkind 0 h0]; split
    · rfl
    · exact absurd (Nat.pos_of_ne_zero hnT) ‹_›
  show (firstType block).isSome
  match block, h0, hk with
  | c :: _, _, hk => cases c <;> simp_all [ciKind, firstType]

end ConLecheX86.Prove.F10.FrMainC16
