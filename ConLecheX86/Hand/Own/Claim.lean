module

public import ConLecheX86.Check.Statement2
public import ConLecheX86.M6.Pins
public import ConLecheX86.M4a.NoStr
public import ConLeche.Frontend.Prelude
import ConLeche.Verify.Frontend.Chunks

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Hand.Own.Claim

open ConLeche ConLecheX86.Check
open ConLecheX86.Model (PinsNoStr)

/-- **con-leche's plain checking function accepts `b` at the prelude parsed from `preB` and the pins decoded from
`pb`**, when no term of these pins has a string literal (con-leche's pins have none). -/
def AccOwnB (preB b pb : ByteArray) : Prop :=
  PinsNoStr (ConLecheX86.Model.Pins.pinsOfBuf pb) → ∃ (r1 r : Frontend.ParseResultD) (env : Env),
    Frontend.parseChunks [preB] = .ok r1 ∧
    Frontend.parseChunks [b] = .ok r ∧
    checkDeclsPure .verified (pureOps .verified) (ConLecheX86.Model.Pins.pinsOfBuf pb)
      (Frontend.preparePrelude ⟨r1.decls⟩ r.decls).toList = .ok env

/-- **con-leche's plain checking function accepts `b` at con-leche's own prelude and at the pin list `pins`.** -/
def AccOwnAt (pins : List NatOpPinSet) (b : ByteArray) : Prop :=
  ∃ (pre : Frontend.PreludeIx) (r : Frontend.ParseResultD) (env : Env),
    Frontend.builtinPreludeE = .ok pre ∧
    Frontend.parseChunks [b] = .ok r ∧
    checkDeclsPure .verified (pureOps .verified) pins (Frontend.preparePrelude pre r.decls).toList = .ok env

/-- One chunk's concatenation is the chunk. -/
theorem concatBytes_single (b : ByteArray) : Frontend.concatBytes [b] = b := by
  simp [Frontend.concatBytes, ByteArray.append_empty]

/-- **The parse of con-leche's prelude text's UTF-8 is con-leche's built-in prelude.** -/
theorem builtinPreludeE_of_parse {preB : ByteArray} {r1 : Frontend.ParseResultD}
    (hpre : preB = Frontend.builtinPreludeText.toUTF8) (h : Frontend.parseChunks [preB] = .ok r1) :
    Frontend.builtinPreludeE = .ok ⟨r1.decls⟩ := by
  have hb := Frontend.parseChunks_ok_parseBytes h
  rw [concatBytes_single, hpre] at hb
  unfold Frontend.builtinPreludeE Frontend.parseExportD
  rw [hb]
  rfl

/-- **At the prelude bytes of con-leche's prelude text, `AccOwnB` gives the acceptance at con-leche's own prelude.** -/
theorem ownPins_of_accOwnB {preB b pb : ByteArray} (hpre : preB = Frontend.builtinPreludeText.toUTF8)
    (h : AccOwnB preB b pb) (hs : PinsNoStr (ConLecheX86.Model.Pins.pinsOfBuf pb)) :
    AccOwnAt (ConLecheX86.Model.Pins.pinsOfBuf pb) b := by
  obtain ⟨r1, r, env, hr1, hr, henv⟩ := h hs
  exact ⟨⟨r1.decls⟩, r, env, builtinPreludeE_of_parse hpre hr1, hr, henv⟩

/-- **At con-leche's own pin list, `AccOwnAt` is `PureAcceptsOwn`.** -/
theorem accOwnAt_iff_pureAcceptsOwn (b : ByteArray) : AccOwnAt natOpPinSets b ↔ PureAcceptsOwn b :=
  ⟨fun ⟨pre, r, env, hpre, hr, henv⟩ => ⟨pre, hpre, r, env, hr, henv⟩,
    fun ⟨pre, hpre, r, env, hr, henv⟩ => ⟨pre, r, env, hpre, hr, henv⟩⟩

/-- At con-leche's own pin list, `AccOwnAt` gives `PureAcceptsOwn`. -/
theorem pureAcceptsOwn_of_accOwnAt {b : ByteArray} (h : AccOwnAt natOpPinSets b) : PureAcceptsOwn b :=
  (accOwnAt_iff_pureAcceptsOwn b).1 h

/-- **con-leche's plain checking function accepts `b` at con-leche's own prelude and at the pins decoded from
`pb`**, when no term of these pins has a string literal. -/
def AccPins (b pb : ByteArray) : Prop :=
  PinsNoStr (ConLecheX86.Model.Pins.pinsOfBuf pb) → AccOwnAt (ConLecheX86.Model.Pins.pinsOfBuf pb) b

/-- **The pins decoded from `P` are con-leche's own**, and no term of con-leche's pins has a string literal. -/
structure PinsOwn (P : ByteArray) : Prop where
  pins : ConLecheX86.Model.Pins.pinsOfBuf P = natOpPinSets
  noStr : PinsNoStr natOpPinSets

/-- **What a return code claims, at con-leche's own prelude**: an ACCEPT, `AccPins a.b a.pb`; any other code,
nothing. -/
def ClaimOwn (a : CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → AccPins a.b a.pb

/-- At con-leche's prelude bytes, `AccOwnB` gives `AccPins`. -/
theorem accPins_of_accOwnB {preB b pb : ByteArray} (hpre : preB = Frontend.builtinPreludeText.toUTF8)
    (h : AccOwnB preB b pb) : AccPins b pb :=
  ownPins_of_accOwnB hpre h

/-- A code other than ACCEPT claims nothing. -/
theorem claimOwn_of_ne {a : CallArgs} {c : BitVec 64} (hc : c ≠ ACCEPT) : ClaimOwn a c :=
  fun h => absurd h hc

/-- An exit's answer is not ACCEPT: the claim `ClaimOwn` holds and the code is below 4. -/
theorem exit_claimOwn (a : CallArgs) {v : BitVec 64} (hv : v = 1#64 ∨ v = 2#64 ∨ v = 3#64) :
    v.toNat < 4 ∧ ClaimOwn a v := by
  refine ⟨by rcases hv with rfl | rfl | rfl <;> decide, claimOwn_of_ne ?_⟩
  rcases hv with rfl | rfl | rfl <;> decide

end ConLecheX86.Hand.Own.Claim
