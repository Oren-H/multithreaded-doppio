import Lean
import ConLecheX86.Hand.PinTie.ScanItems
import ConLecheX86.Hand.PinTie.Slices

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Model.Pins

/-- The bytes of an ASCII literal, by the array's list. -/
def litK (s : String) : List UInt8 := s.toUTF8.data.toList

theorem litK_eq : litK = lit := by
  funext s
  exact (toList_eq s.toUTF8).symm

/-- The string that a list of bytes encodes; bytes below 128 are its characters. -/
def strOfK (bs : List UInt8) : Option String :=
  if bs.all (· < 128) then some (String.ofList (bs.map fun b => Char.ofNat b.toNat))
  else String.fromUTF8? ⟨bs.toArray⟩

/-- A byte below 128 is the encoding of its character. -/
theorem utf8EncodeChar_ascii : ∀ b : UInt8, b < 128 → String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  decide +kernel

theorem utf8Encode_ascii : ∀ {bs : List UInt8}, bs.all (· < 128) = true →
    (bs.map fun b => Char.ofNat b.toNat).flatMap String.utf8EncodeChar = bs
  | [], _ => rfl
  | b :: bs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.flatMap_cons, utf8EncodeChar_ascii b h.1, utf8Encode_ascii h.2,
      List.singleton_append]

theorem strOfK_eq (bs : List UInt8) : strOfK bs = String.fromUTF8? ⟨bs.toArray⟩ := by
  unfold strOfK
  split
  · next h =>
    have hb : (String.ofList (bs.map fun b => Char.ofNat b.toNat)).toByteArray = ⟨bs.toArray⟩ := by
      rw [String.toByteArray_ofList, List.utf8Encode, utf8Encode_ascii h]
    have hv : (ByteArray.mk bs.toArray).IsValidUTF8 := by
      rw [← hb]
      exact String.isValidUTF8 _
    unfold String.fromUTF8?
    rw [dite_eq_left hv]
    congr 1
    exact String.toByteArray_inj.mp hb
  · rfl

/-- `strBody` with `strOfK` for the closing quote's decode. -/
def strBodyK (acc : List UInt8) : List UInt8 → Option (String × List UInt8)
  | x :: xs =>
    if x == 34 then (strOfK acc.reverse).map fun s => (s, xs)
    else if strByte x then strBodyK (x :: acc) xs
    else none
  | [] => none

theorem strBodyK_eq : strBodyK = strBody := by
  funext acc xs
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [strBodyK, strBody, strOfK_eq, ih]

/-! ## The scanner with the two functions as parameters -/

namespace ScanParam

open Lean Elab Command Meta

/-- The name of the copy of the definition `u`. -/
def paramName (u : Lean.Name) : Lean.Name :=
  (u.replacePrefix `ConLecheX86.Model.Pins `ConLecheX86.Hand.PinTie).replacePrefix `ConLecheX86.Hand.PinTie
    `ConLecheX86.Hand.PinTie.P

def known (li sb : Lean.Expr) (env : Environment) (n : Lean.Name) : Option Lean.Expr :=
  let u := (privateToUserName? n).getD n
  let nn := paramName u
  if nn != u && env.contains nn then some (mkApp2 (.const nn []) li sb) else none

/-- Copy `n` with the parameters `li`, `sb` for `lit`, `strBody`; the replacement of the constant `n`. -/
partial def visit (li sb : Lean.Expr) (n : Lean.Name) :
    StateT (Std.HashMap Lean.Name (Option Lean.Expr)) MetaM (Option Lean.Expr) := do
  if n == ``lit then return some li
  if n == ``strBody then return some sb
  if let some r := (← get).get? n then return r
  if let some r := known li sb (← getEnv) n then return some r
  modify (·.insert n none)
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return none
  let some i := env.getModuleIdxFor? n | return none
  if ![`ConLecheX86.M6.PinsScan, `ConLecheX86.Hand.PinTie.ScanItems].contains env.header.moduleNames[i.toNat]! then return none
  let mut σ : Std.HashMap Lean.Name Lean.Expr := {}
  for c in d.value.getUsedConstants do
    if let some e ← visit li sb c then σ := σ.insert c e
  if σ.isEmpty then return none
  unless d.levelParams.isEmpty do throwError "#scan_param: {n} has universe parameters"
  let v := d.value.replace fun | .const c _ => σ.get? c | _ => none
  let u := (privateToUserName? n).getD n
  let nn := paramName u
  let v ← mkLambdaFVars #[li, sb] v
  let t ← mkForallFVars #[li, sb] d.type
  addDecl (.defnDecl { name := nn, levelParams := [], type := t, value := v, hints := d.hints, safety := .safe })
  let r := mkApp2 (.const nn []) li sb
  modify (·.insert n (some r))
  return some r

/-- `#scan_param f thm`: `P.f` and the definitions under it, and `thm : P.f lit strBody = f`. -/
elab "#scan_param " f:ident thm:ident : command => liftTermElabM do
  let fn ← realizeGlobalConstNoOverload f
  let tl ← inferType (.const ``lit [])
  let ts ← inferType (.const ``strBody [])
  withLocalDeclD `li tl fun li =>
    withLocalDeclD `sb ts fun sb => do
      let (r, _) ← (visit li sb fn).run {}
      unless r.isSome do throwError "#scan_param: {fn} uses neither function"
  let l := mkApp2 (.const (paramName fn) []) (.const ``lit []) (.const ``strBody [])
  let r : Lean.Expr := .const fn []
  let α ← inferType r
  addDecl (.thmDecl { name := (← getCurrNamespace) ++ thm.getId, levelParams := [], type := mkApp3 (.const ``Eq [1]) α l r,
                      value := mkApp2 (.const ``Eq.refl [1]) α r })

end ScanParam

#scan_param scanIt scanIt_param
#scan_param chunkL chunkL_param

/-- The scanner on items, over the twins. -/
noncomputable def scanItK : Nat → List It → Option PDump := P.scanIt litK strBodyK

/-- The entries of a run of entry lines, over the twins. -/
noncomputable def chunkK : List UInt8 → Option (List PEnt) := P.chunkL litK strBodyK

/-- **The twin is the scanner on items.** -/
theorem scanItK_eq : scanItK = scanIt := by
  rw [← scanIt_param, scanItK, litK_eq, strBodyK_eq]

/-- **The twin is the reading of a run.** -/
theorem chunkK_eq : chunkK = chunkL := by
  rw [← chunkL_param, chunkK, litK_eq, strBodyK_eq]

/-! ## The readings of the pieces, one after the other -/

theorem tok_nil : TokOK [] := True.intro

theorem tok_lns {b : List UInt8} {ls : Lines} {ts : List Tok} (h : splitLines b = some ls) (ht : TokOK ts) :
    TokOK (.lns b ls :: ts) := ⟨h, ht⟩

theorem tok_ents {b : List UInt8} {es : List PEnt} {ts : List Tok} (h : chunkK b = some es) (ht : TokOK ts) :
    TokOK (.ents b es :: ts) := ⟨by rw [← chunkK_eq]; exact h, ht⟩

/-- **The scanner's value on a dump, from its pieces, over the twins.** -/
theorem scan_of_toksK {N : Nat} {ts : List Tok} {bs : List UInt8} {d : PDump} (hb : bytesOf ts = bs)
    (hok : TokOK ts) (h : scanItK N (itemsOf ts) = some d) : scanDumpL bs = some d := by
  rw [← hb]
  exact scan_of_toks hok (by rw [← scanItK_eq]; exact h)

end ConLecheX86.Hand.PinTie
