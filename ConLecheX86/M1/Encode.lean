module

public import ConLecheX86.M1.Store

@[expose] public section

namespace ConLecheX86.Model.Store

open ConLeche

/-- Intern a string. -/
def encodeS (st : Store) (x : String) : Option (Handle × Store) := st.internS x

/-- Intern a name, prefix first. -/
def encodeN (st : Store) : Name → Option (Handle × Store)
  | .anonymous => st.mkNAnon
  | .str p x => do
    let (hp, st) ← encodeN st p
    let (hx, st) ← st.encodeS x
    st.mkNStr hp hx
  | .num p k => do
    let (hp, st) ← encodeN st p
    st.mkNNum hp k

/-- Intern a level, children first. -/
def encodeL (st : Store) : Level → Option (Handle × Store)
  | .zero => st.mkLZero
  | .succ u => do
    let (hu, st) ← encodeL st u
    st.mkLSucc hu
  | .max u v => do
    let (hu, st) ← encodeL st u
    let (hv, st) ← encodeL st v
    st.mkLMax hu hv
  | .imax u v => do
    let (hu, st) ← encodeL st u
    let (hv, st) ← encodeL st v
    st.mkLIMax hu hv
  | .param n => do
    let (hn, st) ← st.encodeN n
    st.mkLParam hn

/-- Intern the levels of a list, left to right; the handles in order. -/
def encodeLList (st : Store) : List Level → Option (List Handle × Store)
  | [] => some ([], st)
  | u :: us => do
    let (hu, st) ← st.encodeL u
    let (hs, st) ← encodeLList st us
    some (hu :: hs, st)

/-- Intern a level list. -/
def encodeLs (st : Store) (us : List Level) : Option (Handle × Store) := do
  let (hs, st) ← st.encodeLList us
  st.internLs hs

/-- Intern a term, children first in constructor order. -/
def encodeE (st : Store) : Expr → Option (Handle × Store)
  | .bvar i => st.mkBVar i
  | .fvar idx ty => do
    let (ht, st) ← encodeE st ty
    st.mkFVar idx ht
  | .sort u => do
    let (hu, st) ← st.encodeL u
    st.mkSort hu
  | .const n us => do
    let (hn, st) ← st.encodeN n
    let (hu, st) ← st.encodeLs us
    st.mkConst hn hu
  | .app f a => do
    let (hf, st) ← encodeE st f
    let (ha, st) ← encodeE st a
    st.mkApp hf ha
  | .lam ty b => do
    let (ht, st) ← encodeE st ty
    let (hb, st) ← encodeE st b
    st.mkLam ht hb
  | .forallE ty b => do
    let (ht, st) ← encodeE st ty
    let (hb, st) ← encodeE st b
    st.mkForallE ht hb
  | .letE ty v b => do
    let (ht, st) ← encodeE st ty
    let (hv, st) ← encodeE st v
    let (hb, st) ← encodeE st b
    st.mkLetE ht hv hb
  | .lit (.natVal v) => st.mkNatLit v
  | .lit (.strVal x) => do
    let (hx, st) ← st.encodeS x
    st.mkStrLit hx
  | .lit (.byteArrayVal b) => do
    let (hb, st) ← st.internB b
    st.mkByteLit hb
  | .proj s i e => do
    let (hs, st) ← st.encodeN s
    let (he, st) ← encodeE st e
    st.mkProj hs i he

end ConLecheX86.Model.Store
