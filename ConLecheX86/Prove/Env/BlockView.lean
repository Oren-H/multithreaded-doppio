import ConLecheX86.Prove.Env.BlockFold
import ConLecheX86.Prove.Store.Acc

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl isLit litByte natB strB dcl)

namespace ConLecheX86.Prove.Env.Block

/-! ## The block in ENV -/

/-- The word after the last of `n` CRECs from word `o`. -/
def chainEnd (ews : List (BitVec 64)) : Nat → Nat → Nat
  | o, 0 => o
  | o, n + 1 => chainEnd ews (o + crecSize ews o) n

/-- The block's projection tables in install order: those of its IND CRECs whose c5 is not 0. -/
def blockTabs (ews : List (BitVec 64)) (offs : List Nat) (L : List CInfoH) : List ProjTableH :=
  (List.range L.length).filterMap fun i =>
    match L[i]?, offs[i]? with
    | some c, some o => if kindOf ews o = 4 ∧ c5Of ews o ≠ 0 then some (tableAt ews (c5Of ews o) c) else none
    | _, _ => none

/-- **The block's CRECs in ENV** (made by F11's `ib_install_prefix` at `S_ENV_TOP` before the call): the chain from
`j0` by the size words, CREC `i` decoding to `L[i]` with every word it reads below `et`, its table inside, the last
one ending at `et`. -/
structure BlockAt (ews : List (BitVec 64)) (et j0 : Nat) (L : List CInfoH) : Prop where
  crec : ∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → (chainOffs ews j0 L.length)[i]? = some o →
    CRecOK ews et o c
  tables_in : ∀ (i o : Nat), (chainOffs ews j0 L.length)[i]? = some o → kindOf ews o = 4 → c5Of ews o ≠ 0 →
    c5Of ews o + tableWords (fld (ews.getD (c5Of ews o) 0) 32 32) ≤ et
  last : chainEnd ews j0 L.length = et
  laid : ∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → (chainOffs ews j0 L.length)[i]? = some o →
    Laid.LaidOut ews o c
  /-- a theorem CREC of the block has a zero c2 high half (`EnvRep.thm0`; a block has no theorem record, so
  its maker gives it by the kind). -/
  thm0 : ∀ (i o : Nat), (chainOffs ews j0 L.length)[i]? = some o → kindOf ews o = 3 → ConLecheX86.Prove.Env.u32At ews (o + 2) 1 = 0

structure Fresh (st : Store) (L : List CInfoH) : Prop where
  names : ∀ c ∈ L, ∃ v, st.node? c.cv.name = some (.n v)
  nodup : (L.map (·.cv.name)).Nodup
  undecl : ∀ c ∈ L, st.declOf c.cv.name = 0

/-- **The table after the block** (M4b's `indArmH`): the installs of `L`, then the tables `Q` appended. -/
def envAfter (wk : Wk) (st : Store) (E : EnvT) (L : List CInfoH) (Q : List ProjTableH) : EnvT :=
  { (instAll wk L (st, E)).2 with tables := (instAll wk L (st, E)).2.tables ++ Q.toArray }

/-- The arena words after the name words of the CRECs at `offs` (the first half of `foldM`). -/
def nwFold (ews : List (BitVec 64)) (ws : List (BitVec 64)) (offs : List Nat) : List (BitVec 64) :=
  offs.foldl (fun ws o => setNW ws (nameAt ews o) o) ws

theorem foldM_fst (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 64)) (lr : BitVec 64)
    (offs : List Nat) : (foldM ews hs ws lr offs).1 = nwFold ews ws offs := by
  induction offs generalizing ws lr with
  | nil => rfl
  | cons o offs ih => exact ih _ _

/-- The H area (`S + 8192 ↦₃₂* hs`, `bi_init`'s post): slot `k.idx` holds `wk.get k`. -/
def WkSlots (hs : List (BitVec 32)) (wk : Wk) : Prop :=
  ∀ k : WkN, (hs.getD k.idx 0#32).toNat = wk.get k

/-- The byte `S_LIT_RES` (byte 0 of the word at `S + 704`): bit 0 the store's `natRes`, bits 1 and 2 its `strRes` (a
string literal's flag and a byte array literal's). -/
def LitView (st : Store) (lr : BitVec 64) : Prop :=
  lr.toNat % 2 ^ 8 = st.natRes.toNat + 2 * st.strRes.1.toNat + 4 * st.strRes.2.toNat

/-- The fifteen literal names are name nodes of the store. -/
def WkLitNames (st : Store) (wk : Wk) : Prop :=
  ∀ i ∈ litSlots, ∀ k : WkN, k.idx = i → ∃ v, st.node? (wk.get k) = some (.n v)

end ConLecheX86.Prove.Env.Block
