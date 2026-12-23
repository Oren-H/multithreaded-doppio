import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.FlushCone.Cap16.StepPromoteWalk
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M2.ResOK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.Prove.Cap16

variable [XHost]

/-- **The persistent part is untouched**: every node below `sb` reads back as it did. The same conjunct as
`capPromote_keeps_low`'s first, at the scratch base instead of at
`P`. NOTE (the page's G7): the body bounds `h` by `st.top`, NOT by `sb`; the parameter `sb` is unused and stays
only for the callers' spelling, so `KeepsBelow st st' sb` reads "every node of `st` is kept", whatever `sb`. -/
def KeepsBelow (st st' : Store) (sb : Nat) : Prop :=
  ∀ h : Handle, 1 ≤ h → h < st.top → st'.nodes[h]? = st.nodes[h]?

def PackedKeep (st st' : Store) : Prop := st.Packed → st'.Packed

omit [XHost] in
theorem PackedKeep.refl (st : Store) : PackedKeep st st := id

omit [XHost] in
theorem PackedKeep.trans {st st1 st2 : Store} (h1 : PackedKeep st st1) (h2 : PackedKeep st1 st2) :
    PackedKeep st st2 := fun h => h2 (h1 h)

omit [XHost] in
/-- **The intern twin**: an intern keeps the store packed. -/
theorem PackedKeep.intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) : PackedKeep st st' :=
  fun hp => ConLecheX86.Link.intern_packed hwf hp hi

structure Promoted (src st st' : Store) (sb : Nat) (h h' : Handle) : Prop where
  wf : st'.WF
  ext : ConLecheX86.Model.Store.Ext st st'
  keeps : KeepsBelow st st' sb
  /-- The store stays packed (D3, beside `keeps`; the second head). -/
  packed : PackedKeep st st'
  grows : ConLecheX86.Link.Kept.Grows st st'
  live : h' < st'.top
  agree : ConLecheX86.Cap16.denoteAgree src st' h h'

/-- **Two promotions in a row.** The middle store drops out: the persistent part is kept by both, so it is
kept by the composition. -/
theorem Promoted.trans {src st st1 st2 : Store} {sb h h1 h2 : Handle}
    (h01 : Promoted src st st1 sb h h1) (h12 : Promoted st1 st1 st2 sb h1 h2) :
    Promoted src st st2 sb h h2 :=
  { wf := h12.wf
    ext := h01.ext.trans h12.ext
    keeps := fun k hk1 hk2 => by rw [h12.keeps k hk1 (Nat.lt_of_lt_of_le hk2 h01.ext.top), h01.keeps k hk1 hk2]
    packed := h01.packed.trans h12.packed
    grows := h01.grows.trans h12.grows
    live := h12.live
    agree := by
      obtain ⟨e1, l1, ls1, n1, s1, b1⟩ := h01.agree
      obtain ⟨e2, l2, ls2, n2, s2, b2⟩ := h12.agree
      exact ⟨by rw [e2, e1], by rw [l2, l1], by rw [ls2, ls1], by rw [n2, n1], by rw [s2, s1], by rw [b2, b1]⟩ }

def PromotedW (src st st' : Store) (sb : Nat) (h h' : Handle) : Prop :=
  (h < sb → h' = h ∧ st' = st) ∧ (sb ≤ h → Promoted src st st' sb h h')

/-- **The read store's nodes are in the same arena word array**, so a caller can read a scratch node's
fields through the cells it owns. `ArenaOK` places every node of `src` in `ws`; `PayloadOK` its payload
words. -/
def ScratchOK (src : Store) (ws sws : List (BitVec 64)) : Prop :=
  src.WF ∧ ArenaOK src (ws ++ sws) ∧ PayloadOK src (ws ++ sws)

/-- **The read store and the makers' store agree below the scratch base**: the promotion builds above the
zone's base and the flush's store is unchanged there (the model's `Pre.low`). -/
def SrcAgree (src st : Store) (sb : Nat) : Prop :=
  ∀ (h : Handle) (ent : Entry), h < sb → src.nodes[h]? = some ent → st.nodes[h]? = some ent

/-- `cap_promote_go`: the guard is its first instruction, so it asks nothing. -/
def needGo : Nat := 0

/-- `cap_promote_kid`: the test, then a TAIL JUMP into `go` -- no push, no call. -/
def needKid : Nat := 0

/-- `cap_promote_field`: `pushq %rdi` and the call (8 + 8), then `go`'s guard. -/
def needField : Nat := 8 + 8 + needGo

/-- `cap_promote_list`: `pushq %rbx`, `pushq %rbp`, the alignment `subq $8, %rsp` and the call. -/
def needList : Nat := 16 + 8 + 8 + needGo

def needFire : Nat := 32 + 8 + 16 + 8 + needKid

/-- `cap_promote_proj`: four pushes, the alignment `subq`, two in the loop, and the call of `kid`. -/
def needProj : Nat := 32 + 8 + 16 + 8 + needKid

/-- `cap_promote_rules`: four pushes, the alignment `subq` and the call of `fire`, which asks `needFire` at
its own entry. -/
def needRules : Nat := 32 + 8 + 8 + needFire

/-- The ghost values of a call of `cap_promote_go` or `cap_promote_kid`: the store with its image, the other
tables' image, the scratch base, and the stack area's lowest byte. The zone words are the state's arena words
here -- `cap_promote` has already set `S_ARENA_TOP` and `S_ARENA_LIMIT` to the zone's (171-174) -- so they
ride inside `img` and need no cell of their own. -/
structure GoArgs (V : Tables) where
  /-- **The store the promotion READS**: the one the flush left, with the scratch tier above `sb`. It is NOT
  the store the makers build in (`st` below), whose top is the promotion zone's: the two differ inside
  `cap_promote` by construction. They agree below the
  scratch base (`SrcAgree`) and the arena words of `src`'s nodes are in the same word array (`ScratchOK`). -/
  src : Store
  /-- The scratch tier's words (`ScratchCells`), read and never written. -/
  sws : List (BitVec 64)
  st : Store
  img : StoreImg
  vi : V.Img
  sb : Nat
  lim : BitVec 64
  lo : BitVec 64
  lr : BitVec 64

/-- **The maker contracts `cap_promote_go` needs**, bundled. Every one of them is an existing statement in the
`mkVC V` form; nothing here is new. -/
structure Makers (V : Tables) : Prop where
  nanon : (mkVC V (fun _ _ _ => True) (fun st _ => st.mkNAnon) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_nanon")
  lzero : (mkVC V (fun _ _ _ => True) (fun st _ => st.mkLZero) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_lzero")
  app : (mkVC V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkApp t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_app")
  lam : (mkVC V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkLam t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_lam")
  pi : (mkVC V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkForallE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_pi")
  bvar : (mkBVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_bvar")
  fvar : (mkFVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  sort : (mkSortVC V).Meets 0 (Kraken.Labels.label! "st_mk_sort")
  const : (mkConstVC V).Meets 0 (Kraken.Labels.label! "st_mk_const")
  letE : (mkLetVC V).Meets 0 (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets 0 (Kraken.Labels.label! "st_mk_proj")
  natLit : ∀ lr : BitVec 64, (mkNatLitVC V lr).Meets 0 (Kraken.Labels.label! "st_mk_natlit")
  strLit : ∀ lr : BitVec 64, (mkStrLitVC V lr).Meets 0 (Kraken.Labels.label! "st_mk_strlit")
  lsucc : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  lmax : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  limax : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")
  lparam : (mkLParamVC V).Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  nstr : (mkNStrVC V).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  nnum : (mkNNumVC V).Meets 0 (Kraken.Labels.label! "st_mk_nnum")
  llist : ∀ hs : List (BitVec 32), (mkLListVC V hs).Meets 0 (Kraken.Labels.label! "st_mk_llist")
  bignat : ∀ (lr : BitVec 64) (ls : List (BitVec 64)),
    (mkBigNatVC V lr ls).Meets 0 (Kraken.Labels.label! "st_mk_bignat")
  internStr : ∀ y : String, (internStrVC V y).Meets 0 (Kraken.Labels.label! "st_intern_str")
  /-- **The names' declaration words**, which `st_mk_const` and `st_mk_proj` ask in their `need` at the store the children's promotions left. `Promoted` does
  not carry it, so it is read off the `V.ok` that `kid`'s post gives: a law of the table, not of the walk. -/
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK st img.ws
  payload : ∀ st img vi, V.ok st img vi → PayloadOK st img.ws

end ConLecheX86.Prove.Cap16
