import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M4a.Env
import ConLecheX86.M4b.Ovl
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.View

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-! ## Word fields -/

/-! ## The constant record -/

/-! ## The image -/

section Acc
variable [XHost]

end Acc

/-! ## The overlay entries and OVLMAP -/

def nw (us : List (BitVec 32)) (n : Nat) : Nat := fld (u64At us (n + 4)) 0 32

namespace Laid

open_if_ns ConLecheX86.Prove.Env.Laid
end Laid

/-! ## The relation -/

/-- **The bytes stand for the environment view `V` over the store `st`** (arena units `img.us`). -/
structure EnvRep (st : Store) (V : EnvV) (img : StoreImg2) (e : ConLecheX86.Prove.Env.EnvImg) : Prop where
  et_pos : 1 ≤ e.et
  et_le : e.et ≤ e.ews.length
  /-- word offsets are u32. -/
  ews_cap : e.ews.length < 2 ^ 32
  rt_le : e.rt ≤ e.rws.length
  eb_geom : 0 < e.eb.toNat ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64
  rb_geom : 0 < e.rb.toNat ∧ e.rb.toNat + 8 * e.rws.length < 2 ^ 64
  /-- the overlay entry area does not wrap either: the third
  of the three area facts, read by `law_ovlRead`, where it was the
  explicit hypothesis `hob` until this field. Its discharge is where `eb_geom`'s and `rb_geom`'s is. -/
  ob_geom : 0 < e.ob.toNat ∧ e.ob.toNat + 8 * e.ows.length < 2 ^ 64
  rb_eb : (e.rb - e.eb).toNat % 8 = 0
  ows_len : e.ows.length = 2 * ConLecheX86.Prove.Env.COVL
  mws_len : e.mws.length = ConLecheX86.Prove.Env.SLOTS
  rws_len : e.rws.length = ConLecheX86.Prove.Env.RECW
  off_len : e.off.length = V.base.consts.size
  off_pos : ∀ (k o : Nat), e.off[k]? = some o → 0 < o
  off_mono : e.off.Pairwise (· < ·)
  crec : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o → ConLecheX86.Prove.Env.CRecOK e.ews e.et o c
  /-- a name node's word: 0 iff not declared; declaration number `k + 1` means the word is `off[k]`. -/
  word : ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) →
    (st.declOf h = 0 ↔ nw img.us h = 0) ∧ ∀ k : Nat, st.declOf h = k + 1 → e.off[k]? = some (nw img.us h)
  /-- a nonzero declaration number belongs to a NAME node (M4a's `EnvOK.word`; so a node made later has number 0). -/
  decl_name : ∀ (h : Handle), st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v)
  /-- the model's OWN: constant `k`'s name has declaration number `k + 1` (installs run on fresh names). -/
  own_decl : ∀ (k : Nat) (c : CInfoH), V.base.consts[k]? = some c → st.declOf c.cv.name = k + 1
  /-- NAME (sa-table 22:4x): the declaration number of a name node is that of the constant OF THAT NAME (the name
  word alone is not injective on handles; `pushConst` writes only `c.cv.name`'s entry). -/
  name : ∀ (h : Handle) (v : NodeN) (k : Nat) (c : CInfoH), st.node? h = some (.n v) → st.declOf h = k + 1 →
    V.base.consts[k]? = some c → c.cv.name = h
  /-- TILE: the CRECs tile ENV in install order by their size words; the last one ends at `et`. -/
  tile : ∀ (k o : Nat), e.off[k]? = some o → o + ConLecheX86.Prove.Env.crecSize e.ews o = (e.off[k + 1]?).getD e.et
  /-- OWN: every prefix CREC is its own name's. -/
  own : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o → nw img.us c.cv.name = o
  /-- TABLES: the tables in install order are those of the IND CRECs with c5 ≠ 0. -/
  tables : V.base.tables.toList = (List.range V.base.consts.size).filterMap (ConLecheX86.Prove.Env.tableOfK V e.ews e.off)
  tables_in : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o → ConLecheX86.Prove.Env.kindOf e.ews o = 4 →
    ConLecheX86.Prove.Env.c5Of e.ews o ≠ 0 → ConLecheX86.Prove.Env.c5Of e.ews o + ConLecheX86.Prove.Env.tableWords (fld (e.ews.getD (ConLecheX86.Prove.Env.c5Of e.ews o) 0) 32 32) ≤ e.et
  n_le : e.n ≤ ConLecheX86.Prove.Env.COVL
  ovl_len : V.ovl.length = e.n
  /-- entry `j` (oldest first) decodes at its record offset: `V.ovl = [c_{N-1}, ..., c_0]`. -/
  ovl : ∀ (j : Nat) (c : CInfoH), V.ovl.reverse[j]? = some c → ConLecheX86.Prove.Env.CRecOK e.rws e.rt (ConLecheX86.Prove.Env.entOff e j) c
  map : e.mws = ConLecheX86.Prove.Env.mapAt e e.n
  probe : ∀ j, j < e.n → ConLecheX86.Prove.Env.entSlot e j < ConLecheX86.Prove.Env.SLOTS ∧ ConLecheX86.Prove.Env.ProbeEnd (ConLecheX86.Prove.Env.mapAt e j) (ConLecheX86.Prove.Env.entName e j) (ConLecheX86.Prove.Env.entSlot e j) ∧
    ConLecheX86.Prove.Env.entPrev e j = (ConLecheX86.Prove.Env.mapAt e j).getD (ConLecheX86.Prove.Env.entSlot e j) 0
  /-- NAME-WORD-PREFIX: every overlay name is a NAME node (not 0) with a zero name word. -/
  fresh : ∀ j, j < e.n → ConLecheX86.Prove.Env.entName e j ≠ 0 ∧ nw img.us (ConLecheX86.Prove.Env.entName e j) = 0 ∧
    ∃ v, st.node? (ConLecheX86.Prove.Env.entName e j) = some (.n v)
  laid : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o →
    ConLecheX86.Prove.Env.Laid.LaidOut e.ews o c
  /-- ENV's reserved word 0 has a zero low half (`entry_layout` zeroes ENV; no install writes below `et`'s
  first value 1). -/
  w0 : ConLecheX86.Prove.Env.u32At e.ews 0 0 = 0
  /-- a theorem CREC's c2 high half is 0 (`env_install_thm.s`: `c2 = cv.type | 0`; `CRecOK` reads only the low
  half, `KindAt`'s `thmInfo` arm only the kind byte). -/
  thm0 : ∀ (k o : Nat), e.off[k]? = some o → ConLecheX86.Prove.Env.kindOf e.ews o = 3 → ConLecheX86.Prove.Env.u32At e.ews (o + 2) 1 = 0

/-! ## What a lookup returns -/

end ConLecheX86.F2.Prove.Env
