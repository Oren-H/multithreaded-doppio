import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.Prove.Walk.InstRevStable
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3a.WalkLinkBase

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoP

/-! ## The node at a handle -/

theorem node_at {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {E : Expr}
    (hd : st.decodeE h = some E) :
    ∃ v, st.viewE? h = some v ∧ fld (hdrAt img.us h) 0 8 = tagOf (.e v) ∧
      FieldsOK2 img.us h (.e v) ∧ h + (Node.e v).units ≤ img.us.length ∧ 2 ≤ h ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := live_of_decodeE (st := st) (h := h) (by rw [hd]; rfl)
  have hv' : st.viewE? h = some v := by simp only [Store.viewE?, hv]
  obtain ⟨ht, hf, h2, hu, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv'
  exact ⟨v, hv', ht, hf, hu, h2, h32⟩

/-- The tag byte of a header unit, as the stepper leaves `cmpb $n, %al` after `movl 0(%r15,%r,4), %eax`
(`al` = the low byte of the zero-extended unit), compared with a literal. -/
theorem tag_of_eq {us : List (BitVec 32)} {j : Nat} {v : NodeE} {n : Nat} (hn : n < 256)
    (ht : fld (hdrAt us j) 0 8 = tagOf (.e v))
    (h : (BitVec.setWidth 64 (us.getD j 0#32)).setWidth 8 = BitVec.ofNat 8 n) : tagOf (.e v) = n := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e
  simp only [fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at ht
  rw [show (0#32 : BitVec 32) = 0 from rfl] at e
  have hl := (us.getD j 0).isLt
  have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  rw [Nat.mod_eq_of_lt (by omega : (us.getD j 0).toNat < 2 ^ 64)] at e ht
  omega

theorem tag_of_ne {us : List (BitVec 32)} {j : Nat} {v : NodeE} {n : Nat} (hn : n < 256)
    (ht : fld (hdrAt us j) 0 8 = tagOf (.e v))
    (h : ((BitVec.setWidth 64 (us.getD j 0#32)).setWidth 8 == BitVec.ofNat 8 n) = false) : tagOf (.e v) ≠ n := by
  intro e
  have : (BitVec.setWidth 64 (us.getD j 0#32)).setWidth 8 = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at ht
    rw [show (0#32 : BitVec 32) = 0 from rfl]
    have hl := (us.getD j 0).isLt
    have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
    rw [Nat.mod_eq_of_lt (by omega : (us.getD j 0).toNat < 2 ^ 64)] at ht ⊢
    omega
  rw [this] at h
  simp at h

/-! ## The cutoff: the 16-bit compare `cmpw %bp, 2(%r15,%c,4); jbe` -/

/-- The range field of the header unit of a node that decodes is the store's `lbr`. -/
theorem hdr_lbr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr}
    (hd : st.decodeE c = some E) : (img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 = st.lbr c := by
  obtain ⟨ent, hent⟩ := ConLecheX86.Prove.Walk.nodes_of_decodeE hd
  have hh := (hok.arena.node c ent hent).1.lbr
  simp only [fld, hdrAt, BitVec.toNat_setWidth] at hh
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  have hl := (img.us.getD c 0).isLt
  rw [Nat.mod_eq_of_lt (by omega : (img.us.getD c 0).toNat < 2 ^ 64)] at hh
  rw [hh]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

/-- The 16-bit range field as the stepper reads it (`(unit >>> 16).setWidth 16`, the load of 2 bytes at byte 2 of
the unit: `MemRd.of_words32_unitU` with `o = 2`). -/
theorem rng16_toNat (u : BitVec 32) : ((u >>> 16).setWidth 16).toNat = u.toNat / 2 ^ 16 % 2 ^ 16 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The depth's low 16 bits, below the saturation. -/
theorem bp16_toNat {r : BitVec 64} {d : Nat} (hr : r.toNat = d) (hdl : d < satLbr) :
    (r.setWidth 16).toNat = d := by
  simp only [satLbr] at hdl
  rw [BitVec.toNat_setWidth, hr]
  omega

/-- The cutoff compare taken (`range16 ≤ bp16`: `bp16.ult range16 = false`): the child is cut. -/
theorem cut_of_jbe {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr}
    (hd : st.decodeE c = some E) {d : Nat} (hdl : d < satLbr) {r : BitVec 64} (hr : r.toNat = d)
    (h : (r.setWidth 16).ult ((img.us.getD c 0#32 >>> 16).setWidth 16) = false) :
    lbrCut st c d = true := by
  rw [lbrCut_of_lt hdl, ← hdr_lbr hok hd]
  simp only [BitVec.ult, decide_eq_false_iff_not, rng16_toNat, bp16_toNat hr hdl] at h
  simp only [decide_eq_true_eq]
  omega

/-- Not taken (`range16 > bp16`): the child is walked. -/
theorem nocut_of_jbe {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr}
    (hd : st.decodeE c = some E) {d : Nat} (hdl : d < satLbr) {r : BitVec 64} (hr : r.toNat = d)
    (h : (r.setWidth 16).ult ((img.us.getD c 0#32 >>> 16).setWidth 16) = true) :
    lbrCut st c d = false := by
  rw [lbrCut_of_lt hdl, ← hdr_lbr hok hd]
  simp only [BitVec.ult, decide_eq_true_eq, rng16_toNat, bp16_toNat hr hdl] at h
  simp only [decide_eq_false_iff_not]
  omega

/-! ## The children of a node, read as units -/

/-- A child read as one unit (`movl c(%r15,%rbx,4), %edi`), zero-extended into the 64-bit register. -/
theorem kid_val {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a :=
  ConLecheX86.F2.Prove.F5.HLB.unit_val hf ha

/-- The two units of a packed word (a let node's type and value, a projection's name and structure). -/
theorem pack_units {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b :=
  ConLecheX86.F2.Prove.F5.HLB.u64At_pack h ha hb

/-! ## The inline probe of T_APP's home slot (`inst_rev_m.s`) -/

/-- **A hit at the home slot** (`cmpl %r12d, 4(%r15,%rax,4); jne; cmpl %edi, 8(%r15,%rax,4); jne` both not taken):
an occupied slot whose node's units h+1, h+2 are `f`, `a` is the node `app f a`, so `mkApp2` returns it and leaves
the store unchanged. The empty slot (`0`) never matches: unit 1 holds 0 (`ArenaOK2.unit1`) and a decodable `f` is
at least 2. -/
theorem home_hit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {i : Nat} (hi : i < img.tapp.n)
    {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) (hf2 : 2 ≤ f)
    (hk1 : img.us.getD (img.tapp.slot i + 1) 0 = BitVec.ofNat 32 f)
    (hk2 : img.us.getD (img.tapp.slot i + 2) 0 = BitVec.ofNat 32 a) :
    st.mkApp2 f a = some (img.tapp.slot i, st) := by
  have hs : img.tapp.slot i ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, hok.arena.unit1] at hk1
    have e := congrArg BitVec.toNat hk1
    simp at e
    omega
  exact mkApp2_hit hok.wf (HotOKx.hit_app2 hok.wf hok.arena hok.tapp hi hs hf ha hk1 hk2)

/-! ## The walk memo along a store extension -/

/-- A slot predicate of `inst_rev` that holds at `st` holds at every well-formed extension. -/
theorem revSlot_ext {q : ConLecheX86.F2.Prove.Walk.Rest} {args : Array Handle} {As : Array Expr} {n : Nat} (hn : n ≤ args.size) {st st' : Store}
    (hwf : st.WF2) (hwf' : st'.WF2) (ha : ArgsDec st args As) (hx : Ext st st') {key : BitVec 64}
    {res : BitVec 32} (h : ConLecheX86.F2.Prove.Walk.RevSlot q args n st key res) :
    ConLecheX86.F2.Prove.Walk.RevSlot q args n st' key res := by
  intro e d k hkey he hd hk
  obtain ⟨E, hE, hs⟩ := h e d k hkey he hd hk
  refine ⟨E, decodeE_ext hx hE, ?_⟩
  split at hs
  · rename_i ho
    rw [ite_eq_left ho]
    exact q.ext hs ⟨E, hE⟩ hwf hwf' hx
  · rename_i ho
    rw [ite_eq_right ho]
    obtain ⟨hdl, hcut, hkn, hs⟩ := hs
    exact ⟨hdl, by rw [ConLecheX86.F2.Prove.Walk.lbrCut_ext hx hE]; exact hcut, hkn,
      ConLecheX86.F2.Prove.Walk.StableAt.ext hn hkn hwf.toWF ha hE hs hwf'.toWF hx⟩

theorem memo_ext {q : ConLecheX86.F2.Prove.Walk.Rest} {args : Array Handle} {As : Array Expr} {n : Nat} (hn : n ≤ args.size) {st st' : Store}
    (hwf : st.WF2) (hwf' : st'.WF2) (ha : ArgsDec st args As) (hx : Ext st st') {gen : BitVec 32}
    {ws : List (BitVec 64)} (hm : ConLecheX86.F2.Prove.Walk.MemoInv q args n st gen ws) :
    ConLecheX86.F2.Prove.Walk.MemoInv q args n st' gen ws :=
  ConLecheX86.Prove.Walk.MemoOK.mono hm fun _ _ h => revSlot_ext hn hwf hwf' ha hx h

/-- The size of the argument array is the number of argument cells. -/
theorem args_size {V : Tables2} (x : ConLecheX86.F2.Prove.Walk.GoArgs V) : x.args.size = x.vs.length := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args]

/-- The argument `j` from the cursor: `args[n - 1 - j]` is cell `n - 1 - j`. -/
theorem args_get {V : Tables2} (x : ConLecheX86.F2.Prove.Walk.GoArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

end ConLecheX86.F2.Prove.Walk.GoP
