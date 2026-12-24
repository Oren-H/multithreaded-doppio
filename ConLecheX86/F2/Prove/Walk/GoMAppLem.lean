import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.Walk.LbrApp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

/-- `shlq $32, %rax; leaq (%rax,%rbx), %r9` is the key `pack f a`: the shifted second result has zero low bits. -/
theorem key_lea {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 + x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64)]
  omega
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-! ## Facts the three regions share -/

omit [XHost] in
/-- The low byte of a unit, zero-extended to 64 bits first or not. -/
theorem af_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

omit [XHost] in
/-- A node whose header unit has the low byte 1 (`cmpb $1, 0(%r15,%r,4); je` taken) is a bound variable. -/
theorem af_tag1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {E : Expr}
    (hd : st.decodeE h = some E) (h1 : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8) :
    ∃ i, st.viewE? h = some (.bvar i) := by
  obtain ⟨v, hv, ht, -, -⟩ := node_at hok hd
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by decide) ht ((af_sw8 _).trans h1))
  exact ⟨i, hv⟩

omit [XHost] in
/-- The argument handles read at an index below their count. -/
theorem af_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

omit [XHost] in
/-- An argument handle decodes. -/
theorem af_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

omit [XHost] in
/-- ZF of `negq q` (the result `-q` is 0) means `q` is 0. -/
theorem af_neg0 {q : BitVec 64} {n : Nat} (hq : q.toNat = n) (h : -q = 0#64) : n = 0 := by
  have e : q = 0#64 := by
    have := congrArg (fun z : BitVec 64 => -z) h
    simpa using this
  subst e
  simpa using hq.symm

/-! ## A call of `st_mk_app_swk` from the app arm's frame -/

/-- **A call of `st_mk_app_swk`** (`mkAppSwkC2`, reservation 0) from the app arm's three-word frame (the room
`dd - 24`): the probe state at the call (`SwkRegs` at probe count `d`) in, `mkAppC2`'s post for `app f a` out. -/
theorem swk_call3 {e : Int64} (hc : MkApp.mkAppSwkC2.Meets 0 e) {dd : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {st : Store} {img : StoreImg2} {f a d : Nat} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : MkApp.SwkRegs { st := st, img := img, f := f, a := a, d := d } s)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (_ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2),
      st.mkApp2 f a = some (s'.regs.rax.toBitVec.toNat, st') → StoreImgOK2 st' img' → Grow2 img img' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := ({ st := st, img := img, f := f, a := a, d := d } : MkApp.SwkArgs)) (D := dd - 24)
    (F := F) htgt hc (by omega) (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open2' (fun st' img' hφ => ?_)
    obtain ⟨hrun, hok', hgr⟩ := hφ
    exact hret s' st' img' hrun hok' hgr
  · intro ra a' s' hends hm'
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-! ## The argument cells -/

omit [XHost] in
/-- The argument cell `i` of the walk's arguments. -/
theorem app_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

omit [XHost] in
/-- An argument decodes in every store the arguments decode in. -/
theorem app_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

/-! ## The zero flag of `negq` and the one 64-bit compare of the probe -/

omit [XHost] in
/-- The zero flag of `negq` on `i - d` (taken): `i - d = 0`. -/
theorem app_neg_zero {i : Nat} {r : BitVec 64} (hrc : (BitVec.ofNat 64 i - r).toNat = i - r.toNat)
    (h : -(BitVec.ofNat 64 i - r) = 0#64) : i - r.toNat = 0 := by
  have hl := (BitVec.ofNat 64 i - r).isLt
  rw [hrc] at hl
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_neg, hrc, BitVec.toNat_ofNat] at e
  omega

omit [XHost] in
/-- The zero flag of `negq` on `i - d` (not taken): `i - d ≠ 0`. -/
theorem app_neg_ne_zero {i : Nat} {r : BitVec 64} (hrc : (BitVec.ofNat 64 i - r).toNat = i - r.toNat)
    (h : (-(BitVec.ofNat 64 i - r) == 0#64) = false) : i - r.toNat ≠ 0 := by
  intro h0
  have e : BitVec.ofNat 64 i - r = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrc, h0]; rfl)
  rw [e] at h
  simp at h

omit [XHost] in
/-- The 64-bit word at the units `h + 1`, `h + 2` equal to the key `pack f a`: the units are `f`, `a`. -/
theorem app_hit_units {us : List (BitVec 32)} {h f a : Nat} {K : BitVec 64} (hK : K = pack f a)
    (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) (hz : u64At us (h + 1) = K) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 a :=
  GoP.pack_units (hz.trans hK) hf ha

omit [XHost] in
/-- The 64-bit word at the units `h + 1`, `h + 2` not equal to the key `pack f a`: the node at `h` is not
`app f a` as the probe reads it. -/
theorem app_notApp {us : List (BitVec 32)} {h f a : Nat} {K : BitVec 64} (hK : K = pack f a) (hf : f < 2 ^ 32)
    (hne : (u64At us (h + 1) == K) = false) : MkApp.NotApp us h f a := by
  rintro ⟨h1, h2⟩
  have e : u64At us (h + 1) = pack f a := u64At_eq_packU h1 h2 hf
  rw [e, hK] at hne
  simp at hne

end ConLecheX86.F2.Prove.Walk.GoM
