import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.MkLetCode2
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.Core2
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.F2.Prove.Store.MkLetHdr2
import ConLecheX86.Hand.F2.FvrHigh
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86Text.F2
import ConLecheX86.M1.LinkInternAux
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.FixLemmas2
import ConLecheX86.F2.Store.LetMiss2
import ConLecheX86.F2.Prove.Store.BehindLet
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLet
open_if_ns ConLecheX86.Prove.Store.MkLet ConLecheX86.Prove.Store ConLecheX86.Prove

open ConLecheX86.F2.Prove.Store.BehindLet (placeL)

variable [XHost]

/-- The node of the call. -/
abbrev Args.node (x : Args) : Node := .e (.letE x.ty x.v x.b)
/-- The slot the probe is at after `d` steps. -/
abbrev Args.slotAt (x : Args) (d : Nat) : Nat := x.g.walk (x.g.home x.node) d
/-- The youngest child. -/
abbrev Args.y (x : Args) : Nat := max (max x.ty x.v) x.b

/-- The let does not stand behind its youngest child. -/
def Args.NotBehind (x : Args) : Prop := ∀ h, x.st.node? h = some x.node → ¬ LetBehind x.st h x.node

/-- The arena after the first writes of a maker: the padding unit at the old top is 0, the top is the new node's end. -/
def Args.img1 (x : Args) : StoreImg2 :=
  { x.img with us := x.img.us.set x.img.top 0#32, top := x.img.top + x.img.top % 2 + 8 }

inductive Cut | entry | chk (n : Node) | tab | probe (d : Nat) | miss (d : Nat) | new (n : Node) | node (g' : GenImg)

/-- What the routine keeps from its entry on: the frame, the three children, the first two in one word. -/
def KeepRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec.toNat = x.ty ∧ s.regs.rsi.toBitVec.toNat = x.v ∧ s.regs.rdx.toBitVec.toNat = x.b ∧
  s.regs.r8.toBitVec = genW1 x.node ∧ mkLetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8

/-- What holds at the probe head after `d` probes: every earlier probe met an occupied slot holding another node. -/
def ProbeRegs (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  KeepRegs x t s ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.node) ∧ s.regs.r9.toBitVec = x.g.base ∧
  s.regs.rax.toBitVec.toNat = 8 * x.slotAt d ∧ d < x.g.n ∧
  (∀ e, e < d → x.g.slot (x.slotAt e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (x.slotAt e)) ≠ some x.node) ∧ x.NotBehind

/-- The youngest child's node, of a kind that a let may stand behind. -/
def YoungAt (x : Args) (n : Node) : Prop := x.st.node? x.y = some n ∧ (n.small = true ∨ n.isLet = true)

def Finish (x : Args) (g' : GenImg) : Prop :=
  g'.base = x.g.base ∧ g'.lg = x.g.lg ∧ x.img.top + x.img.top % 2 + 8 ≤ x.img.us.length ∧
  ∀ w : BitVec 64, HdrOK w x.node (hdrOf x.st x.node) (x.st.resOf x.node) → FvrW w x.img.us x.node →
    ∃ st', x.st.intern2 x.node = some (x.img.top + x.img.top % 2, st') ∧ StoreImgOK2 st' (fixImg2 x.img x.node w) ∧
      GenOKx st' g' ∧ PayloadOK2 st' (fixImg2 x.img x.node w).us

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_mk_let" | .chk _ => "st_mk_let__chk" | .tab => "st_mk_let__tab" | .probe _ => "st_mk_let__probe"
    | .miss _ => "st_mk_let__miss" | .new _ => "st_mk_let__new" | .node _ => "st_mk_let__node"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkLetC.args x s ∧ mkLetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .chk n => fun s => KeepRegs x t s ∧ YoungAt x n ∧ s.regs.rcx.toBitVec.toNat = placeL x.y n ∧
        ((x.y + n.units) % 2 = 1 → x.img.us.getD (x.y + n.units) 0#32 = 0#32)
    | .tab => fun s => KeepRegs x t s ∧ x.NotBehind
    | .probe d => ProbeRegs x t d
    | .miss d => fun s => ProbeRegs x t d s ∧ x.g.slot (x.slotAt d) = 0#64
    | .new n => fun s => KeepRegs x t s ∧ YoungAt x n ∧ x.st.top ≤ placeL x.y n
    | .node g' => fun s => KeepRegs x t s ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.node) ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 (x.img.top + x.img.top % 2) ∧ Finish x g'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkLetC.pre x t.noMem ∗ R))
    | .node g' => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img1 ∗ GenCells t.regs.r14.toBitVec g') ∗ R))
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .chk _ => fun _ => 2 ^ 63
    | .tab => fun _ => 2 ^ 62
    | .probe d => fun _ => x.g.n - d + 2
    | .miss _ => fun _ => 1
    | .new _ => fun _ => 1
    | .node _ => fun _ => 0

/-- A live handle lies inside the arena and below `2^32`. -/
theorem kid_bound {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  have h5 := hok.limit
  omega

/-- The key words in the registers: `rsi << 32 | rdi` and `rdx` as T_GEN's `genW1`, `genW3` of the node. -/
theorem let_keys {x : Args} {di si dx : BitVec 64} (hdi : di.toNat = x.ty) (hsi : si.toNat = x.v)
    (hdx : dx.toNat = x.b) (ht : x.ty < 2 ^ 32) (hv : x.v < 2 ^ 32) (hb : x.b < 2 ^ 32) :
    si <<< 32 ||| di = genW1 x.node ∧ dx = genW3 x.node := by
  refine ⟨key_regs hdi hsi ht hv, ?_⟩
  show dx = pack x.b 0
  apply BitVec.eq_of_toNat_eq
  rw [pack_toNat hb (by decide), hdx]
  omega

theorem mkLetC_pre (x : Args) (t : MachineData) :
    mkLetC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g) := rfl

/-- `rax` at the first probe: the home slot's byte offset. -/
theorem rax0 {v : Node} {g : GenImg} (h1 : 1 ≤ g.lg) (h2 : g.lg ≤ 56) :
    (genH64 v >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - g.lg)))))).toNat &&& 63) &&& 18446744073709551608#64).toNat =
      8 * g.walk (g.home v) 0 := by
  rw [shamt8 h1 h2, home8 _ _ h1 h2, GenImg.walk, Nat.add_zero, Nat.mod_eq_of_lt (GenImg.home_lt _ _ h1 h2)]

omit [XHost] in
/-- A node with tag 8 is a `letE` node: four words. -/
theorem tag8_words {v : Node} (h : tagOf v = 8) : v.words = 4 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [tagOf, Node.words]

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem mk_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    mkLetC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
/-- The slot word the miss block writes: the new handle in the high half, the hash in the low half. -/
theorem slot_word (v : Node) {h : Nat} (hh : h < 2 ^ 32) :
    BitVec.ofNat 64 h <<< 32 ||| BitVec.ofNat 64 (hash32 v) = slotWord v h := by
  have h32 := hash32_lt v
  unfold slotWord
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show hash32 v < 2 ^ 64 by omega)]
  have e := Nat.shiftLeft_add_eq_or_of_lt h32 h
  rw [Nat.shiftLeft_eq] at e ⊢
  rw [Nat.mod_eq_of_lt (show h * 2 ^ 32 < 2 ^ 64 by omega), ← e]
  have : h * 2 ^ 32 + hash32 v < 2 ^ 64 := by omega
  omega

/-- A return of `st_mk_let`: what the contract's outcome asks, from the result and the memory. -/
theorem mk_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (g' : GenImg) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.mkLetE2 x.ty x.v x.b = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧
      GenOKx st' g' ∧ PayloadOK2 st' img'.us ∧ Grow2 x.img img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg ∧
      (∀ w ∈ [2], Fresh02 x.img img' st.regs.rax.toBitVec.toNat w) ∧ Pad02 x.img img' st.regs.rax.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ R)) :
    mkLetC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mkLetC, GenMadePost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro hres)))

omit [XHost] in
/-- The tag byte compare at a unit: `setWidth 8 u = n` is `u % 256 = n`. -/
theorem tag8_iff {u : BitVec 32} {n : Nat} (hn : n < 2 ^ 8) :
    BitVec.setWidth 8 u = BitVec.ofNat 8 n ↔ u.toNat % 256 = n := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    simpa using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    simpa using h

omit [XHost] in
/-- The header word the miss block builds in `r11d` from the three kids' header units is
`hdrLet` of their 64-bit header views. -/
theorem hdrLet_units (a b c h : BitVec 32) :
    hdrLet (a.setWidth 64) (b.setWidth 64) (c.setWidth 64) h =
      BitVec.setWidth 64 ((((a ||| b ||| c) &&& 3840#32 ||| rngLet a b c) ||| h) ||| 8#32) := by
  have e : ∀ u : BitVec 32, (u.setWidth 64).setWidth 32 = u := fun u => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := u.isLt
    omega
  simp only [hdrLet, e]

omit [XHost] in
/-- `ecx` after the two `cmovb`: the youngest child, zero-extended. -/
theorem max3_reg {x y z : BitVec 64} {a b c : Nat} (hx : x.toNat = a) (hy : y.toNat = b) (hz : z.toNat = c)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64
      (if (if (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = true then BitVec.setWidth 32 y else BitVec.setWidth 32 x).ult
          (BitVec.setWidth 32 z) = true then BitVec.setWidth 32 z
        else if (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = true then BitVec.setWidth 32 y
          else BitVec.setWidth 32 x)).toNat = max (max a b) c := by
  have h1 : (BitVec.setWidth 32 x).toNat = a := by rw [BitVec.toNat_setWidth, hx, Nat.mod_eq_of_lt ha]
  have h2 : (BitVec.setWidth 32 y).toNat = b := by rw [BitVec.toNat_setWidth, hy, Nat.mod_eq_of_lt hb]
  have h3 : (BitVec.setWidth 32 z).toNat = c := by rw [BitVec.toNat_setWidth, hz, Nat.mod_eq_of_lt hc]
  have h12 : (if (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = true then BitVec.setWidth 32 y
      else BitVec.setWidth 32 x).toNat = max a b := by
    rw [BitVec.ult_eq_decide, h1, h2]
    simp only [decide_eq_true_eq]
    split
    · rw [h2, Nat.max_eq_right (by omega)]
    · rw [h1, Nat.max_eq_left (by omega)]
  generalize (if (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = true then BitVec.setWidth 32 y
      else BitVec.setWidth 32 x) = m at h12 ⊢
  by_cases hlt : max a b < c
  · have e : m.ult (BitVec.setWidth 32 z) = true := by rw [BitVec.ult_eq_decide, h12, h3]; exact decide_eq_true hlt
    rw [ite_eq_left e, BitVec.toNat_setWidth, h3, Nat.max_eq_right (Nat.le_of_lt hlt)]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide))
  · have e : ¬ m.ult (BitVec.setWidth 32 z) = true := by rw [BitVec.ult_eq_decide, h12, h3]; simpa using hlt
    rw [ite_eq_right e, BitVec.toNat_setWidth, h12, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.max_lt.mpr ⟨ha, hb⟩) (by decide))

omit [XHost] in
/-- The youngest child is live. -/
theorem young_live {st : Store} {a b c : Nat} (ha : (st.decodeE a).isSome) (hb : (st.decodeE b).isSome)
    (hc : (st.decodeE c).isSome) : ∃ n, st.node? (max (max a b) c) = some n := by
  have h : ∀ {i : Nat}, (st.decodeE i).isSome → ∃ n, st.node? i = some n := fun hi => (live_of_decodeE hi).imp' (fun v => .e v) (fun _ hv => hv)
  rcases Nat.le_total (max a b) c with h1 | h1
  · rw [Nat.max_eq_right h1]; exact h hc
  · rw [Nat.max_eq_left h1]
    rcases Nat.le_total a b with h2 | h2
    · rw [Nat.max_eq_right h2]; exact h hb
    · rw [Nat.max_eq_left h2]; exact h ha

end ConLecheX86.F2.Prove.Store.MkLet
