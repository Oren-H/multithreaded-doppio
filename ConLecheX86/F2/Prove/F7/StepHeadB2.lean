import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem hb_bv {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
  rw [← h]; simp

omit [XHost] in
theorem hb_nonconst_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 4) : ∀ nm us, v ≠ .const nm us := by
  intro nm us he; subst he; simp [tagOf] at h

omit [XHost] in
theorem hb_const_of_tag {v : NodeE} (h : tagOf (.e v) = 4) : ∃ nm us : Nat, v = .const nm us := by
  cases v <;> simp_all [tagOf]

omit [XHost] in
theorem hb_viewE_const2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Nat}
    (hv : st.viewE? h = some (.const n us)) :
    (∃ v, st.node? n = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      u64At img.us (h + 2) = pack n us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  simp only at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nm, ls, hn, hls, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnn : ∃ v, st.viewN? n = some v := by
    rw [Store.decodeN] at hn
    cases hvn : st.viewN? n with
    | none => rw [hvn] at hn; cases hn
    | some v => exact ⟨v, rfl⟩
  have hll : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hls
    cases hvl : st.viewLs? us with
    | none => rw [hvl] at hls; cases hls
    | some l => exact ⟨l, rfl⟩
  obtain ⟨vn, hvn⟩ := hnn
  obtain ⟨l, hvl⟩ := hll
  have hnd : st.node? n = some (.n vn) := ConLecheX86.Link.node?_of_viewN hvn
  have hld : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hvl
  have hn32 : n < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnd).2
  have hus32 : us < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hld).2
  refine ⟨⟨vn, hnd⟩, ⟨l, hvl⟩, hn32, hus32, ?_⟩
  obtain ⟨ent, he, hnd⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnd] at hf
  exact hf

omit [XHost] in
/-- The two units of a packed pair: `u64At us j = pack n m` gives unit `j` = `n` and unit `j + 1` = `m`. -/
theorem hb_pack_units {us : List (BitVec 32)} {j n m : Nat} (h : u64At us j = pack n m) (hn : n < 2 ^ 32)
    (hm : m < 2 ^ 32) : us.getD j 0#32 = BitVec.ofNat 32 n ∧ us.getD (j + 1) 0#32 = BitVec.ofNat 32 m := by
  have h1 := fld_u64At_loU us j
  have h2 := fld_u64At_hiU us j
  rw [h] at h1 h2
  simp only [ConLecheX86.Prove.Store.fld, pack, BitVec.toNat_ofNat] at h1 h2
  constructor
  · apply BitVec.eq_of_toNat_eq
    show (us.getD j 0).toNat = _
    rw [← h1, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    show (us.getD (j + 1) 0).toNat = _
    rw [← h2, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem hb_viewLs_len2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
    {l : List Handle} (hv : st.viewLs? us = some l) :
    u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ us + (Node.ls l).units ≤ img.us.length ∧
      4 ≤ (Node.ls l).units := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    omega
  refine ⟨hF.1, ?_, hu⟩
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- A level list's length is below `2^33` (as `UnfoldWhnf.viewLs_len_lt2`). -/
theorem hb_viewLs_len_lt2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
    {l : List Handle} (hv : st.viewLs? us = some l) : l.length < 2 ^ 33 := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  rw [hev] at h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h1
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- A constant node takes 8 units. -/
theorem hb_units_const (nm us : Handle) : (Node.e (NodeE.const nm us)).units = 8 := by
  simp [Node.units, Node.small, Node.words]

/-! ## The environment's CREC (8-byte words) -/

/-- The eight state words of the environment's cells. -/
def hb_EnvW (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

theorem hb_crec_split {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (S : BitVec 64) (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    (ha : ConLecheX86.Prove.Env.EnvAcc e) (h : ConLecheX86.Prove.Env.CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ ConLecheX86.Prove.Env.CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) ∧
      ConLecheX86.Prove.Env.EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  have hob : ∀ o : Nat, o < 2 ^ 61 → (BitVec.ofNat 64 o).toNat = o ∧
      BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
    intro o ho
    refine ⟨by simp only [BitVec.toNat_ofNat]; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have := hr.ews_cap
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by omega)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      hb_EnvW S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, hb_EnvW, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by
      have h64 := hr.rb_geom.2
      omega)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      hb_EnvW S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, hb_EnvW, sepConj_assoc]
    ac_rfl

theorem hb_set_rax_rdx {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.rax.toBitVec = a) (hd : s.regs.rdx.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } M) :
    wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd]
  rw [e] at h; exact h

omit [XHost] in
theorem hb_hi32 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) = BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld,
    Nat.shiftRight_eq_div_pow]
  all_goals omega

omit [XHost] in
theorem hb_lo32 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
  all_goals omega

omit [XHost] in
theorem hb_byte1 (w : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8)) = BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 8 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld,
    Nat.shiftRight_eq_div_pow]
  all_goals omega

omit [XHost] in
/-- The kind byte 2 is a definition's. -/
theorem hb_kind_defn {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : ConLecheX86.Prove.Env.CRecOK ws lim o c)
    (hk : ConLecheX86.Prove.Store.fld (ws.getD o 0) 0 8 = 2) : ∃ cv val h, c = .defnInfo cv val h := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | defnInfo cv val h => exact ⟨cv, val, h, rfl⟩
  | axiomInfo _ => simp only [ConLecheX86.Prove.Env.KindAt] at hK; omega
  | thmInfo _ => simp only [ConLecheX86.Prove.Env.KindAt] at hK; omega
  | indInfo _ _ => simp only [ConLecheX86.Prove.Env.KindAt] at hK; omega
  | ctorInfo _ _ _ _ => simp only [ConLecheX86.Prove.Env.KindAt] at hK; omega
  | recInfo _ _ _ _ _ => simp only [ConLecheX86.Prove.Env.KindAt] at hK; omega

omit [XHost] in
/-- The hint byte of a definition's record (`HintAt`): 1 abbrev, 2 regular with word 3 the height, else opaque. -/
theorem hb_hint {w0 w3 : BitVec 64} {h : ReducibilityHint} (hh : ConLecheX86.Prove.Env.HintAt w0 w3 h) :
    (ConLecheX86.Prove.Store.fld w0 8 8 = 1 → h = .abbrev) ∧
      (ConLecheX86.Prove.Store.fld w0 8 8 = 2 → h = .regular w3.toNat) ∧
      (ConLecheX86.Prove.Store.fld w0 8 8 ≠ 1 → ConLecheX86.Prove.Store.fld w0 8 8 ≠ 2 → h = .opaque) := by
  match h, hh with
  | .opaque, hh =>
    have h0 : ConLecheX86.Prove.Store.fld w0 8 8 = 0 := hh
    exact ⟨fun h1 => by exfalso; omega, fun h2 => by exfalso; omega, fun _ _ => rfl⟩
  | .abbrev, hh =>
    have h0 : ConLecheX86.Prove.Store.fld w0 8 8 = 1 := hh
    exact ⟨fun _ => rfl, fun h2 => by exfalso; omega, fun h1 _ => absurd h0 h1⟩
  | .regular k, hh =>
    have h0 : ConLecheX86.Prove.Store.fld w0 8 8 = 2 ∧ w3.toNat = k := hh
    exact ⟨fun h1 => by exfalso; omega, fun _ => by rw [h0.2], fun _ h2 => absurd h0.1 h2⟩

omit [XHost] in
theorem hb_fld8 (w : BitVec 64) (lo : Nat) : ConLecheX86.Prove.Store.fld w lo 8 < 256 := Nat.mod_lt _ (by decide)

omit [XHost] in
theorem hb_byte_eq {x c : Nat} (hx : x < 256) (hc : c < 256) (h : BitVec.ofNat 32 x = BitVec.ofNat 32 c) :
    x = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this; omega

omit [XHost] in
theorem hb_byte_ne {x c : Nat} (h : (BitVec.ofNat 32 x == BitVec.ofNat 32 c) = false) : x ≠ c := by
  intro he; subst he; simp at h

omit [XHost] in
/-- The count of a counted u32 list, read as a zero-extended 32-bit load. -/
theorem hb_count {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat} (h : ConLecheX86.Prove.Env.ListAt ws lim p hs) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD p 0#64)) = BitVec.ofNat 64 hs.length ∧ hs.length < 2 ^ 32 := by
  have h2 : ConLecheX86.Prove.Store.fld (ws.getD p 0#64) 0 32 = hs.length := h.2.1
  refine ⟨by rw [hb_lo32, h2], ?_⟩
  rw [← h2]; exact Nat.mod_lt _ (by decide)

/-- `rcx` written as the value it holds (r_ha's `ha_wpS_rcx`). -/
theorem hb_wpS_rcx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rcx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rcx := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rcx := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

/-- `rsi` written as the value it holds (r_ha's `ha_wpS_rsi`). -/
theorem hb_wpS_rsi {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rsi.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rsi := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rsi := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- A zero-extended unit that holds a number below `2^32`. -/
theorem hb_zext_unit {u : BitVec 32} {m : Nat} (h : u = BitVec.ofNat 32 m) (hm : m < 2 ^ 32) :
    BitVec.setWidth 64 u = BitVec.ofNat 64 m := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem hb_ofNat_lt {m : Nat} (hm : m < 2 ^ 32) : (BitVec.ofNat 64 m).toNat = m := by
  simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- `cmpq`: a count that differs from the 64-bit read at units `J`, `J + 1`. -/
theorem hb_cmpu_ne {us : List (BitVec 32)} {J j a L : Nat} (hJ : J = j) (hw : u64At us j = BitVec.ofNat 64 L)
    (h : (BitVec.ofNat 64 a == u64At us J) = false) : a ≠ L := by
  intro he; subst hJ he; rw [hw] at h; simp at h

omit [XHost] in
/-- `cmpq`: a count equal to the 64-bit read at units `J`, `J + 1`. -/
theorem hb_cmpu_eq {us : List (BitVec 32)} {J j a L : Nat} (hJ : J = j) (hw : u64At us j = BitVec.ofNat 64 L)
    (ha : a < 2 ^ 64) (hL : L < 2 ^ 64) (h : BitVec.ofNat 64 a = u64At us J) : a = L := by
  subst hJ; rw [hw] at h; exact (ofNat64_inj ha hL).mp h

omit [XHost] in
theorem hb_slotsC {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64} {ua : Bool} {hintA : ReducibilityHint} {hA : Nat}
    (hs : SlotsOf [v0, v1, v2, v3, v4, v5, v6, v7] 0 ua hintA hA) {r a6 a7 : BitVec 64} {u : Bool}
    {hint : ReducibilityHint} {hd : Nat} (h1 : r = BitVec.ofNat 64 hd)
    (h6 : u = true → a6 = BitVec.ofNat 64 (hrank hint))
    (h7 : u = true → hrank hint = 1 → a7 = BitVec.ofNat 64 (hht hint)) :
    SlotsOf [v0, r, v2, v3, v4, BitVec.ofNat 64 u.toNat, a6, a7] 0 ua hintA hA ∧
      SlotsOf [v0, r, v2, v3, v4, BitVec.ofNat 64 u.toNat, a6, a7] 1 u hint hd :=
  ⟨hs, h1, rfl, h6, h7⟩

omit [XHost] in
/-- `b`'s unfold flag (slot 5) set to 1: `b`'s slots with the rank, and with the height of a regular hint; `a`'s
slots untouched. -/
theorem hb_slots_set5W {sl : List (BitVec 64)} {ua : Bool} {hintA : ReducibilityHint} {hA : Nat}
    {hint : ReducibilityHint} {hd : Nat} (hlen : sl.length = 8)
    (h0 : SlotsOf sl 0 ua hintA hA) (h1 : SlotsOf sl 1 false hint hd)
    (h6 : sl.getD 6 0#64 = BitVec.ofNat 64 (hrank hint))
    (h7 : hrank hint = 1 → sl.getD 7 0#64 = BitVec.ofNat 64 (hht hint)) :
    (sl.set 5 1#64).length = 8 ∧ SlotsOf (sl.set 5 1#64) 0 ua hintA hA ∧ SlotsOf (sl.set 5 1#64) 1 true hint hd := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  exact ⟨rfl, h0, h1.1, rfl, fun _ => h6, fun _ => h7⟩

omit [XHost] in
theorem hb_byte_eq8 {x c : Nat} (hx : x < 256) (hc : c < 256) (h : BitVec.ofNat 8 x = BitVec.ofNat 8 c) :
    x = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this; omega

/-- `rax` written as the value it holds. -/
theorem hb_wpS_rax {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rax.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rax := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rax := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- `movl 4(%r15,%rax,4), %eax` at an application node `cur = rax`: its function child, unit `cur + 1`. -/
theorem hb_child {us : List (BitVec 32)} {r : BitVec 64} {cur f : Nat} (hr : r.toNat = cur)
    (hf : us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f) (hf32 : f < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 1) 0#32) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
theorem r_hbS (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region
      ((stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) (.hbS sl ua hintA hA φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspb := span_of_viewE hrep.1 hvb
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hb32 : y.a.b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
  xrunH hk
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) == 5#8) = false := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    have hna : ∀ f x, vb ≠ .app f x := fun f x he => notApp_of_tag8 hrep.1.arena hlb h5' f x (by rw [hvb, he])
    xcut (.hbDone sl ua hintA hA φc y.a.b)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, head_self hwf hvb hna, hlb, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) = 5#8 := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    xcut (.hb sl ua hintA hA φc y.a.b)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, rfl, hlb, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlb h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_hb (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region
      ((stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) (.hb sl ua hintA hA φc cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hHA, hSA, hφ, hrep, hacc, f, x, hvc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hfx : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := (fields_of_viewE hrep.1.arena hvc).1
  obtain ⟨hh, hflt, hlf⟩ := head_app hwf hvc
  have hflt' : @LT.lt Nat instLTNat f cur := hflt
  have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlf
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hspf := span_of_viewE hrep.1 hvf
  have hf64 : (BitVec.ofNat 64 f).toNat = f := by simp only [BitVec.toNat_ofNat]; omega
  xstep 2
  refine hb_wpS_rax (v := BitVec.ofNat 64 f) ?_ ?_
  · exact hb_child hax hfx hf32
  xrunH hk
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD f 0#32) = 5#8 := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    xcut (.hb sl ua hintA hA φc f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hh, hlf, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.hbDone sl ua hintA hA φc f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hh).trans (head_self hwf hvf hna), hlf, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_hbDone (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region
      ((stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) (.hbDone sl ua hintA hA φc cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := hb_bv hax
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  xrunH hk
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hnc : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hHB := head_nonconst (fe := y.fe) hhd hvc (hb_nonconst_of_tag hnc)
    obtain ⟨hs0, hs1⟩ : SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 0 ua hintA hA ∧ SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 1 false .opaque cur :=
      hb_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    xcut (.disp (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA false .opaque cur φc)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    · omega
  ·
    have h4 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 4#8›
    rw [hax] at h4
    replace h4 := tag8_eq hrep.1.arena hvc (by decide : 4 < 32) h4
    obtain ⟨nm, us, rfl⟩ := hb_const_of_tag h4
    obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
    obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
    have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
    obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
    have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
    have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hax, hnmu, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hvn
    have hdi4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi]; omega
    have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
    have hSt : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hWr
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]; omega
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14s]
    xrunH hk
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfind, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt her hvn rfl hnz
      obtain ⟨hs0, hs1⟩ : SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 0 ua hintA hA ∧ SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 1 false .opaque cur :=
        hb_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      xcut (.efB (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA φc cur nm us c)
      · refine ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp, hax', rfl, hhd, hlc, hvc, hHA, hs0, hfind, ?_, hφ, hrep, hacc⟩
        refine FoundAt.of ?_
        first | exact hcr | (simp only [hrdi]; exact hcr)
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    ·
      refine wpS_callEnvFind W (F := ?Fr) (by xtgt) hc.find y y.x y.σ φc emp nm ?hmem ?h14 ?h15 ?hrdi ⟨vn, hvn⟩ hrep
        ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h15s, ← h14s]; xent
      case h14 => show s.regs.r14.toBitVec = y.S; rw [h14]; exact hS
      case h15 => exact h15s
      case hrdi => exact hrdi
      case hφ => unfold fuelTop at hφt; omega
      case harea => exact harea'
      case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
      case hret =>
        intro s2 φ' hφ' hfa _ _ _ _
        simp only [afterCall] at hfa ⊢
        have hφ'' : φ' ≤ y.φ := Nat.le_trans hφ' hφ
        cases hfind : y.fe.findV y.σ.store nm with
        | none =>
          simp only [FindAns, hfind] at hfa
          have hHB := head_nodefn (fe := y.fe) hhd hvc (by intro cv val h he; rw [hfind] at he; cases he)
          obtain ⟨hs0, hs1⟩ : SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 0 ua hintA hA ∧ SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 1 false .opaque cur :=
            hb_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          refine hb_set_rax_rdx hfa.1 hfa.2 ?_
          simp only [KAt, KCells, StoreCells2]
          rw [← h15s]
          xrunH hk
          xcut (.disp (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA false .opaque cur φ')
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, rfl, hbx, hbp, hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφ'', hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
          · omega
        | some c =>
          simp only [FindAns, hfind] at hfa
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
          obtain ⟨hs0, hs1⟩ : SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 0 ua hintA hA ∧ SlotsOf (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) 1 false .opaque cur :=
            hb_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          simp only [KAt, KCells, StoreCells2]
          rw [← h15s]
          xrunH hk
          all_goals try (rename_i h0; exact absurd h0 hne0)
          xcut (.efB (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 5 0#64) ua hintA hA φ' cur nm us c)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
                hlb⟩, rfl, hbx, hbp, hax', rfl, hhd, hlc, hvc, hHA, hs0, hfind, FoundAt.of hfa, hφ'', hrep, hacc⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
          all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_efB (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n y R ra t).Region
      ((stepC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) (.efB sl ua hintA hA φc cur nm us c) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hg1, hg5, hhd, hlc, hvc, hHA, hSA, hfind, hfd, hφc, hrep, hacc⟩ := hpre
  have hcr := FoundAt.get hfd
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hv5 : v5 = 0#64 := hg5
  subst hv5
  have hax' : v1 = BitVec.ofNat 64 cur := hg1
  have hax : v1.toNat = cur := by rw [hax']; exact hcur64
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
  obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
  have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
  obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
  have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
  have hus64 : (BitVec.ofNat 64 us).toNat = us := hb_ofNat_lt hus32
  have hL64 : L.length < 2 ^ 64 := Nat.lt_trans (hb_viewLs_len_lt2 hrep.1 hL) (by decide)
  have hlsl : y.σ.store.lsLen? us = some L.length := by
    show (y.σ.store.viewLs? us).map List.length = some L.length
    rw [hL]; rfl
  have hus3 : us + 3 < y.x.img.us.length := by omega
  have hrsi : BitVec.setWidth 64 (y.x.img.us.getD (v1.toNat + 3) 0#32) = BitVec.ofNat 64 us := by
    rw [hax, husu']; exact hb_zext_unit rfl hus32
  obtain ⟨base, ws, lim, o, ob, Rest, hrax, hob, hrdx, hcrec, hlim, hbw, hrd, hsplit⟩ :=
    hb_crec_split y.S hrep.2.2.1.1 hacc.2.2.1 hcr
  have hne := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hcr
  rw [hrax] at hne
  refine hb_set_rax_rdx hrax hrdx ?_
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
  rw [hsplit]
  have hol : o + 6 ≤ lim := hcrec.1
  have hob8 : (ob * 8#64).toNat / 8 = o := by simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hob1 : ob.toNat + 1 = o + 1 := by rw [hob]
  have hpl := hcrec.2.2.1
  obtain ⟨pp, hpp⟩ : ∃ pp, ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 = pp := ⟨_, rfl⟩
  have hpw : pp < ws.length := by
    have h' : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 +
        ConLecheX86.Prove.Env.listWords c.cv.lps.length ≤ lim := hpl.1
    simp only [ConLecheX86.Prove.Env.listWords] at h'; omega
  have hp64 : (BitVec.ofNat 64 pp).toNat = pp := by simp only [BitVec.toNat_ofNat]; omega
  have hix_p : (BitVec.ofNat 64 pp * 8#64).toNat / 8 = pp := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hob3 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hcur3 : v1.toNat + 3 < y.x.img.us.length := by omega
  have hlsb : (BitVec.ofNat 64 us).toNat + 8 / 4 + 1 < y.x.img.us.length := by rw [hus64]; omega
  have hlsb' : (BitVec.ofNat 64 us).toNat + 2 + 1 < y.x.img.us.length := by rw [hus64]; omega
  xrunH hk
  ·
    rename_i hk2
    rw [hob8, byte8] at hk2
    have hnd : ∀ cv val h, c ≠ .defnInfo cv val h := by
      intro cv val h he; subst he
      have h2 : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = 2 := hcrec.2.2.2.2.1
      rw [h2] at hk2; exact absurd hk2 (by decide)
    have hHB := head_nodefn (fe := y.fe) hhd hvc
      (fun cv val h he => hnd cv val h (Option.some.inj (hfind.symm.trans he)))
    obtain ⟨hs0, hs1⟩ : SlotsOf [v0, v1, v2, v3, v4, 0#64, v6, v7] 0 ua hintA hA ∧ SlotsOf [v0, v1, v2, v3, v4, 0#64, v6, v7] 1 false .opaque cur :=
      hb_slotsC (r := v1) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    xcut (.disp [v0, v1, v2, v3, v4, 0#64, v6, v7] ua hintA hA false .opaque cur φc)
    · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
        hlb⟩, rfl, hbx, hbp, hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφc, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
      xsep hm
    · omega
  ·
    rename_i hk2 _ _ hb1 hb2
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1 hb2
    have hb1' := hb_byte_ne hb1
    have hb2' := hb_byte_ne hb2
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.2.2 hb1' hb2'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : [v0, v1, v2, v3, v4, 0#64, v6, v7].set 6 0#64 = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOf sl3 0 ua hintA hA ∧ SlotsOf sl3 1 false .opaque cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank .opaque) ∧
        (hrank ReducibilityHint.opaque = 1 → sl3.getD 7 0#64 = BitVec.ofNat 64 (hht .opaque)) := by
      rw [← hL3]
      have h2 := hb_slotsC (r := v1) (a6 := 0#64) (a7 := v7) (u := false) (hint := .opaque) hSA
        hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun h => absurd h (by decide)⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.disp sl3 ua hintA hA false (ReducibilityHint.opaque) cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, by decide⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hb_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.disp (sl3.set 5 1#64) ua hintA hA true (ReducibilityHint.opaque) cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          by decide⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
  ·
    rename_i hk2 _ _ hb1 hb2
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1 hb2
    have hb2' := hb_byte_eq (hb_fld8 _ 8) (by decide) hb2
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.2.1 hb2'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : ([v0, v1, v2, v3, v4, 0#64, v6, v7].set 6 1#64).set 7
        (ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64) = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOf sl3 0 ua hintA hA ∧
        SlotsOf sl3 1 false (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat)) ∧
        (hrank (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) = 1 →
          sl3.getD 7 0#64 = BitVec.ofNat 64 (hht (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat))) := by
      rw [← hL3]
      have h2 := hb_slotsC (r := v1) (a6 := 1#64)
        (a7 := ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64) (u := false)
        (hint := ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun _ => by rw [hob3]; exact hb_bv rfl⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.disp sl3 ua hintA hA false (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, BitVec.isLt _⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hb_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.disp (sl3.set 5 1#64) ua hintA hA true (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          BitVec.isLt _⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
  ·
    rename_i hk2 _ _ hb1
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1
    have hb1' := hb_byte_eq (hb_fld8 _ 8) (by decide) hb1
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.1 hb1'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : [v0, v1, v2, v3, v4, 0#64, v6, v7].set 6 2#64 = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOf sl3 0 ua hintA hA ∧
        SlotsOf sl3 1 false ReducibilityHint.abbrev cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank .abbrev) ∧
        (hrank ReducibilityHint.abbrev = 1 → sl3.getD 7 0#64 = BitVec.ofNat 64 (hht .abbrev)) := by
      rw [← hL3]
      have h2 := hb_slotsC (r := v1) (a6 := 2#64) (a7 := v7) (u := false)
        (hint := ReducibilityHint.abbrev) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun h => absurd h (by decide)⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.disp sl3 ua hintA hA false (ReducibilityHint.abbrev) cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, by decide⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hb_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.disp (sl3.set 5 1#64) ua hintA hA true (ReducibilityHint.abbrev) cur φc)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          by decide⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
