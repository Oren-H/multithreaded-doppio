import ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import X86WP.Heap.Extra
import ConLecheX86.Prove.F11.RoomRegainRO
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsNfL
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

variable [XHost]

/-- **The OUTS entries made, one more at the end.** -/
theorem OutsCells_snoc (e : List NestFieldKind × Handle) :
    ∀ (O : BitVec 64) (outs : List (List NestFieldKind × Handle)),
      OutsCells O (outs ++ [e]) = OutsCells O outs ∗ OutsCells (O + BitVec.ofNat 64 (16 * outs.length)) [e]
  | O, [] => by
      have e0 : O + BitVec.ofNat 64 (16 * ([] : List (List NestFieldKind × Handle)).length) = O := by
        apply BitVec.eq_of_toNat_eq
        simp
      rw [e0, List.nil_append]
      show OutsCells O [e] = emp ∗ OutsCells O [e]
      rw [emp_sepConj]
  | O, (ks, c) :: rest => by
      have ea : O + 16#64 + BitVec.ofNat 64 (16 * rest.length) = O + BitVec.ofNat 64 (16 * (rest.length + 1)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [List.cons_append]
      show (∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
          ⌜(lo32 [w0, kp] 0).toNat = c ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧ WrOK kp (4 * ks.length)⌝ ∗
          (O ↦₆₄* [w0, kp]) ∗ ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗
          OutsCells (O + 16#64) (rest ++ [e])) =
        (∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
          ⌜(lo32 [w0, kp] 0).toNat = c ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧ WrOK kp (4 * ks.length)⌝ ∗
          (O ↦₆₄* [w0, kp]) ∗ ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗
          OutsCells (O + 16#64) rest) ∗ OutsCells (O + BitVec.ofNat 64 (16 * (rest.length + 1))) [e]
      simp only [OutsCells_snoc e (O + 16#64) rest, ea, sepExists_sepConj_left, sepConj_assoc]

/-- The 16 raw bytes of an OUTS entry as its two u32 fields and its word. -/
theorem outs_region16 (A : BitVec 64) :
    memRegion A 16 = memRegion A 4 ∗ memRegion (A + 4#64) 4 ∗ memRegion (A + 8#64) 8 := by
  rw [show (16 : Nat) = 4 + 12 from rfl, memRegion_split A 4 12 (by decide),
    show (12 : Nat) = 4 + 8 from rfl, memRegion_split (A + BitVec.ofNat 64 4) 4 8 (by decide)]
  have e : A + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = A + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e]

/-- **The entry written**: `closed` and `|ks|` as the two u32 fields, the kinds array's address as the word, the kinds
array's codes: `OutsCells` of one entry. -/
theorem outs_entry (A kp : BitVec 64) (c n : BitVec 32) (ks : List NestFieldKind) (closed : Handle)
    (hc : c.toNat = closed) (hn : n.toNat = ks.length) (hwk : WrOK kp (4 * ks.length)) :
    ((A ↦₃₂ c) ∗ ((A + 4#64) ↦₃₂ n) ∗ ((A + 8#64) ↦₆₄ kp) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k)))) ⊢
      OutsCells A [(ks, closed)] := by
  have hc' := c.isLt
  have hn' := n.isLt
  let w0 : BitVec 64 := BitVec.ofNat 64 (c.toNat + 2 ^ 32 * n.toNat)
  have hw := pointsTo64_halves A w0
  have e0 : w0.extractLsb' 0 32 = c := by
    apply BitVec.eq_of_toNat_eq
    simp only [w0, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega
  have e1 : w0.extractLsb' 32 32 = n := by
    apply BitVec.eq_of_toNat_eq
    simp only [w0, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [e0, e1] at hw
  show _ ⊢ ∃∗ w0 : BitVec 64, ∃∗ kp' : BitVec 64,
      ⌜(lo32 [w0, kp'] 0).toNat = closed ∧ (hi32 [w0, kp'] 0).toNat = ks.length ∧ WrOK kp' (4 * ks.length)⌝ ∗
      (A ↦₆₄* [w0, kp']) ∗ ConLecheX86.Prove.F9.pointsToWords32RO kp' (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗
      OutsCells (A + 16#64) []
  refine entails_trans ?_ (sepExists_intro w0)
  refine entails_trans ?_ (sepExists_intro kp)
  have hlo : (lo32 [w0, kp] 0).toNat = closed := by
    show (BitVec.setWidth 32 w0).toNat = closed
    rw [BitVec.toNat_setWidth, ← hc]
    simp only [w0, BitVec.toNat_ofNat]
    omega
  have hhi : (hi32 [w0, kp] 0).toNat = ks.length := by
    show (BitVec.setWidth 32 (w0 >>> 32)).toNat = ks.length
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, ← hn]
    simp only [w0, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [CtorsCuts.pure_sep_of ⟨hlo, hhi, hwk⟩]
  show _ ⊢ ((A ↦₆₄ w0) ∗ ((A + 8#64) ↦₆₄ kp) ∗ emp) ∗ _ ∗ emp
  rw [hw]
  xent

omit [XHost] in
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

omit [XHost] in
/-- Four owned bytes are a u32 cell of some value. -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

omit [XHost] in
/-- `Store.Ext` composes. -/
theorem ext_trans {s1 s2 s3 : Store} (h1 : s1.Ext s2) (h2 : s2.Ext s3) : s1.Ext s3 :=
  ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, h2.ctx.trans h1.ctx⟩

omit [XHost] in
theorem isSomeE_ext {st st' : Store} (hx : st.Ext st') {y : Handle} (hs : (st.decodeE y).isSome) :
    (st'.decodeE y).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs; rw [ConLecheX86.Link.decodeE_ext hx hv]; rfl

omit [XHost] in
theorem isSomeN_ext {st st' : Store} (hx : st.Ext st') {y : Handle} (hs : (st.decodeN y).isSome) :
    (st'.decodeN y).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs; rw [ConLecheX86.Link.decodeN_ext hx hv]; rfl

omit [XHost] in
theorem isSomeLs_ext {st st' : Store} (hx : st.Ext st') {y : Handle} (hs : (st.decodeLs y).isSome) :
    (st'.decodeLs y).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs; rw [ConLecheX86.Link.decodeLs_ext hx hv]; rfl

omit [XHost] in
theorem fvMapOK_ext {st st' : Store} (hx : st.Ext st') {F : FvMap} (h : Replace.FvMapOK st F) :
    Replace.FvMapOK st' F := by
  cases F with
  | holeImg ctx prog n =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨h0, fun y hy => isSomeN_ext hx (h1 y hy), isSomeLs_ext hx h2, fun y hy => isSomeE_ext hx (h3 y hy),
      fun hl hh => ⟨isSomeN_ext hx (h4 hl hh).1, isSomeLs_ext hx (h4 hl hh).2.1,
        fun y hy => isSomeE_ext hx ((h4 hl hh).2.2 y hy)⟩⟩
  | keyMap ds holes => exact fun y hy => isSomeE_ext hx (h y hy)
  | erase => trivial
  | canon pfvs => exact fun y hy => isSomeE_ext hx (h y hy)

omit [XHost] in
theorem pts32_memRegion' (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
theorem words32_memRegion' : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (pts32_memRegion' a v)
      (words32_memRegion' vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

omit [XHost] in
theorem lends_words32' (A : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 A vs) (ConLecheX86.Prove.F9.pointsToWords32RO A vs) := by
  induction vs generalizing A with
  | nil => rw [Heap.pointsToWords32_nil, ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact Lends.emp
  | cons v vs ih =>
    rw [Heap.pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact (Lends.pointsTo32 A v).sepConj (ih _)

omit [XHost] in
/-- Read-only u32 words can be duplicated (`TierLend.roPlain_words32RO`, the same text). -/
theorem roPlain_words32RO' (a : BitVec 64) (vs : List (BitVec 32)) :
    ROPlain (ConLecheX86.Prove.F9.pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

omit [XHost] in
theorem sat_lend' {O L F : SepProp} {m : Mem 64} (hl : Lends O L) (h : m ⊨ O ∗ F) : m ⊨ L ∗ F := by
  obtain ⟨H, hO, hm⟩ := Lend.sat_narrow h
  obtain ⟨h₁, h₂, hd, rfl, hp, hl', hL, hsub⟩ := hl H hO
  have hm2 : m ⊨ exactly h₁ ∗ (exactly h₂ ∗ F) := by
    have := SepProp.Satisfies.mono (sepConj_mono_left (Lend.exactly_union_split hd)) hm
    rwa [sepConj_assoc] at this
  have hm3 := Lend.sat_toRO hp hm2
  have hm4 : m ⊨ exactly hl' ∗ (exactly (Lend.roImage h₁) ∗ (exactly h₂ ∗ F)) := by
    have := SepProp.Satisfies.mono
      (sepConj_mono_left (Lend.exactly_dup (fun a c hc => Lend.roImage_cells_ro hp hc) hsub)) hm3
    rwa [sepConj_assoc] at this
  have hm6 := (SepProp.Satisfies.drop_mid (SepProp.Satisfies.drop_mid hm4))
  exact SepProp.Satisfies.mono (sepConj_mono_left (Lend.exactly_le hL)) hm6

omit [XHost] in
/-- Owned u32 words made read-only at the memory. -/
theorem sat_lend32 {A : BitVec 64} {vs : List (BitVec 32)} {F : SepProp} {m : Mem 64}
    (h : m ⊨ X86WP.Heap.pointsToWords32 A vs ∗ F) : m ⊨ ConLecheX86.Prove.F9.pointsToWords32RO A vs ∗ F :=
  sat_lend' (lends_words32' A vs) h

omit [XHost] in
/-- **Read-only u32 words are room bytes of their span**. -/
theorem roomBytes_of_words32RO (a : BitVec 64) (vs : List (BitVec 32)) (hw : 4 * vs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.F9.pointsToWords32RO a vs ⊢ RoomBytes a (4 * vs.length) := by
  induction vs generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil, List.length_nil, Nat.mul_zero, roomBytes_zero]
    exact SepProp.entails_refl _
  | cons v vs ih =>
    simp only [List.length_cons] at hw
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega, roomBytes_split a 4 (4 * vs.length) (by omega)]
    refine SepProp.sepConj_mono ?_ (ih (a + 4#64) (by omega))
    have h := roomBytes_of_bytesRO a (unpack32 v) (by rw [unpack32_length]; decide)
    rw [unpack32_length, ← pointsTo32RO_eq_pointsToBytesRO] at h
    exact h

omit [XHost] in
theorem span_close {rt0 a b r rt1 : BitVec 64} {kw nl : List (BitVec 32)} {nF : Nat}
    (hk : kw.length = nF) (hn : nl.length = nF) (h1 : rt0.toNat ≤ a.toNat)
    (h2 : b.toNat = a.toNat + round8 (4 * nF)) (h3 : b.toNat + round8 (4 * nF) ≤ r.toNat)
    (hrt : r.toNat ≤ rt1.toNat) :
    (RoomBytes rt0 (a.toNat - rt0.toNat) ∗ RoomBytes (a + BitVec.ofNat 64 (4 * nF)) (round8 (4 * nF) - 4 * nF) ∗
      RoomBytes (b + BitVec.ofNat 64 (4 * nF)) (r.toNat - (b.toNat + 4 * nF))) ∗
    ConLecheX86.Prove.F9.pointsToWords32RO a kw ∗ X86WP.Heap.pointsToWords32 b nl ∗
      RoomBytes r (rt1.toNat - r.toNat) ⊢
      RoomBytes rt0 (rt1.toNat - rt0.toNat) := by
  have hr8 : 4 * nF ≤ round8 (4 * nF) ∧ round8 (4 * nF) < 4 * nF + 8 := by
    unfold round8; omega
  have hrlt := r.isLt
  have ha' : (a + BitVec.ofNat 64 (4 * nF)).toNat = a.toNat + 4 * nF := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * nF < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hb' : (b + BitVec.ofNat 64 (4 * nF)).toNat = b.toNat + 4 * nF := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * nF < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hK : ConLecheX86.Prove.F9.pointsToWords32RO a kw ⊢
      RoomBytes a ((a + BitVec.ofNat 64 (4 * nF)).toNat - a.toNat) := by
    rw [ha', show a.toNat + 4 * nF - a.toNat = 4 * kw.length by omega]
    exact roomBytes_of_words32RO a kw (by omega)
  have hN : X86WP.Heap.pointsToWords32 b nl ⊢ RoomBytes b ((b + BitVec.ofNat 64 (4 * nF)).toNat - b.toNat) := by
    rw [hb', show b.toNat + 4 * nF - b.toNat = 4 * nl.length by omega]
    exact entails_trans (words32_memRegion' nl b (by omega)) (memRegion_entails_roomBytes _ _)
  rw [show round8 (4 * nF) - 4 * nF = b.toNat - (a + BitVec.ofNat 64 (4 * nF)).toNat by omega,
    show r.toNat - (b.toNat + 4 * nF) = r.toNat - (b + BitVec.ofNat 64 (4 * nF)).toNat by omega]
  refine entails_trans (Q := RoomBytes rt0 (a.toNat - rt0.toNat) ∗
      RoomBytes a ((a + BitVec.ofNat 64 (4 * nF)).toNat - a.toNat) ∗
      RoomBytes (a + BitVec.ofNat 64 (4 * nF)) (b.toNat - (a + BitVec.ofNat 64 (4 * nF)).toNat) ∗
      RoomBytes b ((b + BitVec.ofNat 64 (4 * nF)).toNat - b.toNat) ∗
      RoomBytes (b + BitVec.ofNat 64 (4 * nF)) (r.toNat - (b + BitVec.ofNat 64 (4 * nF)).toNat) ∗
      RoomBytes r (rt1.toNat - r.toNat)) ?_ ?_
  · refine entails_trans (sepConj_mono_right (sepConj_mono hK (sepConj_mono_left hN))) ?_
    xent
  · refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (roomSpan_join (by omega) hrt))))) ?_
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (roomSpan_join (by omega) (by omega))))) ?_
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (roomSpan_join (by omega) (by omega)))) ?_
    refine entails_trans (sepConj_mono_right (roomSpan_join (by omega) (by omega))) ?_
    exact roomSpan_join h1 (by omega)

omit [XHost] in
/-- `SpanU` closed at the back edge (`span_close` on its three pieces). -/
theorem spanU_close (T : TierI) (x : IArgs T NCsA) (g : CtorsCuts.Gh T.V) (nF : Nat)
    (kw nl : List (BitVec 32)) (rt1 : BitVec 64)
    (hk : kw.length = nF) (hn : nl.length = nF) (hrt : g.rtc.toNat ≤ rt1.toNat) :
    CtorsCuts.SpanU T x g nF ∗ ConLecheX86.Prove.F9.pointsToWords32RO (g.sl.getD 4 0#64) kw ∗
      X86WP.Heap.pointsToWords32 (g.sl.getD 5 0#64) nl ∗ RoomBytes g.rtc (rt1.toNat - g.rtc.toNat) ⊢
      RoomBytes x.rt (rt1.toNat - x.rt.toNat) := by
  unfold CtorsCuts.SpanU
  rw [sepConj_assoc]
  exact pure_elim fun ⟨h1, h2, h3⟩ => span_close hk hn h1 h2 h3 hrt

end ConLecheX86.F2.Prove.F11.Nest.CtorsNfL
