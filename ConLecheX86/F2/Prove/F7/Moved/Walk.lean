import ConLecheX86.F2.Prove.F7.Moved.WalkC
import ConLecheX86.F2.Prove.F7.Moved.Code
import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F11.Blk.CGFacts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.Wscoped2RArms
import ConLecheX86.F2.Roots.ViewE2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.F7.Infer.Body.App

namespace ConLecheX86.F2.Prove.F7.Moved

/-! ## The units of a node -/

section Units

variable {st : Store} {us : List (BitVec 32)}

/-- A node without children and not a variable holds none. -/
theorem leaf_fv (hwf : st.WF) {e : Nat} {v : NodeE} (hv : st.viewE? e = some v)
    (h : (∀ a b, v ≠ .app a b) ∧ (∀ a b, v ≠ .lam a b) ∧ (∀ a b, v ≠ .forallE a b) ∧ (∀ a b c, v ≠ .letE a b c) ∧ (∀ s i a, v ≠ .proj s i a) ∧ ∀ i a, v ≠ .fvar i a) : st.hasFV e = false := by
  have hh := congrArg Hdr.fv (ConLecheX86.Link.hdrD_of_viewE hwf hv)
  show (st.hdrD e).fv = false
  rw [hh]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases v with
  | app a b => exact absurd rfl (h1 a b)
  | lam a b => exact absurd rfl (h2 a b)
  | forallE a b => exact absurd rfl (h3 a b)
  | letE a b c => exact absurd rfl (h4 a b c)
  | proj s i a => exact absurd rfl (h5 s i a)
  | fvar i a => exact absurd rfl (h6 i a)
  | bvar _ | sort _ | const _ _ | natLit _ | strLit _ => rfl

/-- The header's bit 8: whether the node holds a variable. -/
theorem fv_bit (har : ArenaOK2 st us) {e : Nat} {v : NodeE} (hv : st.viewE? e = some v) : (us.getD e 0#32 &&& 256#32 = 0#32) ↔ st.hasFV e = false := by
  have h := ConLecheX86.F2.Prove.F5.Wscoped.rd_fv har (ConLecheX86.Link.node?_of_viewE hv)
  rw [ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt] at h
  exact h

/-- Two handles in one word. -/
theorem unpack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : us.getD j 0#32 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0#32 = BitVec.ofNat 32 b :=
  ConLecheX86.F2.Prove.F5.Wscoped2.arm_u64At_pack h ha hb

/-- A unit that is a handle, in 64 bits. -/
theorem unit64 {us : List (BitVec 32)} {j a : Nat} (h : us.getD j 0#32 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) : (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a := by
  rw [h]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext ha

/-- A tag that is read is the node's. -/
theorem tag_is {w : BitVec 8} {v : NodeE} {c : Nat} (h : w = BitVec.ofNat 8 (tagOf (.e v))) (hw : w = BitVec.ofNat 8 c) (hc : c < 256) : tagOf (.e v) = c := by
  have h1 := congrArg BitVec.toNat (h.symm.trans hw)
  have h2 : tagOf (.e v) < 256 := by cases v <;> (delta tagOf; dsimp only; decide)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hc] at h1

theorem tag_not {w : BitVec 8} {v : NodeE} {c : Nat} (h : w = BitVec.ofNat 8 (tagOf (.e v))) (hw : (w == BitVec.ofNat 8 c) = false) : tagOf (.e v) ≠ c := by
  intro hc
  rw [h, hc] at hw
  simp at hw

end Units

/-- Two handles in 64 bits compared in their low halves. -/
theorem lo_eq {u v : BitVec 64} (hu : u.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) (h : BitVec.setWidth 32 u = BitVec.setWidth 32 v) : u.toNat = v.toNat := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1

theorem lo_ne {u v : BitVec 64} (h : (BitVec.setWidth 32 u == BitVec.setWidth 32 v) = false) : u.toNat ≠ v.toNat := by
  intro h1
  rw [BitVec.eq_of_toNat_eq h1] at h
  simp at h

/-! ## What the registers say -/

theorem wres_ok {w : MqW} {x n : Nat} {r8 r9 : BitVec 64} (h : w = ⟨true, x, n⟩) (h8 : r8.toNat = x) (h9 : r9.toNat = n) : WRes w 0#64 r8 r9 := by
  subst h; exact ⟨rfl, fun _ => ⟨h8, h9⟩, fun h => nomatch h⟩

theorem wres_no {w : MqW} {x n : Nat} {r8 r9 : BitVec 64} (h : w = ⟨false, x, n⟩) (h9 : r9.toNat = n) (hn : n < 2 ^ 63) : WRes w 1#64 r8 r9 := by
  subst h
  refine ⟨rfl, (fun h => nomatch h), fun _ => ?_⟩
  have h0 : r9.msb = false := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; lia
  rw [h0]; exact h9

theorem wres_out {w : MqW} {x : Nat} {r8 : BitVec 64} (h : w = ⟨false, x, 0⟩) : WRes w 1#64 r8 (0#64 - 1#64) := by
  subst h
  exact ⟨rfl, (fun h => nomatch h), fun _ => by show (if (0#64 - 1#64 : BitVec 64).msb = true then 0 else (0#64 - 1#64 : BitVec 64).toNat) = 0; decide⟩

/-- An answer that is no, in the registers of the call that gave it. -/
theorem wres_keep {w w' : MqW} {ax r8 r9 r8' : BitVec 64} (h : WRes w ax r8 r9) (hw : w.ok = false) (he : w' = w) : WRes w' ax r8' r9 := by
  subst he; exact ⟨h.ans, fun h1 => (Bool.false_ne_true (hw.symm.trans h1)).elim, h.ended⟩

/-- The same with the answer written anew. -/
theorem wres_keep1 {w w' : MqW} {ax r8 r9 r8' : BitVec 64} (h : WRes w ax r8 r9) (hw : w.ok = false) (he : w' = w) : WRes w' 1#64 r8' r9 := by
  subst he
  refine ⟨?_, fun h1 => (Bool.false_ne_true (hw.symm.trans h1)).elim, h.ended⟩
  rw [hw]; rfl

theorem WRes.zero {w : MqW} {ax r8 r9 : BitVec 64} (h : WRes w ax r8 r9) (ha : BitVec.setWidth 32 ax = 0#32) : w.ok = true := by
  cases hw : w.ok with
  | true => rfl
  | false =>
    have h1 := h.ans
    rw [hw] at h1
    have h2 := congrArg BitVec.toNat ha
    rw [BitVec.toNat_setWidth, h1] at h2
    exact absurd h2 (by decide)

theorem WRes.one {w : MqW} {ax r8 r9 : BitVec 64} (h : WRes w ax r8 r9) (ha : (BitVec.setWidth 32 ax == 0#32) = false) : w.ok = false := by
  cases hw : w.ok with
  | false => rfl
  | true =>
    have h1 := h.ans
    rw [hw] at h1
    have h2 : ax = 0#64 := BitVec.eq_of_toNat_eq h1
    subst h2
    exact absurd ha (by decide)

/-! ## The stack -/

/-- The room of `n0` nodes: the word that is pushed, the return address of the call, the room of the `n` nodes that the call may take, the rest. -/
theorem room_split {S : BitVec 64} {n n0 : Nat} (h : n + 1 ≤ n0) (h0 : n0 ≤ 2 ^ 20) : memRegion (S - BitVec.ofNat 64 (16 * n0)) (16 * n0) =
    memRegion (S - 8#64) 8 ∗ (memRegion (S - 16#64) 8 ∗ (memRegion (S - 16#64 - BitVec.ofNat 64 (16 * n)) (16 * n) ∗ memRegion (S - BitVec.ofNat 64 (16 * n0)) (16 * n0 - 8 - 8 - 16 * n))) := by
  rw [memRegion_split_top (n := 8) (r := S) (d := 16 * n0) (by lia) (by lia),
    show S - BitVec.ofNat 64 (16 * n0) = S - 8#64 - BitVec.ofNat 64 (16 * n0 - 8) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    memRegion_split_top (n := 8) (r := S - 8#64) (d := 16 * n0 - 8) (by lia) (by lia), show S - 8#64 - BitVec.ofNat 64 8 = S - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show S - 8#64 - BitVec.ofNat 64 (16 * n0 - 8) = S - 16#64 - BitVec.ofNat 64 (16 * n0 - 8 - 8) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    memRegion_split_top (n := 16 * n) (r := S - 16#64) (d := 16 * n0 - 8 - 8) (by lia) (by lia)]

variable [XHost]

omit [XHost] in
/-- The pushed word is given back to the room. -/
theorem room_back {t : MachineData} {ra : Int64} {img : StoreImg2} {n n0 : Nat} {F : SepProp} {v : BitVec 64} (h : n + 1 ≤ n0) (h0 : n0 ≤ 2 ^ 20) :
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      (memRegion (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (16 * n)) (16 * n) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * n0)) (16 * n0 - 8 - 8 - 16 * n) ∗
        (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec img.us ∗ F))))) ⊢ WMem t ra img n0 F := by
  refine entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
  unfold WMem
  rw [room_split h h0]
  xent

/-- The cuts: a node to be walked; the first of two children of `p` to be asked; a `let`; a variable. -/
inductive Cut where
  | top (e x n : Nat)
  | two (p a b x n : Nat)
  | lt (e x n : Nat)
  | fv (e x n : Nat)

def walkCuts (st : Store) (img : StoreImg2) (y e0 x0 n0 : Nat) (t : MachineData) (ra : Int64) (F : SepProp) : Cuts Cut where
  lab
    | .top .. => "mq_walk"
    | .two .. => "mq_walk__two"
    | .lt .. => "mq_walk__let"
    | .fv .. => "mq_walk__fvar"
  pre
    | .top e x n => fun s => ∃ (ax di r8 r9 : BitVec 64) (fl : StatusFlags) (m : DataMem), s = { mqOut t ax di r8 r9 fl with dmem := m } ∧ di.toNat = e ∧ r8.toNat = x ∧ r9.toNat = n ∧
        LiveE st e ∧ e ≤ e0 ∧ x < 2 ^ 32 ∧ n ≤ n0 ∧ wk st y e0 x0 n0 = wk st y e x n
    | .two p a b x n => fun s => ∃ (ax di r8 r9 : BitVec 64) (fl : StatusFlags) (m : DataMem), s = { mqOut t ax di r8 r9 fl with dmem := m } ∧ ax.toNat = a ∧ di.toNat = b ∧ r8.toNat = x ∧
        r9.toNat = n ∧ LiveE st a ∧ LiveE st b ∧ a < p ∧ b < p ∧ p ≤ e0 ∧ x < 2 ^ 32 ∧ n + 1 ≤ n0 ∧ wk st y e0 x0 n0 = andW (wk st y a x n) (wk st y b)
    | .lt e x n => fun s => ∃ (ax di r8 r9 : BitVec 64) (fl : StatusFlags) (m : DataMem), s = { mqOut t ax di r8 r9 fl with dmem := m } ∧ di.toNat = e ∧ r8.toNat = x ∧ r9.toNat = n ∧
        LiveE st e ∧ e ≤ e0 ∧ x < 2 ^ 32 ∧ n + 1 ≤ n0 ∧ wk st y e0 x0 n0 = wk st y e x (n + 1) ∧ st.hasFV e = true ∧ ∃ a b c, st.viewE? e = some (.letE a b c)
    | .fv e x n => fun s => ∃ (ax di r8 r9 : BitVec 64) (fl : StatusFlags) (m : DataMem), s = { mqOut t ax di r8 r9 fl with dmem := m } ∧ di.toNat = e ∧ r8.toNat = x ∧ r9.toNat = n ∧
        LiveE st e ∧ e ≤ e0 ∧ x < 2 ^ 32 ∧ n + 1 ≤ n0 ∧ wk st y e0 x0 n0 = wk st y e x (n + 1) ∧ st.hasFV e = true ∧ ∃ i a, st.viewE? e = some (.fvar i a)
  mem _ := fun _ => SepProp.Satisfies (WMem t ra img n0 F)
  meas
    | .top e _ _ => fun _ => 4 * e + 3
    | .two p _ _ _ _ => fun _ => 4 * p + 1
    | .lt e _ _ | .fv e _ _ => fun _ => 4 * e + 2

section Regions

variable {k : Nat} (hk : XInfixAt walkCode k) {st : Store} {img : StoreImg2} {y e0 x0 n0 : Nat} {t : MachineData} {ra : Int64} {F : SepProp} {T : MachineState → Prop} (hok : StoreImgOK2 st img)
  (hn0 : n0 ≤ 2 ^ 20) (hroom : 16 * n0 ≤ t.regs.rsp.toBitVec.toNat)
  (hB : RdOK t.regs.r15.toBitVec (4 * img.us.length)) (hsp : RdOK t.regs.rsp.toBitVec 8) (hW : WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * n0)) (16 * n0))
  (hT : ∀ (ax di r8 r9 : BitVec 64) (fl : StatusFlags) (m : DataMem), WRes (wk st y e0 x0 n0) ax r8 r9 → m ⊨ WMem t ra img n0 F →
      T ⟨{ (mqOut t ax di r8 r9 fl) with regs := { (mqOut t ax di r8 r9 fl).regs with rsp := ⟨t.regs.rsp.toBitVec + 8#64⟩ }, dmem := m }, ra⟩)
include hk hok hB hsp hT

/-- A node: without a variable it is fine; nothing is left; its kind. -/
theorem r_top (e x n : Nat) : (walkCuts st img y e0 x0 n0 t ra F).Region T (.top e x n) := by
  xenter hk
  obtain ⟨ax, di, r8, r9, fl, m0, rfl, rfl, rfl, rfl, hl, he, hx, hn, hq⟩ := hpre
  obtain ⟨h0, hc3, hlen, hcl, hc32⟩ := live_facts hok hl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have htag := ConLecheX86.F2.Prove.F11.Blk.tag8 hok.arena hv
  have hfv := fv_bit hok.arena hv
  have hfld := ConLecheX86.F2.Roots.ViewE.fields_of_view2 hok.arena hv
  have hsn := (ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv).2
  have hk1 := kids hok.wf hv
  have on : (img.us.getD di.toNat 0#32 &&& 256#32 == 0#32) = false → st.hasFV di.toNat = true := fun h => by
    cases hh : st.hasFV di.toNat with
    | true => rfl
    | false => rw [hfv.2 hh] at h; exact absurd h (by decide)
  have less : r9.ult 1#64 = false → (r9 - 1#64).toNat + 1 = r9.toNat := fun h => by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at h
    have h1 : ¬ r9.toNat < 1 := h
    rw [BitVec.toNat_sub_of_le (by show 1 ≤ r9.toNat; lia)]
    show r9.toNat - 1 + 1 = _; lia
  simp only [WMem, mqOut]
  xrun hk
  ·
    rename_i h1 h2 h3
    have h5 := tag_is htag h3 (by decide)
    have hf := on h1; have hle := less h2
    cases v <;> first | (simp [tagOf] at h5; done) | skip
    rename_i b a
    obtain ⟨⟨hb, hlb⟩, ha, hla⟩ := hk1
    obtain ⟨hub, hua⟩ := hfld
    xcut (.two di.toNat a b r8.toNat (r9 - 1#64).toNat)
    case pre =>
      refine ⟨_, _, _, _, _, _, rfl, unit64 hua (Nat.lt_trans ha hc32), unit64 hub (Nat.lt_trans hb hc32), rfl, rfl, hla, hlb, ha, hb, he, hx, by lia, ?_⟩
      rw [hq, ← hle]; exact (wk_two hok.wf hf hv (.inl rfl)).1
    case mem => exact hm
    case meas => lia
  ·
    rename_i h1 _
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_ok (hq.trans (wk_off (hfv.1 h1))) rfl rfl) hm
  ·
    rename_i h1 h2
    have h3 : r9 = 0#64 := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h2
      exact BitVec.eq_of_toNat_eq (by have : r9.toNat < 1 := h2; show r9.toNat = 0; lia)
    subst h3
    exact exit_end fun m hm => hT _ _ _ _ _ m (wres_out (hq.trans (wk_zero (on h1)))) hm
  ·
    rename_i h1 h2 h3 h4
    have h5 := tag_is htag h4 (by decide)
    have hle := less h2
    cases v <;> first | (simp [tagOf] at h5; done) | skip
    xcut (.fv di.toNat r8.toNat (r9 - 1#64).toNat)
    case pre => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, hl, he, hx, by lia, by rw [hle]; exact hq, on h1, _, _, hv⟩
    case mem => exact hm
    case meas => lia
  ·
    rename_i h1 h2 h3 h4 h6 h7
    have h5 := tag_is htag h7 (by decide)
    have hle := less h2
    cases v <;> first | (simp [tagOf] at h5; done) | skip
    xcut (.lt di.toNat r8.toNat (r9 - 1#64).toNat)
    case pre => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, hl, he, hx, by lia, by rw [hle]; exact hq, on h1, _, _, _, hv⟩
    case mem => exact hm
    case meas => lia
  ·
    rename_i h1 h2 h3 h4 h6 h7
    have n5 := tag_not htag h3; have n2 := tag_not htag h4; have n11 := tag_not htag h6; have n8 := tag_not htag h7
    have hf := on h1; have hle := less h2
    have hbin : ∃ a b, (v = .lam a b ∨ v = .forallE a b) ∧ (a < di.toNat ∧ LiveE st a) ∧ (b < di.toNat ∧ LiveE st b) ∧ img.us.getD (di.toNat + 1) 0#32 = BitVec.ofNat 32 a ∧
        img.us.getD (di.toNat + 2) 0#32 = BitVec.ofNat 32 b := by
      cases v with
      | lam a b => exact ⟨a, b, .inl rfl, hk1.1, hk1.2, hfld.1, hfld.2⟩
      | forallE a b => exact ⟨a, b, .inr rfl, hk1.1, hk1.2, hfld.1, hfld.2⟩
      | app a b => exact absurd rfl n5
      | fvar i a => exact absurd rfl n2
      | proj s i a => exact absurd rfl n11
      | letE a b c => exact absurd rfl n8
      | bvar _ | sort _ | const _ _ | natLit _ | strLit _ =>
        rw [leaf_fv hok.wf hv ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩] at hf; exact nomatch hf
    obtain ⟨a, b, hvv, ⟨ha, hla⟩, ⟨hb, hlb⟩, hua, hub⟩ := hbin
    xcut (.two di.toNat a b r8.toNat (r9 - 1#64).toNat)
    case pre =>
      refine ⟨_, _, _, _, _, _, rfl, unit64 hua (Nat.lt_trans ha hc32), unit64 hub (Nat.lt_trans hb hc32), rfl, rfl, hla, hlb, ha, hb, he, hx, by lia, ?_⟩
      rw [hq, ← hle]; exact (wk_two hok.wf hf hv (.inr hvv)).1
    case mem => exact hm
    case meas => lia
  ·
    rename_i h1 h2 h3 h4 h6
    have h5 := tag_is htag h6 (by decide)
    have hf := on h1; have hle := less h2
    cases v <;> first | (simp [tagOf] at h5; done) | skip
    rename_i sn i a
    obtain ⟨ha, hla⟩ := hk1
    have hu8 : di.toNat + 8 ≤ img.us.length := hsn
    have hsn32 : sn < 2 ^ 32 := Nat.lt_trans (ConLecheX86.Prove.F5.Wscoped.kids_proj (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv) hv).1 hc32
    obtain ⟨-, hua⟩ := unpack hfld.1 hsn32 (Nat.lt_trans ha hc32)
    xrun hk
    xcut (.top a r8.toNat (r9 - 1#64).toNat)
    case pre =>
      refine ⟨_, _, _, _, _, _, rfl, unit64 hua (Nat.lt_trans ha hc32), rfl, rfl, hla, Nat.le_trans (Nat.le_of_lt ha) he, hx, by lia, ?_⟩
      rw [hq, ← hle]; exact wk_proj hok.wf hf hv
    case mem => exact hm
    case meas => exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ha (by decide)) 3

include hn0 hroom hW in
/-- The first of two children by a call, unless it holds no variable; then the second one in its place. -/
theorem r_two {N : Nat} (ih : WalkRuns N (Kraken.Labels.label! "mq_walk")) (hN : e0 ≤ N) (hsi : t.regs.rsi.toBitVec.toNat = y) (hy : y < 2 ^ 32) (p a b x n : Nat) :
    (walkCuts st img y e0 x0 n0 t ra F).Region T (.two p a b x n) := by
  xenter hk
  obtain ⟨ax, di, r8, r9, fl, m0, rfl, rfl, rfl, rfl, rfl, hla, hlb, hap, hbp, hp, hx, hn, hq⟩ := hpre
  obtain ⟨h0, hc3, hlen, hcl, hc32⟩ := live_facts hok hla
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hla
  have hfv := fv_bit hok.arena hv
  have hS := t.regs.rsp.toBitVec.isLt
  have e16 : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hw8 : WrOK (t.regs.rsp.toBitVec - 8#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (t.regs.rsp.toBitVec - 16#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hwn : WrOK (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (16 * r9.toNat)) (16 * r9.toNat) := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  simp only [WMem, mqOut]
  rw [room_split hn hn0]
  xrun hk
  · rename_i h1
    xcut (.top di.toNat r8.toNat r9.toNat)
    case pre =>
      refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, hlb, by lia, hx, by lia, ?_⟩
      rw [hq, andW, wk_off (hfv.1 h1)]; rfl
    case mem => show SepProp.Satisfies (WMem t ra img n0 F) _; unfold WMem; rw [room_split hn hn0]; xsep hm
    case meas => lia
  refine wpS_walk (st := st) (img := img) (y := y) (e := ax.toNat) (x := r8.toNat) (n := r9.toNat) ih (by xtgt) (by rw [e16]; xent) hok hla (by lia) ?_ hsi rfl rfl hy hx (by lia) ?_ hB (by rw [e16]; exact hw16) (by rw [e16]; exact hwn) ?_
  · xnormt; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt (Nat.lt_trans hc32 (by decide))]
  · xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  intro ax1 di1 r81 r91 fl1 hr
  simp only [mqOut]
  rw [e16]
  xrun hk
  ·
    rename_i h1
    have hw := hr.zero h1
    obtain ⟨h8, h9⟩ := hr.fine hw
    obtain ⟨hle, hlt⟩ := wk_le (y := y) hok.wf ax.toNat r8.toNat r9.toNat hla hx
    xcut (.top di.toNat (wk st y ax.toNat r8.toNat r9.toNat).x (wk st y ax.toNat r8.toNat r9.toNat).left)
    case pre =>
      refine ⟨_, _, _, _, _, _, rfl, rfl, h8, h9, hlb, by lia, hlt, by lia, ?_⟩
      rw [hq, andW, ite_eq_left hw]
    case mem => exact SepProp.Satisfies.mono (room_back hn hn0) (by xsep hm)
    case meas => lia
  · rename_i h1
    have hw := hr.one h1
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_keep hr hw ?_) (SepProp.Satisfies.mono (room_back hn hn0) (by xsep hm))
    rw [hq, andW, ite_eq_right (by rw [hw]; decide)]

/-- A variable. -/
theorem r_fv (hsi : t.regs.rsi.toBitVec.toNat = y) (hy : y < 2 ^ 32) (hn0 : n0 ≤ 2 ^ 20) (e x n : Nat) : (walkCuts st img y e0 x0 n0 t ra F).Region T (.fv e x n) := by
  xenter hk
  obtain ⟨ax, di, r8, r9, fl, m0, rfl, rfl, rfl, rfl, hl, he, hx, hn, hq, hf, i, a, hv⟩ := hpre
  obtain ⟨h0, hc3, hlen, hcl, hc32⟩ := live_facts hok hl
  have hfld := ConLecheX86.F2.Roots.ViewE.fields_of_view2 hok.arena hv
  have hsn : di.toNat + 6 ≤ img.us.length := (ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv).2
  obtain ⟨ha, hla⟩ := kids hok.wf hv
  obtain ⟨-, ha3, -, hacl, -⟩ := live_facts hok hla
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hla
  have hfva := fv_bit hok.arena hva
  have hi32 : i < 2 ^ 32 := by
    obtain ⟨ent, hent, hn1⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
    have h := hok.wf2.fits di.toNat ent hent
    rw [hn1] at h
    simpa [Node.fits] using h
  obtain ⟨hui, hua⟩ := unpack hfld hi32 (Nat.lt_trans ha hc32)
  have hav : (BitVec.setWidth 64 (img.us.getD (di.toNat + 3) 0#32)).toNat = a := unit64 hua (Nat.lt_trans ha hc32)
  have hacl' : (BitVec.setWidth 64 (img.us.getD (di.toNat + 3) 0#32)).toNat < img.us.length := by rw [hav]; exact hacl
  have hw := hq.trans (wk_fvar hf hv)
  have hty : img.us.getD (BitVec.setWidth 64 (img.us.getD (di.toNat + 3) 0#32)).toNat 0#32 &&& 256#32 = 0#32 → st.hasFV a = false := fun h => by rw [hav] at h; exact hfva.1 h
  have hlt : ∀ {c : Nat} {b : Bool}, c < 2 ^ 32 → (img.us.getD (di.toNat + 2) 0#32).ult (BitVec.ofNat 32 c) = b → b = decide (i < c) := fun {c b} hc h => by
    rw [← h, hui, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32, Nat.mod_eq_of_lt hc]
  have hge : ∀ {c : Nat}, c < 2 ^ 32 → (img.us.getD (di.toNat + 2) 0#32).ult (BitVec.ofNat 32 c) = false → ¬ i < c := fun hc h => of_decide_eq_false (hlt hc h).symm
  have hle : ∀ {c : Nat}, c < 2 ^ 32 → (img.us.getD (di.toNat + 2) 0#32).ult (BitVec.ofNat 32 c) = true → i < c := fun hc h => of_decide_eq_true (hlt hc h).symm
  have hno : t.regs.rsi.toBitVec.toNat ≠ di.toNat → st.hasFV a = false → nameBase ≤ i → ¬ (di.toNat = y ∨ st.hasFV a = true ∨ i < nameBase) := fun h1 h2 h3 h => by
    rcases h with h | h | h
    · exact h1 (hsi.trans h.symm)
    · rw [h2] at h; exact nomatch h
    · lia
  simp only [WMem, mqOut]
  xrun hk
  ·
    rename_i h1 _ h2 h3 h4 _
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_ok (x := r8.toNat) (n := r9.toNat) ?_ rfl rfl) hm
    rw [hw, ite_eq_right (hno (lo_ne h1) (hty h2) (Nat.not_lt.1 (hge (c := nameBase) (by decide) h4))), ite_eq_left (hle (c := mqName) (by decide) h3)]
  ·
    rename_i h1
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_no (x := r8.toNat) (n := r9.toNat) ?_ rfl (by lia)) hm
    rw [hw, ite_eq_left (.inl ((lo_eq (by lia) hc32 h1).symm.trans hsi))]
  ·
    rename_i h1 _ h2
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_no (x := r8.toNat) (n := r9.toNat) ?_ rfl (by lia)) hm
    rw [hw, ite_eq_left (.inr (.inl (by
      cases hh : st.hasFV a with
      | true => rfl
      | false => rw [hav, hfva.2 hh] at h2; exact absurd h2 (by decide))))]
  ·
    rename_i h1 _ h2 h3 _ h4 h5 _
    have h6 := lo_eq hx hc32 h5
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_ok (x := di.toNat) (n := r9.toNat) ?_ h6 rfl) hm
    rw [hw, ite_eq_right (hno (lo_ne h1) (hty h2) (Nat.le_trans (by decide) (Nat.not_lt.1 (hge (c := mqName) (by decide) h3)))), ite_eq_right (hge (c := mqName) (by decide) h3), ite_eq_left (.inr h6)]
  ·
    rename_i h1 _ h2 h3 _ h4 _
    have h6 : r8.toNat = 0 := lo_eq (v := 0#64) hx (by decide) h4
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_ok (x := di.toNat) (n := r9.toNat) ?_ ?_ rfl) hm
    · rw [hw, ite_eq_right (hno (lo_ne h1) (hty h2) (Nat.le_trans (by decide) (Nat.not_lt.1 (hge (c := mqName) (by decide) h3)))), ite_eq_right (hge (c := mqName) (by decide) h3), ite_eq_left (.inl h6)]
    · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt (Nat.lt_trans hc32 (by decide))]
  ·
    rename_i h1 _ h2 h3 _ h4 h5
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_no (x := r8.toNat) (n := r9.toNat) ?_ rfl (by lia)) hm
    rw [hw, ite_eq_right (hno (lo_ne h1) (hty h2) (Nat.le_trans (by decide) (Nat.not_lt.1 (hge (c := mqName) (by decide) h3)))), ite_eq_right (hge (c := mqName) (by decide) h3), ite_eq_right (not_or.2 ⟨show r8.toNat ≠ 0 from lo_ne (v := 0#64) h4, lo_ne h5⟩)]
  ·
    rename_i h1 _ h2 h3 h4
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_no (x := r8.toNat) (n := r9.toNat) ?_ rfl (by lia)) hm
    rw [hw, ite_eq_left (.inr (.inr (hle (c := nameBase) (by decide) h4)))]

include hn0 hroom hW in
/-- A `let`: its type by a call, then the value and the body. -/
theorem r_lt {N : Nat} (ih : WalkRuns N (Kraken.Labels.label! "mq_walk")) (hN : e0 ≤ N) (hsi : t.regs.rsi.toBitVec.toNat = y) (hy : y < 2 ^ 32) (e x n : Nat) :
    (walkCuts st img y e0 x0 n0 t ra F).Region T (.lt e x n) := by
  xenter hk
  obtain ⟨ax, di, r8, r9, fl, m0, rfl, rfl, rfl, rfl, hl, he, hx, hn, hq, hf, a, b, c, hv⟩ := hpre
  obtain ⟨h0, hc3, hlen, hcl, hc32⟩ := live_facts hok hl
  have hfld := ConLecheX86.F2.Roots.ViewE.fields_of_view2 hok.arena hv
  have hsn : di.toNat + 8 ≤ img.us.length := (ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv).2
  obtain ⟨⟨ha, hla⟩, ⟨hb, hlb⟩, hc, hlc⟩ := kids hok.wf hv
  obtain ⟨hua, hub⟩ := unpack hfld.1 (Nat.lt_trans ha hc32) (Nat.lt_trans hb hc32)
  obtain ⟨huc, -⟩ := unpack hfld.2 (Nat.lt_trans hc hc32) (by decide)
  have hw := hq.trans (wk_let hok.wf hf hv)
  have hS := t.regs.rsp.toBitVec.isLt
  have e16 : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hw8 : WrOK (t.regs.rsp.toBitVec - 8#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (t.regs.rsp.toBitVec - 16#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hwn : WrOK (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (16 * r9.toNat)) (16 * r9.toNat) := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  simp only [WMem, mqOut]
  rw [room_split hn hn0]
  xrun hk
  refine wpS_walk (st := st) (img := img) (y := y) (e := a) (x := r8.toNat) (n := r9.toNat) ih (by xtgt) (by rw [e16]; xent) hok hla (Nat.lt_of_lt_of_le ha (Nat.le_trans he hN)) ?_ hsi rfl rfl hy hx (by lia) ?_ hB
    (by rw [e16]; exact hw16) (by rw [e16]; exact hwn) ?_
  · xnormt; exact unit64 hua (Nat.lt_trans ha hc32)
  · xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  intro ax1 di1 r81 r91 fl1 hr
  simp only [mqOut]
  rw [e16]
  xrun hk
  · rename_i h1
    have hwo := hr.zero h1
    obtain ⟨h8, h9⟩ := hr.fine hwo
    obtain ⟨hle, hlt⟩ := wk_le (y := y) hok.wf a r8.toNat r9.toNat hla hx
    xcut (.two di.toNat b c (wk st y a r8.toNat r9.toNat).x (wk st y a r8.toNat r9.toNat).left)
    case pre =>
      refine ⟨_, _, _, _, _, _, rfl, unit64 hub (Nat.lt_trans hb hc32), unit64 huc (Nat.lt_trans hc hc32), h8, h9, hlb, hlc, hb, hc, he, hlt, by lia, ?_⟩
      rw [hw, andW, ite_eq_left hwo]
    case mem => exact SepProp.Satisfies.mono (room_back hn hn0) (by xsep hm)
    case meas => lia
  ·
    rename_i h1
    have hwo := hr.one h1
    refine exit_end fun m hm => hT _ _ _ _ _ m (wres_keep1 hr hwo ?_) (SepProp.Satisfies.mono (room_back hn hn0) (by xsep hm))
    rw [hw, andW, ite_eq_right (by rw [hwo]; decide)]

end Regions

/-- **`mq_walk` answers as the model**, for the nodes below any bound. -/
theorem walk_runs {k : Nat} (hk : XInfixAt walkCode k) : ∀ N, WalkRuns N (Kraken.Labels.label! "mq_walk")
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => fun st img y e x n t ra F T hok hl he hdi hsi h8 h9 hy hx hn hroom hB hsp hW hmem hT => by
    have ih := walk_runs hk N
    exact (walkCuts st img y e x n t ra F).runs_label
      (fun
        | .top e' x' n' => r_top hk hok hB hsp hT e' x' n'
        | .two p a b x' n' => r_two hk hok hn hroom hB hsp hW hT ih (Nat.le_of_lt_succ he) hsi hy p a b x' n'
        | .lt e' x' n' => r_lt hk hok hn hroom hB hsp hW hT ih (Nat.le_of_lt_succ he) hsi hy e' x' n'
        | .fv e' x' n' => r_fv hk hok hB hsp hT hsi hy hn e' x' n')
      (.top e x n) rfl ⟨t.regs.rax.toBitVec, t.regs.rdi.toBitVec, t.regs.r8.toBitVec, t.regs.r9.toBitVec, t.status, t.dmem, rfl, hdi, h8, h9, hl, Nat.le_refl _, hx, Nat.le_refl _, rfl⟩ hmem

end ConLecheX86.F2.Prove.F7.Moved
